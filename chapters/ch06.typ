#import "../template.typ": *

#chapter("6", [Nameless Representation of Terms], [项的无名表示])

#p2[In the previous chapter, we worked with terms “up to renaming of bound variables,” introducing a general convention that bound variables can be renamed, at any moment, to enable substitution or because a new name is more convenient for some other reason.][
  上一章中，我们处理的是「在约束变量改名意义下」的项，并引入了一条一般性约定：约束变量可以随时改名，以便进行替换，或者只是因为换个新名字在某些别的方面更方便。
]

#bi[In effect, the “spelling” of a bound variable name is whatever we want it to be.][实际上，约束变量名的「拼写」完全可以随我们的意。]

#bi[This convention works well for discussing basic concepts and for presenting proofs cleanly, but for building an implementation we need to choose a single representation for each term; in particular, we must decide how occurrences of variables are to be represented.][
  这条约定在讨论基本概念、干净地表述证明时很好用，但要真正构造一个实现，我们就必须为每个项选定唯一一种表示；特别地，必须决定变量的出现如何表示。
]

#bi[There is more than one way to do this:][这样做的方式不止一种：]

#p2[#text(weight: "bold")[1.] We can represent variables symbolically, as we have done so far, but replace the convention about implicit renaming of bound variables with an operation that explicitly replaces bound variables with “fresh” names during substitution as necessary to avoid capture.][
  #text(weight: "bold")[1.] 可以像目前这样用符号表示变量，但把「隐式地给约束变量改名」的约定换成一种操作：在替换过程中，为避免捕获而按需把约束变量显式地换成「新鲜」名字。
]

#p2[#text(weight: "bold")[2.] We can represent variables symbolically, but introduce a general condition that the names of all bound variables must all be different from each other and from any free variables we may use.][
  #text(weight: "bold")[2.] 也可以用符号表示变量，但引入一条普遍条件：所有约束变量的名字必须两两不同，并且不同于我们可能用到的任何自由变量。
]

#bi[This convention (sometimes called the Barendregt convention) is more stringent than ours, since it does not allow renaming “on the fly” at arbitrary moments.][这条约定（有时称为 Barendregt 约定）比我们的约定更严格，因为它不允许在任意时刻「临时」改名。]

#bi[However, it is not stable under substitution (or $beta$-reduction): since substitution involves copying the term being substituted, it is easy to construct examples where the result of substitution is a term in which some $lambda$-abstractions have the same bound variable name.][
  然而它在替换（或 $beta$-归约）下并不稳定：由于替换要复制被替换进去的项，很容易构造出这样的例子——替换的结果中某些 $lambda$-抽象的约束变量同名。
]

#bi[This implies that each evaluation step involving substitution must be followed by a step of renaming to restore the invariant.][这意味着，每一步涉及替换的求值之后都必须跟一步改名，以恢复该不变式。]

#p2[#text(weight: "bold")[3.] We can devise some “canonical” representation of variables and terms that does not require renaming.][
  #text(weight: "bold")[3.] 我们可以设计某种变量与项的「规范」表示，使改名成为不必要。
]

#p2[#text(weight: "bold")[4.] We can avoid substitution altogether by introducing mechanisms such as explicit substitutions (Abadi, Cardelli, Curien, and Lévy, 1991a).][
  #text(weight: "bold")[4.] 我们可以干脆避开替换，转而引入显式替换（explicit substitutions）这类机制（Abadi、Cardelli、Curien 与 Lévy，1991a）。
]

#p2[#text(weight: "bold")[5.] We can avoid variables altogether by working in a language based directly on combinators, such as combinatory logic (Curry and Feys, 1958; Barendregt, 1984)—a variant of the lambda-calculus based on combinators instead of procedural abstraction—or Backus’ functional language FP (1978).][
  #text(weight: "bold")[5.] 我们还可以完全不要变量，直接工作在基于组合子的语言里，例如组合逻辑（Curry 与 Feys，1958；Barendregt，1984）——一种以组合子取代过程抽象的 $lambda$-演算变体——或者 Backus 的函数式语言 FP（1978）。
]

#p2[Each scheme has its proponents, and choosing between them is somewhat a matter of taste (in serious compiler implementations, there are also performance considerations, but these do not concern us here).][
  每种方案都有其拥护者，如何在它们之间取舍多少是个口味问题（在严肃的编译器实现中还有性能上的考虑，但这里不涉及）。
]

#bi[We choose the third, which, in our experience, scales better when we come to some of the more complex implementations later in the book.][我们选择第三种：据我们的经验，当本书后面处理一些更复杂的实现时，它的可扩展性更好。]

#bi[The main reason for this is that it tends to fail catastrophically rather than subtly when it is implemented wrong, allowing mistakes to be detected and corrected sooner rather than later.][
  主要理由是：一旦实现有误，它往往以灾难性的方式出错，而不是细微地出错，从而使错误能被尽早发现和纠正。
]

#bi[Bugs in implementations using named variables, by contrast, have been known to manifest months or years after they are introduced.][相比之下，使用具名变量的实现中的缺陷，已知会在引入之后数月甚至数年才显现出来。]

#bi[Our formulation uses a well-known technique due to Nicolas de Bruijn (1972).][我们的表述采用 Nicolas de Bruijn（1972）提出的一项著名技术。]

#sec("6.1", [Terms and Contexts], [项与上下文])

#p2[De Bruijn’s idea was that we can represent terms more straightforwardly—if less readably—by making variable occurrences point directly to their binders, rather than referring to them by name.][
  de Bruijn 的想法是：让变量的出现直接指向其约束器，而不是靠名字来指称，这样就能更直接地表示项——尽管可读性会差一些。
]

#bi[This can be accomplished by replacing named variables by natural numbers, where the number $k$ stands for “the variable bound by the $k$’th enclosing $lambda$.”][
  做法是把具名变量换成自然数，其中数 $k$ 表示「被第 $k$ 层外围 $lambda$ 所约束的那个变量」。
]

#bi[For example, the ordinary term $lambda x . x$ corresponds to the nameless term $lambda . 0$, while $lambda x . lambda y . x (y x)$ corresponds to $lambda . lambda . 1 (0 1)$.][
  例如，普通项 $lambda x . x$ 对应无名项 $lambda . 0$，而 $lambda x . lambda y . x (y x)$ 对应 $lambda . lambda . 1 (0 1)$。
]

#bi[Nameless terms are also sometimes called de Bruijn terms, and the numeric variables in them are called de Bruijn indices.][无名项有时也称为 de Bruijn 项，其中的数值变量称为 de Bruijn 索引。]

#bi[Compiler writers use the term “static distances” for the same concept.][编译器作者用「静态距离」一词指称同一个概念。]

#bi[#text(weight: "bold")[Exercise 6.1.1 [«]]: For each of the following combinators][#text(weight: "bold")[练习 6.1.1 [«]]：对下列各个组合子]

#rule-box(
  conclusion: (
    ([$c_0 = lambda s . lambda z . z$],),
    ([$c_2 = lambda s . lambda z . s (s z)$],),
    ([$italic("plus") = lambda m . lambda n . lambda s . lambda z . m space s space (n space z space s)$],),
    ([$italic("fix") = lambda f . (lambda x . f (lambda y . (x space x) space y)) (lambda x . f (lambda y . (x space x) space y))$],),
    ([$italic("foo") = (lambda x . (lambda x . x)) (lambda x . x)$],),
  ),
)

#bi[write down the corresponding nameless term. #h(1fr) □][写出相应的无名项。#h(1fr) □]

#p2[Formally, we define the syntax of nameless terms almost exactly like the syntax of ordinary terms (5.3.1).][形式地看，无名项的语法与普通项的语法（5.3.1）几乎完全一样。]

#bi[The only difference is that we need to keep careful track of how many free variables each term may contain.][唯一的差别在于，我们必须仔细跟踪每个项可能含有多少个自由变量。]

#bi[That is, we distinguish the sets of terms with no free variables (called the 0-terms), terms with at most one free variable (1-terms), and so on.][
  也就是说，我们区分不含自由变量的项（称为 0-项）、至多含一个自由变量的项（1-项），如此类推。
]

#thm("Definition", "定义", "6.1.2", [Terms], [项])

#bi[Let $cal(T)$ be the smallest family of sets ${cal(T)_0, cal(T)_1, cal(T)_2, dots}$ such that][设 $cal(T)$ 是满足下列条件的最小集合族 ${cal(T)_0, cal(T)_1, cal(T)_2, dots}$：]

#p2[#text(weight: "bold")[1.] $k in cal(T)_n$ whenever $0 <= k < n$;][#text(weight: "bold")[1.] 只要 $0 <= k < n$，就有 $k in cal(T)_n$；]

#p2[#text(weight: "bold")[2.] if $t_1 in cal(T)_n$ and $n > 0$, then $lambda . t_1 in cal(T)_(n-1)$;][#text(weight: "bold")[2.] 若 $t_1 in cal(T)_n$ 且 $n > 0$，则 $lambda . t_1 in cal(T)_(n-1)$；]

#p2[#text(weight: "bold")[3.] if $t_1 in cal(T)_n$ and $t_2 in cal(T)_n$, then $(t_1 space t_2) in cal(T)_n$.][#text(weight: "bold")[3.] 若 $t_1 in cal(T)_n$ 且 $t_2 in cal(T)_n$，则 $(t_1 space t_2) in cal(T)_n$。]

#bi[(Note that this is a standard inductive definition, except that what we are defining is a family of sets indexed by numbers, rather than a single set.)][（注意这是一个标准的归纳定义，只不过所定义的不是单个集合，而是由数索引的集合族。）]

#bi[The elements of each $cal(T)_n$ are called $n$-terms. #h(1fr) □][每个 $cal(T)_n$ 的元素称为 $n$-项。#h(1fr) □]

#p2[The elements of $cal(T)_n$ are terms with at most $n$ free variables, numbered between $0$ and $n - 1$: a given element of $cal(T)_n$ need not have free variables with all these numbers, or indeed any free variables at all.][
  $cal(T)_n$ 的元素是至多含 $n$ 个自由变量的项，这些自由变量的编号介于 $0$ 与 $n - 1$ 之间：$cal(T)_n$ 的某个元素不必具有带所有这些编号的自由变量，甚至可以完全没有自由变量。
]

#bi[When $t$ is closed, for example, it will be an element of $cal(T)_n$ for every $n$.][例如，当 $t$ 封闭时，它对每个 $n$ 都是 $cal(T)_n$ 的元素。]

#bi[Note that each (closed) ordinary term has just one de Bruijn representation, and that two ordinary terms are equivalent modulo renaming of bound variables iff they have the same de Bruijn representation.][
  注意，每个（封闭的）普通项都只有一个 de Bruijn 表示；并且两个普通项在约束变量改名意义下等价，当且仅当它们具有相同的 de Bruijn 表示。
]

#p2[To deal with terms containing free variables, we need the idea of a naming context.][为了处理含自由变量的项，我们需要命名上下文的概念。]

#bi[For example, suppose we want to represent $lambda x . y x$ as a nameless term.][例如，假设我们想把 $lambda x . y x$ 表示成无名项。]

#bi[We know what to do with $x$, but we cannot see the binder for $y$, so it is not clear how “far away” it might be and we do not know what number to assign to it.][
  我们知道 $x$ 该怎么处理，但看不到 $y$ 的约束器，因此说不清它「远在」何处，也就不知道该给它分配什么编号。
]

#bi[The solution is to choose, once and for all, an assignment (called a naming context) of de Bruijn indices to free variables, and use this assignment consistently when we need to choose numbers for free variables.][
  解决办法是：一劳永逸地选定一种把 de Bruijn 索引分配给自由变量的方案（称为命名上下文），并在需要为自由变量选编号时始终如一地使用这一方案。
]

#bi[For example, suppose that we choose to work under the following naming context:][例如，假设我们选择在下面的命名上下文中工作：]

#block(width: 100%, above: 0.7em, below: 0.7em)[
  #align(center)[
    #grid(columns: (auto, 14pt, auto), align: (right, center, left),
      [$Gamma$], [$=$], [$x, 4$],
      [], [], [$y, 3$],
      [], [], [$z, 2$],
      [], [], [$a, 1$],
      [], [], [$b, 0$],
    )
  ]
]

#bi[Then $x (y z)$ would be represented as $4 (3 2)$, while $lambda w . y w$ would be represented as $lambda . 4 0$ and $lambda w . lambda a . x$ as $lambda . lambda . 6$.][
  那么 $x (y z)$ 表示为 $4 (3 2)$，$lambda w . y w$ 表示为 $lambda . 4 0$，而 $lambda w . lambda a . x$ 表示为 $lambda . lambda . 6$。
]

#p2[Since the order in which the variables appear in $Gamma$ determines their numerical indices, we can write it compactly as a sequence.][由于变量在 $Gamma$ 中出现的顺序决定了它们的数值索引，我们可以把它紧凑地写成一个序列。]

#thm("Definition", "定义", "6.1.3", "", "")

#bi[Suppose $x_0$ through $x_n$ are variable names from $V$. The naming context $Gamma = x_n, x_(n-1), dots, x_1, x_0$ assigns to each $x_i$ the de Bruijn index $i$.][
  设 $x_0$ 到 $x_n$ 是取自 $V$ 的变量名。命名上下文 $Gamma = x_n, x_(n-1), dots, x_1, x_0$ 给每个 $x_i$ 分配 de Bruijn 索引 $i$。
]

#bi[Note that the rightmost variable in the sequence is given the index 0; this matches the way we count $lambda$ binders—from right to left—when converting a named term to nameless form.][
  注意序列中最右边的变量被赋予索引 0；这与我们把具名项转成无名形式时从右到左数 $lambda$ 约束器的方式一致。
]

#bi[We write $"dom"(Gamma)$ for the set ${x_n, dots, x_0}$ of variable names mentioned in $Gamma$. #h(1fr) □][我们用 $"dom"(Gamma)$ 表示 $Gamma$ 中提到的变量名集合 ${x_n, dots, x_0}$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 6.1.4 [««« 3]]: Give an alternative construction of the sets of $n$-terms in the style of Definition 3.2.3, and show (as we did in Proposition 3.2.6) that it is equivalent to the one above. #h(1fr) □][
  #text(weight: "bold")[练习 6.1.4 [««« 3]]：仿照定义 3.2.3 的风格，给出 $n$-项集合的另一种构造，并（像命题 3.2.6 那样）证明它与上面的构造等价。#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 6.1.5 [Recommended, «««]]:][#text(weight: "bold")[练习 6.1.5［推荐，«««］]：]

#p2[#text(weight: "bold")[1.] Define a function $"removenames"_Gamma (t)$ that takes a naming context $Gamma$ and an ordinary term $t$ (with $"FV"(t) subset.eq "dom"(Gamma)$) and yields the corresponding nameless term.][
  #text(weight: "bold")[1.] 定义函数 $"removenames"_Gamma (t)$：它以命名上下文 $Gamma$ 和普通项 $t$（满足 $"FV"(t) subset.eq "dom"(Gamma)$）为参数，返回相应的无名项。
]

#p2[#text(weight: "bold")[2.] Define a function $"restorenames"_Gamma (t)$ that takes a nameless term $t$ and a naming context $Gamma$ and produces an ordinary term.][
  #text(weight: "bold")[2.] 定义函数 $"restorenames"_Gamma (t)$：它以无名项 $t$ 和命名上下文 $Gamma$ 为参数，产生一个普通项。
]

#bi[(To do this, you will need to “make up” names for the variables bound by abstractions in $t$.][（为此，你需要为 $t$ 中由抽象所约束的变量「编造」名字。]

#bi[You may assume that the names in $Gamma$ are pairwise distinct and that the set $V$ of variable names is ordered, so that it makes sense to say “choose the first variable name that is not already in $"dom"(Gamma)$.”)][
  可以假定 $Gamma$ 中的名字两两不同，且变量名集合 $V$ 是有序的，因而「选择第一个尚不在 $"dom"(Gamma)$ 中的变量名」这句话是有意义的。）
]

#bi[This pair of functions should have the property that $"removenames"_Gamma ("restorenames"_Gamma (t)) = t$ for any nameless term $t$, and similarly $"restorenames"_Gamma ("removenames"_Gamma (t)) = t$, up to renaming of bound variables, for any ordinary term $t$. #h(1fr) □][
  这对函数应当具有如下性质：对任何无名项 $t$，有 $"removenames"_Gamma ("restorenames"_Gamma (t)) = t$；类似地，对任何普通项 $t$，在约束变量改名意义下有 $"restorenames"_Gamma ("removenames"_Gamma (t)) = t$。#h(1fr) □
]

#p2[Strictly speaking, it does not make sense to speak of “some $t in cal(T)$”—we always need to specify how many free variables $t$ might have.][严格说来，说「某个 $t in cal(T)$」是没有意义的——我们总需要指明 $t$ 可能含有多少个自由变量。]

#bi[In practice, though, we will usually have some fixed naming context $Gamma$ in mind; we will then abuse the notation slightly and write $t in cal(T)$ to mean $t in cal(T)_n$, where $n$ is the length of $Gamma$.][
  不过在实践中，我们心里通常已有一个固定的命名上下文 $Gamma$；于是我们会稍微滥用记号，写 $t in cal(T)$ 来表示 $t in cal(T)_n$，其中 $n$ 是 $Gamma$ 的长度。
]

#sec("6.2", [Shifting and Substitution], [移位与替换])

#p2[Our next job is defining a substitution operation ($[k, s] t$) on nameless terms.][接下来的任务是在无名项上定义替换操作 $[k, s] t$。]

#bi[To do this, we need one auxiliary operation, called “shifting,” which renumbers the indices of the free variables in a term.][为此需要一个辅助操作，称为「移位」，它重新编号一个项中自由变量的索引。]

#p2[When a substitution goes under a $lambda$-abstraction, as in $[1, s](lambda . 2)$ (i.e., $[x, s](lambda y . x)$, assuming that 1 is the index of $x$ in the outer context), the context in which the substitution is taking place becomes one variable longer than the original; we need to increment the indices of the free variables in $s$ so that they keep referring to the same names in the new context as they did before.][
  当替换深入到一个 $lambda$-抽象之下时，例如 $[1, s](lambda . 2)$（即 $[x, s](lambda y . x)$，这里假定在外层上下文中 $x$ 的索引是 1），替换所处的新上下文比原来多一个变量；我们需要把 $s$ 中自由变量的索引加一，使它们在新上下文中仍然指称原先所指的那些名字。
]

#bi[But we need to do this carefully: we can’t just shift every variable index in $s$ up by one, because this could also shift bound variables within $s$.][
  但必须小心：不能简单地把 $s$ 中每个变量索引都加一，因为这样也会移位 $s$ 内部的约束变量。
]

#bi[For example, if $s = 2 (lambda . 0)$ (i.e., $s = z (lambda w . w)$, assuming 2 is the index of $z$ in the outer context), we need to shift the 2 but not the 0.][
  例如，若 $s = 2 (lambda . 0)$（即 $s = z (lambda w . w)$，这里假定在外层上下文中 2 是 $z$ 的索引），我们需要移位那个 2，但不动那个 0。
]

#bi[The shifting function below takes a “cutoff” parameter $c$ that controls which variables should be shifted.][下面的移位函数取一个「截断」参数 $c$，用来控制哪些变量应当被移位。]

#bi[It starts off at 0 (meaning all variables should be shifted) and gets incremented by one every time the shifting function goes through a binder.][它从 0 开始（表示所有变量都应移位），每当移位函数穿过一个约束器就加一。]

#bi[So, when calculating $arrow.t_c^d (t)$, we know that the term $t$ comes from inside $c$-many binders in the original argument to $arrow.t^d$.][于是，在计算 $arrow.t_c^d (t)$ 时，我们知道项 $t$ 来自 $arrow.t^d$ 的原始参数中 $c$ 层约束器的内部。]

#bi[Therefore all identifiers $k < c$ in $t$ are bound in the original argument and should not be shifted, while identifiers $k >= c$ in $t$ are free and should be shifted.][
  因此 $t$ 中所有满足 $k < c$ 的标识符在原始参数中是约束的，不应移位；而 $t$ 中满足 $k >= c$ 的标识符是自由的，应当移位。
]

#thm("Definition", "定义", "6.2.1", [Shifting], [移位])

#bi[The $d$-place shift of a term $t$ above cutoff $c$, written $arrow.t_c^d (t)$, is defined as follows:][项 $t$ 在截断 $c$ 之上的 $d$ 位移位记作 $arrow.t_c^d (t)$，定义如下：]

#block(breakable: false)[
  #rule-box(
    conclusion: (
      ([$arrow.t_c^d (k) = k$], [if $k < c$]),
      ([$arrow.t_c^d (k) = k + d$], [if $k >= c$]),
      ([$arrow.t_c^d (lambda . t_1) = lambda . arrow.t_(c+1)^d (t_1)$],),
      ([$arrow.t_c^d (t_1 space t_2) = arrow.t_c^d (t_1) space arrow.t_c^d (t_2)$],),
    ),
  )
]

#bi[We write $arrow.t^d (t)$ for $arrow.t_0^d (t)$.][我们用 $arrow.t^d (t)$ 表示 $arrow.t_0^d (t)$。]

#bi[#text(weight: "bold")[Exercise 6.2.2 [«]]: 1. What is $arrow.t^2 (lambda . lambda . 1 (0 2))$?][#text(weight: "bold")[练习 6.2.2 [«]]：1. $arrow.t^2 (lambda . lambda . 1 (0 2))$ 是什么？]

#bi[2. What is $arrow.t^2 (lambda . 0 1 (lambda . 0 1 2))$? #h(1fr) □][2. $arrow.t^2 (lambda . 0 1 (lambda . 0 1 2))$ 是什么？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 6.2.3 [«« 3]]: Show that if $t$ is an $n$-term, then $arrow.t_c^d (t)$ is an $(n+d)$-term. #h(1fr) □][
  #text(weight: "bold")[练习 6.2.3 [«« 3]]：证明：若 $t$ 是 $n$-项，则 $arrow.t_c^d (t)$ 是 $(n+d)$-项。#h(1fr) □
]

#p2[Now we are ready to define the substitution operator $[j, s] t$.][现在可以定义替换算子 $[j, s] t$ 了。]

#bi[When we use substitution, we will usually be interested in substituting for the last variable in the context (i.e., $j = 0$), since that is the case we need in order to define the operation of $beta$-reduction.][
  使用替换时，我们通常关心的是替换上下文中的最后一个变量（即 $j = 0$），因为定义 $beta$-归约所需的正是这种情形。
]

#bi[However, to substitute for variable 0 in a term that happens to be a $lambda$-abstraction, we need to be able to substitute for the variable numbered 1 in its body.][然而，要在恰好是 $lambda$-抽象的项中替换变量 0，我们需要能在其主体中替换编号为 1 的变量。]

#bi[Thus, the definition of substitution must work on an arbitrary variable.][因此，替换的定义必须对任意变量都适用。]

#thm("Definition", "定义", "6.2.4", [Substitution], [替换])

#bi[The substitution of a term $s$ for variable number $j$ in a term $t$, written $[j, s] t$, is defined as follows:][在项 $t$ 中把编号为 $j$ 的变量替换为项 $s$，记作 $[j, s] t$，定义如下：]

#block(breakable: false)[
  #rule-box(
    conclusion: (
      ([$[j, s] k = s$], [if $k = j$]),
      ([$[j, s] k = k$], [otherwise]),
      ([$[j, s] (lambda . t_1) = lambda . [j+1, arrow.t^1 (s)] t_1$],),
      ([$[j, s] (t_1 space t_2) = ([j, s] t_1 space [j, s] t_2)$],),
    ),
  )
]

#bi[#text(weight: "bold")[Exercise 6.2.5 [«]]: Convert the following uses of substitution to nameless form, assuming the global context is $Gamma = a, b$, and calculate their results using the above definition.][
  #text(weight: "bold")[练习 6.2.5 [«]]：假设全局上下文为 $Gamma = a, b$，把下列替换的用法转成无名形式，并用上面的定义计算其结果。
]

#bi[Do the answers correspond to the original definition of substitution on ordinary terms from §5.3?][这些答案与 §5.3 中普通项上替换的原定义相符吗？]

#p2[#text(weight: "bold")[1.] $[b, a] (b (lambda x . lambda y . b))$][#text(weight: "bold")[1.] $[b, a] (b (lambda x . lambda y . b))$]

#p2[#text(weight: "bold")[2.] $[b, a (lambda z . a)] (b (lambda x . b))$][#text(weight: "bold")[2.] $[b, a (lambda z . a)] (b (lambda x . b))$]

#p2[#text(weight: "bold")[3.] $[b, a] (lambda b . b space a)$][#text(weight: "bold")[3.] $[b, a] (lambda b . b space a)$]

#p2[#text(weight: "bold")[4.] $[b, a] (lambda a . b space a)$ #h(1fr) □][#text(weight: "bold")[4.] $[b, a] (lambda a . b space a)$ #h(1fr) □]

#bi[#text(weight: "bold")[Exercise 6.2.6 [«« 3]]: Show that if $s$ and $t$ are $n$-terms and $j <= n$, then $[j, s] t$ is an $n$-term. #h(1fr) □][
  #text(weight: "bold")[练习 6.2.6 [«« 3]]：证明：若 $s$ 与 $t$ 是 $n$-项且 $j <= n$，则 $[j, s] t$ 是 $n$-项。#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 6.2.7 [« 3]]: Take a sheet of paper and, without looking at the definitions of substitution and shifting above, regenerate them. #h(1fr) □][
  #text(weight: "bold")[练习 6.2.7 [« 3]]：取一张纸，不要看上面替换与移位的定义，把它们重新写出来。#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 6.2.8 [Recommended, «««]]: The definition of substitution on nameless terms should agree with our informal definition of substitution on ordinary terms.][
  #text(weight: "bold")[练习 6.2.8［推荐，«««］]：无名项上的替换定义应当与我们对普通项上替换的非形式定义相符。
]

#bi[(1) What theorem needs to be proved to justify this correspondence rigorously? (2) Prove it. #h(1fr) □][（1）要严格证成这一对应关系，需要证明什么定理？（2）证明它。#h(1fr) □]

#sec("6.3", [Evaluation], [求值])

#p2[To define the evaluation relation on nameless terms, the only thing we need to change (because it is the only place where variable names are mentioned) is the $beta$-reduction rule, which must now use our new nameless substitution operation.][
  要在无名项上定义求值关系，唯一需要改动的地方（因为这是唯一提到变量名的地方）就是 $beta$-归约规则；它现在必须使用我们新的无名替换操作。
]

#bi[The only slightly subtle point is that reducing a redex “uses up” the bound variable: when we reduce $((lambda x . t_12) space v_2)$ to $[x, v_2] t_12$, the bound variable $x$ disappears in the process.][
  唯一稍微微妙的一点是：归约一个可归约式会「用掉」那个约束变量——当我们把 $((lambda x . t_12) space v_2)$ 归约为 $[x, v_2] t_12$ 时，约束变量 $x$ 在这个过程中消失了。
]

#bi[Thus, we will need to renumber the variables of the result of substitution to take into account the fact that $x$ is no longer part of the context.][因此，我们需要对替换结果中的变量重新编号，以反映 $x$ 已不再是上下文的一部分这一事实。]

#block(breakable: false)[
  #bi[For example:][例如：]
  #rule-box(
    conclusion: (
      ([$(lambda . 1 0 2) space (lambda . 0) -> 0 space (lambda . 0) space 1$], [(not $1 space (lambda . 0) space 2$)],),
    ),
  )
]

#bi[Similarly, we need to shift the variables in $v_2$ up by one before substituting into $t_12$, since $t_12$ is defined in a larger context than $v_2$.][
  同样，在把 $v_2$ 替换进 $t_12$ 之前，需要把 $v_2$ 中的变量向上移位一位，因为 $t_12$ 是在比 $v_2$ 更大的上下文中定义的。
]

#bi[Taking these points into account, the $beta$-reduction rule looks like this:][把这些考虑进去，$beta$-归约规则形如：]

#rule-box(
  premises: ([$(lambda . t_12) space v_2$],),
  conclusion: ([$arrow.t^(-1) ([0, arrow.t^1 (v_2)] t_12)$],),
)

#bi[The other rules are identical to what we had before (Figure 5-3).][其余规则与之前（图 5-3）完全相同。]

#bi[#text(weight: "bold")[Exercise 6.3.1 [«]]: Should we be worried that the negative shift in this rule might create ill-formed terms containing negative indices? #h(1fr) □][
  #text(weight: "bold")[练习 6.3.1 [«]]：这条规则中的负移位可能产生含有负索引的不合式项，我们是否应当为此担心？#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 6.3.2 [«««]]: De Bruijn’s original article actually contained two different proposals for nameless representations of terms: the de Bruijn indices presented here, which number lambda-binders “from the inside out,” and de Bruijn levels, which number binders “from the outside in.”][
  #text(weight: "bold")[练习 6.3.2 [«««]]：de Bruijn 的原始论文实际上给出了两种不同的无名表示方案：本文介绍的 de Bruijn 索引，「由内向外」给 $lambda$ 约束器编号；以及 de Bruijn 层，「由外向内」给约束器编号。
]

#bi[For example, the term $lambda x . (lambda y . x y) x$ is represented using de Bruijn indices as $lambda . (lambda . 1 0) 0$ and using de Bruijn levels as $lambda . (lambda . 0 1) 0$.][
  例如，项 $lambda x . (lambda y . x y) x$ 用 de Bruijn 索引表示为 $lambda . (lambda . 1 0) 0$，用 de Bruijn 层表示为 $lambda . (lambda . 0 1) 0$。
]

#bi[Define this variant precisely and show that the representations of a term using indices and levels are isomorphic (i.e., each can be recovered uniquely from the other). #h(1fr) □][
  精确地定义这一变体，并证明一个项用索引与用层的两种表示是同构的（即二者可以唯一地相互还原）。#h(1fr) □
]
