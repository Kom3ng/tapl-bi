#import "../template.typ": *

#chapter("22", [Type Reconstruction], [类型重建])

#bi[The typechecking algorithms for the calculi we have seen so far all depend on explicit type annotations—in particular, they require that lambda-abstractions be annotated with their argument types.][我们迄今见过的各种演算的类型检查算法，都依赖于显式的类型标注——特别是，它们要求 lambda 抽象标注其参数的类型。]

#bi[In this chapter, we develop a more powerful type reconstruction algorithm, capable of calculating a principal type for a term in which some or all of these annotations are left unspecified.][本章我们开发一个更强大的类型重建算法，它能为一个部分或全部标注留空未写的项计算出一个主类型。]

#bi[Related algorithms lie at the heart of languages like ML and Haskell.][这类算法正是 ML 与 Haskell 等语言的核心。]

#bi[Combining type reconstruction with other language features is often a somewhat delicate matter.][把类型重建与其他语言特性结合起来，往往是一件颇为微妙的事。]

#bi[In particular, both records and subtyping pose significant challenges.][特别是，记录与子类型化都带来了重大挑战。]

#bi[To keep things simple, we consider type reconstruction here only for simple types; §22.8 gives some starting points for further reading on other combinations.][为简单起见，本章只考虑简单类型上的类型重建；关于其他组合，§22.8 给出了一些进一步阅读的起点。]

#sec("22.1", [Type Variables and Substitutions], [类型变量与替换])

#bi[In some of the calculi in previous chapters, we have assumed that the set of types includes an infinite collection of uninterpreted base types (§11.1).][在前面几章的一些演算中，我们曾假定类型集合包含无穷多个未解释的基类型（§11.1）。]

#bi[Unlike interpreted base types such as $"Bool"$ and $"Nat"$, these types come with no operations for introducing or eliminating terms; intuitively, they are just placeholders for some particular types whose exact identities we do not care about.][与 $"Bool"$、$"Nat"$ 这类有解释的基类型不同，这些类型不附带任何引入或消去项的运算；直观地说，它们只是一些占位符，代表某些我们并不关心其确切身份的具体类型。]

#bi[In this chapter, we will be asking questions like “if we instantiate the placeholder $X$ in the term $t$ with the concrete type $"Bool"$, do we obtain a typable term?”][本章我们将提出这样的问题：「如果把项 $t$ 中的占位符 $X$ 实例化为具体类型 $"Bool"$，我们是否得到一个可定型的项？」]

#bi[In other words, we will treat our uninterpreted base types as type variables, which can be substituted or instantiated with other types.][换句话说，我们将把未解释的基类型当作类型变量，它们可以被其他类型替换或实例化。]

#bi[For the technical development in this chapter, it is convenient to separate the operation of substituting types for type variables into two parts: describing a mapping $sigma$ from type variables to types, called a type substitution, and applying this mapping to a particular type $T$ to obtain an instance $sigma T$.][为本章的技术展开，把「用类型替换类型变量」这一操作分成两部分会比较方便：描述一个从类型变量到类型的映射 $sigma$，称为类型替换；以及把这个映射作用于某个具体类型 $T$，得到实例 $sigma T$。]

#bi[For example, we might define $sigma = [X |-> "Bool"]$ and then apply $sigma$ to the type $X -> X$ to obtain $sigma(X -> X) = "Bool" -> "Bool"$.][例如，我们可以定义 $sigma = [X |-> "Bool"]$，再把 $sigma$ 作用于类型 $X -> X$，得到 $sigma(X -> X) = "Bool" -> "Bool"$。]

#thm("Definition", "定义", "22.1.1", "", "")

#bi[Formally, a type substitution (or just substitution, when it’s clear that we’re talking about types) is a finite mapping from type variables to types.][形式地说，类型替换（在明确讨论类型时简称替换）是从类型变量到类型的有限映射。]

#bi[For example, we write $[X |-> T, Y |-> U]$ for the substitution that associates $X$ with $T$ and $Y$ with $U$.][例如，我们写 $[X |-> T, Y |-> U]$ 表示把 $X$ 对应到 $T$、把 $Y$ 对应到 $U$ 的替换。]

#bi[We write $"dom"(sigma)$ for the set of type variables appearing on the left-hand sides of pairs in $sigma$, and $"range"(sigma)$ for the set of types appearing on the right-hand sides.][我们用 $"dom"(sigma)$ 表示 $sigma$ 中各对左侧出现的类型变量所构成的集合，用 $"range"(sigma)$ 表示右侧出现的类型所构成的集合。]

#bi[Note that the same variable may occur in both the domain and the range of a substitution.][注意，同一个变量可能同时出现在一个替换的定义域与值域中。]

#bi[Like term substitutions, the intention in such cases is that all the clauses of the substitution are applied simultaneously; for example, $[X |-> "Bool", Y |-> X -> X]$ maps $X$ to $"Bool"$ and $Y$ to $X -> X$, not $"Bool" -> "Bool"$.][与项替换一样，这种情形下的意图是：替换的各子句同时起作用；例如 $[X |-> "Bool", Y |-> X -> X]$ 把 $X$ 映射到 $"Bool"$，把 $Y$ 映射到 $X -> X$，而不是 $"Bool" -> "Bool"$。]

#bi[Application of a substitution to a type is defined in the obvious way:][替换对类型的应用按显然的方式定义：]

#align(center)[$
  sigma(X) &= cases(
    T &"if" (X, T) in sigma,
    X &"if" X in.not "dom"(sigma),
  ) \
  sigma("Nat") &= "Nat" \
  sigma("Bool") &= "Bool" \
  sigma(T_1 -> T_2) &= sigma T_1 -> sigma T_2
$]

#bi[Note that we do not need to make any special provisions to avoid variable capture during type substitution, because there are no constructs in the language of type expressions that bind type variables. (We’ll get to these in Chapter 23.)][注意，在类型替换时我们无需为防止变量捕获作任何特别安排，因为类型表达式的语言中没有任何约束类型变量的构造。（我们将在第 23 章讨论这类构造。）]

#bi[Type substitution is extended pointwise to contexts by defining][类型替换通过如下定义逐点扩充到类型上下文：]

#align(center)[$ sigma(x_1 : T_1, ..., x_n : T_n) = (x_1 : sigma T_1, ..., x_n : sigma T_n). $]

#bi[Similarly, a substitution is applied to a term $t$ by applying it to all types appearing in annotations in $t$.][类似地，把替换作用于项 $t$，就是对 $t$ 中标注里出现的所有类型都施加该替换。]

#bi[If $sigma$ and $gamma$ are substitutions, we write $sigma compose gamma$ for the substitution formed by composing them as follows:][若 $sigma$ 与 $gamma$ 都是替换，我们用 $sigma compose gamma$ 表示按如下方式复合而成的替换：]

#align(center)[$
  sigma compose gamma &= [X |-> sigma(T) "for each" (X, T) in gamma] \
  &union [X |-> T "for each" (X, T) in sigma "with" X in.not "dom"(gamma)]
$]

#bi[Note that $(sigma compose gamma)S = sigma(gamma S)$.][注意 $(sigma compose gamma)S = sigma(gamma S)$。]

#bi[A crucial property of type substitutions is that they preserve the validity of typing statements: if a term involving variables is well typed, then so are all of its substitution instances.][类型替换的一个关键性质是：它们保持定型陈述的有效性——若一个含变量的项是良类型的，那么它的所有替换实例也都是良类型的。]

#thm("Theorem", "定理", "22.1.2", [Preservation of typing under type substitution], [类型替换下的定型保持])

#bi[If $sigma$ is any type substitution and $Gamma tack t : T$, then $sigma Gamma tack sigma t : sigma T$. #h(1fr) □][若 $sigma$ 是任意类型替换，且 $Gamma tack t : T$，则 $sigma Gamma tack sigma t : sigma T$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations. #h(1fr) □][*证明：*对定型推导直接归纳。#h(1fr) □]

#sec("22.2", [Two Views of Type Variables], [类型变量的两种观点])

#bi[Suppose that $t$ is a term containing type variables and $Gamma$ is an associated context (possibly also containing type variables).][设 $t$ 是含类型变量的项，$Gamma$ 是与之关联的类型上下文（也可能含有类型变量）。]

#bi[There are two quite different questions that we can ask about $t$:][关于 $t$，我们可以提出两个颇为不同的问题：]

#bi[(1) “Are all substitution instances of $t$ well typed?” That is, for every $sigma$, do we have $sigma Gamma tack sigma t : T$ for some $T$?][（1）「$t$ 的所有替换实例都是良类型的吗？」也就是说，对每个 $sigma$，是否都存在某个 $T$ 使得 $sigma Gamma tack sigma t : T$？]

#bi[(2) “Is some substitution instance of $t$ well typed?” That is, can we find a $sigma$ such that $sigma Gamma tack sigma t : T$ for some $T$?][（2）「$t$ 的某个替换实例是良类型的吗？」也就是说，能否找到一个 $sigma$，使得对某个 $T$ 有 $sigma Gamma tack sigma t : T$？]

#bi[According to the first view, type variables should be held abstract during typechecking, thus ensuring that a well-typed term will behave properly no matter what concrete types are later substituted for its type variables.][按照第一种观点，类型变量在类型检查期间应保持抽象，从而确保良类型的项无论在之后用什么具体类型替换其类型变量，都会表现正常。]

#bi[For example, the term][例如，项]

#align(center)[$ lambda f : X -> X . lambda a : X . f (f a) $]

#bi[has type $(X -> X) -> X -> X$, and, whenever we replace $X$ by a concrete type $T$, the instance][具有类型 $(X -> X) -> X -> X$；并且，每当我们把 $X$ 换成某个具体类型 $T$，实例]

#align(center)[$ lambda f : T -> T . lambda a : T . f (f a) $]

#bi[is well typed.][都是良类型的。]

#bi[Holding type variables abstract in this way leads us to parametric polymorphism, where type variables are used to encode the fact that a term can be used in many concrete contexts with different concrete types.][以这种方式让类型变量保持抽象，把我们引向参数多态：用类型变量来编码这样的事实——同一个项可以在许多具体上下文中以不同的具体类型使用。]

#bi[We will return to parametric polymorphism later in this chapter (in §22.7) and, in more depth, in Chapter 23.][本章后面（§22.7）我们会回到参数多态，第 23 章将更深入地讨论。]

#bi[On the second view, the original term $t$ may not even be well typed; what we want to know is whether it can be instantiated to a well typed term by choosing appropriate values for some of its type variables.][按第二种观点，原来的项 $t$ 甚至可能不是良类型的；我们想知道的是，能否为它的某些类型变量选取合适的值，使它实例化为一个良类型的项。]

#bi[For example, the term][例如，项]

#align(center)[$ lambda f : Y . lambda a : X . f (f a) $]

#bi[is not typable as it stands, but if we replace $Y$ by $"Nat" -> "Nat"$ and $X$ by $"Nat"$, we obtain][按原样并不可定型；但若把 $Y$ 换成 $"Nat" -> "Nat"$、把 $X$ 换成 $"Nat"$，就得到]

#align(center)[$ lambda f : "Nat" -> "Nat" . lambda a : "Nat" . f (f a) $]

#bi[of type $("Nat" -> "Nat") -> "Nat" -> "Nat"$.][它具有类型 $("Nat" -> "Nat") -> "Nat" -> "Nat"$。]

#bi[Or, if we simply replace $Y$ by $X -> X$, we obtain the term][或者，如果我们只把 $Y$ 换成 $X -> X$，就得到项]

#align(center)[$ lambda f : X -> X . lambda a : X . f (f a) $]

#bi[which is well typed even though it contains variables.][尽管它含有变量，却是良类型的。]

#bi[Indeed, this term is a most general instance of $lambda f : Y . lambda a : X . f (f a)$, in the sense that it makes the smallest commitment about the values of type variables that yields a well-typed term.][事实上，这个项是 $lambda f : Y . lambda a : X . f (f a)$ 的一个最一般实例：在能得到良类型项的前提下，它对类型变量的取值作了最小的承诺。]

#bi[Looking for valid instantiations of type variables leads to the idea of type reconstruction (sometimes called type inference), in which the compiler helps fill in type information that has been left out by the programmer.][为类型变量寻找合法实例化，引出了类型重建（有时称为类型推导）的思想：由编译器帮助填补程序员省略掉的类型信息。]

#bi[In the limit, we may, as in ML, allow the programmer to leave out all type annotations and write in the syntax of the bare, untyped lambda-calculus.][在极端情形下，我们可以像 ML 那样，允许程序员省略所有类型标注，直接用裸的无类型 lambda 演算语法书写。]

#bi[During parsing, we annotate each bare lambda-abstraction $lambda x . t$ with a type variable, $lambda x : X . t$, choosing $X$ to be different from the type variables on all the other abstractions in the program.][在语法分析阶段，我们给每个裸 lambda 抽象 $lambda x . t$ 标注一个类型变量，写成 $lambda x : X . t$，并选取 $X$ 使之不同于程序中所有其他抽象上的类型变量。]

#bi[We then perform type reconstruction to find the most general values for all these variables that make the term typecheck.][然后我们执行类型重建，为所有这些变量找出能使该项通过类型检查的最一般的值。]

#bi[(This story becomes a little more complicated in the presence of ML’s let-polymorphism; we return to this in §22.6 and §22.7.)][（在 ML 的 let 多态存在时，这一说法会变得稍微复杂一些；我们将在 §22.6 与 §22.7 回到这一点。）]

#bi[To formalize type reconstruction, we will need a concise way of talking about the possible ways that type variables can be substituted by types, in a term and its associated context, to obtain a valid typing statement.][为了把类型重建形式化，我们需要一种简洁的说法，来谈论「在一个项及其关联上下文中，类型变量可以被类型替换的各种方式」，以得到一个有效的定型陈述。]

#thm("Definition", "定义", "22.2.1", "", "")

#bi[Let $Gamma$ be a context and $t$ a term. A solution for $(Gamma, t)$ is a pair $(sigma, T)$ such that $sigma Gamma tack sigma t : T$. #h(1fr) □][设 $Gamma$ 是上下文，$t$ 是项。$(Gamma, t)$ 的一个解是满足 $sigma Gamma tack sigma t : T$ 的对 $(sigma, T)$。#h(1fr) □]

#thm("Example", "例", "22.2.2", "", "")

#bi[Let $Gamma = f : X, a : Y$ and $t = f a$. Then][设 $Gamma = f : X, a : Y$，$t = f a$。那么]

#align(center)[$
  &([X |-> Y -> "Nat"], "Nat") \
  &([X |-> Y -> Z], Z) \
  &([X |-> Y -> Z, Z |-> "Nat"], Z) \
  &([X |-> Y -> "Nat" -> "Nat"], "Nat" -> "Nat") \
  &([X |-> "Nat" -> "Nat", Y |-> "Nat"], "Nat" -> "Nat")
$]

#bi[are all solutions for $(Gamma, t)$. #h(1fr) □][都是 $(Gamma, t)$ 的解。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.2.3 [« 3]]: Find three different solutions for the term $lambda x : X . lambda y : Y . lambda z : Z . (x z) (y z)$ in the empty context. #h(1fr) □][#text(weight: "bold")[练习 22.2.3 [« 3]]：请在空上下文下为项 $lambda x : X . lambda y : Y . lambda z : Z . (x z) (y z)$ 找出三个不同的解。#h(1fr) □]

#bi[Constraint-based typechecking algorithms work by collecting constraints whose components may contain type variables, and looking for substitutions $sigma$ such that $sigma Gamma tack sigma(t) : sigma(T)$, i.e., substitutions that unify the schematic typing statement $Gamma tack t : T$.][约束式类型检查算法的工作方式是：收集一些约束，其组成部分可能含有类型变量；然后寻找满足 $sigma Gamma tack sigma(t) : sigma(T)$ 的替换 $sigma$，也就是使图式定型陈述 $Gamma tack t : T$ 合一的替换。]

#sec("22.3", [Constraint-Based Typing], [基于约束的定型])

#bi[We now present an algorithm that, given a term $t$ and a context $Gamma$, calculates a set of constraints—equations between type expressions (possibly involving type variables)—that must be satisfied by any solution for $(Gamma, t)$.][现在我们给出一个算法：给定项 $t$ 与上下文 $Gamma$，它计算出一组约束——类型表达式之间（可能涉及类型变量）的等式——这些约束必须被 $(Gamma, t)$ 的任一解所满足。]

#bi[The intuition behind this algorithm is essentially the same as the ordinary typechecking algorithm; the only difference is that, instead of checking constraints, it simply records them for later consideration.][这个算法背后的直观与普通的类型检查算法基本相同；唯一的差别在于：它不检查约束，而只是把约束记录下来，留待以后处理。]

#bi[For example, when presented with an application $t_1 t_2$ with $Gamma tack t_1 : T_1$ and $Gamma tack t_2 : T_2$, rather than checking that $t_1$ has the form $T_2 -> T_(12)$ and returning $T_(12)$ as the type of the application, it instead chooses a fresh type variable $X$, records the constraint $T_1 = T_2 -> X$, and returns $X$ as the type of the application.][例如，遇到应用 $t_1 t_2$ 且已知 $Gamma tack t_1 : T_1$、$Gamma tack t_2 : T_2$ 时，它并不检查 $t_1$ 是否形如 $T_2 -> T_(12)$ 并返回 $T_(12)$ 作为该应用的类型，而是选取一个新的类型变量 $X$，记录约束 $T_1 = T_2 -> X$，并返回 $X$ 作为该应用的类型。]

#thm("Definition", "定义", "22.3.1", "", "")

#bi[A constraint set $C$ is a set of equations $S_i = T_i$ ($i = 1, ..., n$).][约束集 $C$ 是一组等式 $S_i = T_i$（$i = 1, ..., n$）。]

#bi[A substitution $sigma$ is said to unify an equation $S = T$ if the substitution instances $sigma S$ and $sigma T$ are identical.][若替换实例 $sigma S$ 与 $sigma T$ 相同，则称替换 $sigma$ 合一等式 $S = T$。]

#bi[We say that $sigma$ unifies (or satisfies) $C$ if it unifies every equation in $C$. #h(1fr) □][若 $sigma$ 合一 $C$ 中的每个等式，则称 $sigma$ 合一（或满足）$C$。#h(1fr) □]

#thm("Definition", "定义", "22.3.2", "", "")

#bi[The constraint typing relation $Gamma tack t : T |_cal(X) C$ is defined by the rules in Figure 22-1.][约束定型关系 $Gamma tack t : T |_cal(X) C$ 由图 22-1 中的规则定义。]

#bi[Informally, $Gamma tack t : T |_cal(X) C$ can be read “term $t$ has type $T$ under assumptions $Gamma$ whenever constraints $C$ are satisfied.”][非形式地说，$Gamma tack t : T |_cal(X) C$ 可读作「只要约束 $C$ 得到满足，项 $t$ 在假定 $Gamma$ 下就具有类型 $T$」。]

#bi[In rule CT-App, we write $"FV"(T)$ for the set of all type variables mentioned in $T$.][在规则 CT-App 中，我们用 $"FV"(T)$ 表示 $T$ 中提到的所有类型变量构成的集合。]

#fig("assets/fig/fig_p344_0.png", [Figure 22-1: Constraint typing rules], [图 22-1：约束定型规则], 100)

#bi[The $cal(X)$ subscripts are used to track the type variables introduced in each subderivation and make sure that the fresh variables created in different subderivations are actually distinct.][下标 $cal(X)$ 用来追踪每个子推导中引入的类型变量，并确保不同子推导中产生的新变量确实互不相同。]

#bi[On a first reading of the rules, it may be helpful to ignore these subscripts and all the premises involving them.][初读这些规则时，忽略这些下标以及涉及它们的全部前提，可能会有帮助。]

#bi[On the next reading, observe that these annotations and premises ensure two things.][再读时请注意，这些标注与前提保证了两件事。]

#bi[First, whenever a type variable is chosen by the final rule in some derivation, it must be different from any variables chosen in subderivations.][第一，只要某个类型变量是由某推导中最后一条规则选定的，它就必须不同于子推导中选定的任何变量。]

#bi[Second, whenever a rule involves two or more subderivations, the sets of variables chosen by these subderivations must be disjoint.][第二，只要一条规则涉及两个或更多子推导，这些子推导所选定的变量集合就必须互不相交。]

#bi[Also, note that these conditions never prevent us from building some derivation for a given term; they merely prevent us from building a derivation in which the same variable is used “fresh” in two different places.][另外请注意，这些条件从不会阻止我们为给定项构造某个推导；它们只是阻止我们构造这样的推导——在其中同一个变量在两处不同地方都被当作「新」变量使用。]

#bi[Since there is an infinite supply of type variable names, we can always find a way of satisfying the freshness requirements.][由于类型变量名有无穷多个，我们总能找到满足新鲜性要求的办法。]

#bi[When read from bottom to top, the constraint typing rules determine a straightforward procedure that, given $Gamma$ and $t$, calculates $T$ and $C$ (and $cal(X)$) such that $Gamma tack t : T |_cal(X) C$.][自下而上读时，约束定型规则确定了一个直截了当的过程：给定 $Gamma$ 与 $t$，它计算出 $T$ 与 $C$（以及 $cal(X)$），使得 $Gamma tack t : T |_cal(X) C$。]

#bi[However, unlike the ordinary typing algorithm for the simply typed lambda-calculus, this one never fails, in the sense that for every $Gamma$ and $t$ there are always some $T$ and $C$ such that $Gamma tack t : T |_cal(X) C$, and moreover that $T$ and $C$ are uniquely determined by $Gamma$ and $t$.][然而，与简单类型 lambda 演算的普通定型算法不同，这个算法从不失败：对每个 $Gamma$ 与 $t$，总存在某些 $T$ 与 $C$ 使得 $Gamma tack t : T |_cal(X) C$；而且 $T$ 与 $C$ 由 $Gamma$ 与 $t$ 唯一确定。]

#bi[(Strictly speaking, the algorithm is deterministic only if we consider it “modulo the choice of fresh names.” We return to this point in Exercise 22.3.9.)][（严格说来，只有当我们「在选取新名字的意义下」看待它时，该算法才是确定性的。我们将在练习 22.3.9 回到这一点。）]

#bi[To lighten the notation in the following discussion, we sometimes elide the $cal(X)$ and write just $Gamma tack t : T | C$. #h(1fr) □][为减轻下面讨论中的记号负担，我们有时省略 $cal(X)$，只写 $Gamma tack t : T | C$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.3.3 [« 3]]: Construct a constraint typing derivation whose conclusion is $tack lambda x : X . lambda y : Y . lambda z : Z . (x z) (y z) : S |_cal(X) C$ for some $S$, $cal(X)$, and $C$. #h(1fr) □][#text(weight: "bold")[练习 22.3.3 [« 3]]：请构造一个约束定型推导，其结论为 $tack lambda x : X . lambda y : Y . lambda z : Z . (x z) (y z) : S |_cal(X) C$，其中 $S$、$cal(X)$ 与 $C$ 为某三个对象。#h(1fr) □]

#bi[The idea of the constraint typing relation is that, given a term $t$ and a context $Gamma$, we can check whether $t$ is typable under $Gamma$ by first collecting the constraints $C$ that must be satisfied in order for $t$ to have a type, together with a result type $S$, sharing variables with $C$, that characterizes the possible types of $t$ in terms of these variables.][约束定型关系的思想是：给定项 $t$ 与上下文 $Gamma$，我们可以先收集「为使 $t$ 具有类型而必须满足」的约束 $C$，并得到一个与 $C$ 共享变量的结果类型 $S$，它用这些变量刻画 $t$ 可能的类型；据此便可检查 $t$ 在 $Gamma$ 下是否可定型。]

#bi[Then, to find solutions for $t$, we just look for substitutions $sigma$ that satisfy $C$ (i.e., that make all the equations in $C$ into identities); for each such $sigma$, the type $sigma S$ is a possible type of $t$.][接着，为求 $t$ 的解，我们只需寻找满足 $C$ 的替换 $sigma$（即把 $C$ 中所有等式都变成恒等式的替换）；对每个这样的 $sigma$，类型 $sigma S$ 都是 $t$ 的一个可能类型。]

#bi[If we find that there are no substitutions that satisfy $C$, then we know that $t$ cannot be instantiated in such a way as to make it typable.][若发现没有替换能满足 $C$，我们就知道 $t$ 不可能通过实例化而成为可定型的。]

#bi[For example, the constraint set generated by the algorithm for the term $t = lambda x : X -> Y . x 0$ is ${"Nat" -> Z = X -> Y}$, and the associated result type is $(X -> Y) -> Z$.][例如，算法为项 $t = lambda x : X -> Y . x 0$ 生成的约束集是 ${"Nat" -> Z = X -> Y}$，关联的结果类型是 $(X -> Y) -> Z$。]

#bi[The substitution $sigma = [X |-> "Nat", Z |-> "Bool", Y |-> "Bool"]$ makes the equation $"Nat" -> Z = X -> Y$ into an identity, so we know that $sigma((X -> Y) -> Z)$, i.e., $("Nat" -> "Bool") -> "Bool"$, is a possible type for $t$.][替换 $sigma = [X |-> "Nat", Z |-> "Bool", Y |-> "Bool"]$ 把等式 $"Nat" -> Z = X -> Y$ 变成恒等式，因此我们知道 $sigma((X -> Y) -> Z)$，即 $("Nat" -> "Bool") -> "Bool"$，是 $t$ 的一个可能类型。]

#bi[This idea is captured formally by the following definition.][下面的定义形式地刻画了这一思想。]

#thm("Definition", "定义", "22.3.4", "", "")

#bi[Suppose that $Gamma tack t : S | C$. A solution for $(Gamma, t, S, C)$ is a pair $(sigma, T)$ such that $sigma$ satisfies $C$ and $sigma S = T$. #h(1fr) □][设 $Gamma tack t : S | C$。$(Gamma, t, S, C)$ 的解是满足「$sigma$ 满足 $C$ 且 $sigma S = T$」的对 $(sigma, T)$。#h(1fr) □]

#bi[The algorithmic problem of finding substitutions unifying a given constraint set $C$ will be taken up in the next section.][寻找合一给定约束集 $C$ 的替换这一算法问题，将在下一节讨论。]

#bi[First, though, we should check that our constraint typing algorithm corresponds in a suitable sense to the original, declarative typing relation.][不过首先，我们应当验证：我们的约束定型算法在适当意义下与原来的声明式定型关系相对应。]

#bi[Given a context $Gamma$ and a term $t$, we have two different ways of characterizing the possible ways of instantiating type variables in $Gamma$ and $t$ to produce a valid typing:][给定上下文 $Gamma$ 与项 $t$，我们有两条不同的途径来刻画「把 $Gamma$ 与 $t$ 中的类型变量实例化以产生有效定型」的各种可能方式：]

#bi[(1) [declarative] as the set of all solutions for $(Gamma, t)$ in the sense of Definition 22.2.1; or][（1）[声明式] 按定义 22.2.1 的意义，取 $(Gamma, t)$ 的所有解构成的集合；或]

#bi[(2) [algorithmic] via the constraint typing relation, by finding $S$ and $C$ such that $Gamma tack t : S | C$ and then taking the set of solutions for $(Gamma, t, S, C)$.][（2）[算法式] 经由约束定型关系：找到 $S$ 与 $C$ 使得 $Gamma tack t : S | C$，然后取 $(Gamma, t, S, C)$ 的解集。]

#bi[We show the equivalence of these two characterizations in two steps.][我们分两步证明这两种刻画是等价的。]

#bi[First we show that every solution for $(Gamma, t, S, C)$ is also a solution for $(Gamma, t)$ (Theorem 22.3.5).][首先证明 $(Gamma, t, S, C)$ 的每个解也是 $(Gamma, t)$ 的解（定理 22.3.5）。]

#bi[Then we show that every solution for $(Gamma, t)$ can be extended to a solution for $(Gamma, t, S, C)$ (Theorem 22.3.7) by giving values for the type variables introduced by constraint generation.][然后证明 $(Gamma, t)$ 的每个解都可通过为约束生成所引入的类型变量赋值，扩充为 $(Gamma, t, S, C)$ 的一个解（定理 22.3.7）。]

#thm("Theorem", "定理", "22.3.5", [Soundness of constraint typing], [约束定型的可靠性])

#bi[Suppose that $Gamma tack t : S | C$. If $(sigma, T)$ is a solution for $(Gamma, t, S, C)$, then it is also a solution for $(Gamma, t)$. #h(1fr) □][设 $Gamma tack t : S | C$。若 $(sigma, T)$ 是 $(Gamma, t, S, C)$ 的解，则它也是 $(Gamma, t)$ 的解。#h(1fr) □]

#bi[For this direction of the argument, the fresh variable sets $cal(X)$ are secondary and can be elided.][在这一方向的论证中，新变量集合 $cal(X)$ 是次要的，可以省略。]

#bi[*Proof:* By induction on the given constraint typing derivation for $Gamma tack t : S | C$, reasoning by cases on the last rule used.][*证明：*对给定的约束定型推导 $Gamma tack t : S | C$ 作归纳，并对最后使用的规则作情形分析。]

#bi[*Case* CT-Var: $t = x$, $x : S in Gamma$, $C = {}$.][*情形* CT-Var：$t = x$，$x : S in Gamma$，$C = {}$。]

#bi[We are given that $(sigma, T)$ is a solution for $(Gamma, t, S, C)$; since $C$ is empty, this means just that $sigma S = T$.][已知 $(sigma, T)$ 是 $(Gamma, t, S, C)$ 的解；由于 $C$ 为空，这只意味着 $sigma S = T$。]

#bi[But then by T-Var we immediately obtain $sigma Gamma tack x : T$, as required.][但于是由 T-Var 立即得到 $sigma Gamma tack x : T$，这正是所需。]

#bi[*Case* CT-Abs: $t = lambda x : T_1 . t_2$, $S = T_1 -> S_2$, $Gamma, x : T_1 tack t_2 : S_2 | C$.][*情形* CT-Abs：$t = lambda x : T_1 . t_2$，$S = T_1 -> S_2$，且 $Gamma, x : T_1 tack t_2 : S_2 | C$。]

#bi[We are given that $(sigma, T)$ is a solution for $(Gamma, t, S, C)$, that is, $sigma$ unifies $C$ and $T = sigma S = sigma T_1 -> sigma S_2$.][已知 $(sigma, T)$ 是 $(Gamma, t, S, C)$ 的解，即 $sigma$ 合一 $C$，且 $T = sigma S = sigma T_1 -> sigma S_2$。]

#bi[So $(sigma, sigma S_2)$ is a solution for $(Gamma, t_2, S_2, C)$.][于是 $(sigma, sigma S_2)$ 是 $(Gamma, t_2, S_2, C)$ 的解。]

#bi[By the induction hypothesis, $(sigma, sigma S_2)$ is a solution for $((Gamma, x : T_1), t_2)$, i.e., $sigma Gamma, x : sigma T_1 tack sigma t_2 : sigma S_2$.][由归纳假设，$(sigma, sigma S_2)$ 是 $((Gamma, x : T_1), t_2)$ 的解，即 $sigma Gamma, x : sigma T_1 tack sigma t_2 : sigma S_2$。]

#bi[By T-Abs, $sigma Gamma tack lambda x : sigma T_1 . sigma t_2 : sigma T_1 -> sigma S_2 = sigma(T_1 -> S_2) = T$, as required.][由 T-Abs 得 $sigma Gamma tack lambda x : sigma T_1 . sigma t_2 : sigma T_1 -> sigma S_2 = sigma(T_1 -> S_2) = T$，这正是所需。]

#bi[*Case* CT-App: $t = t_1 t_2$, $S = X$, $Gamma tack t_1 : S_1 | C_1$, $Gamma tack t_2 : S_2 | C_2$, $C = C_1 union C_2 union {S_1 = S_2 -> X}$.][*情形* CT-App：$t = t_1 t_2$，$S = X$，$Gamma tack t_1 : S_1 | C_1$，$Gamma tack t_2 : S_2 | C_2$，且 $C = C_1 union C_2 union {S_1 = S_2 -> X}$。]

#bi[By definition, $sigma$ unifies $C_1$ and $C_2$ and $sigma S_1 = sigma(S_2 -> X)$.][按定义，$sigma$ 合一 $C_1$ 与 $C_2$，且 $sigma S_1 = sigma(S_2 -> X)$。]

#bi[So $(sigma, sigma S_1)$ and $(sigma, sigma S_2)$ are solutions for $(Gamma, t_1, S_1, C_1)$ and $(Gamma, t_2, S_2, C_2)$, from which the induction hypothesis gives us $sigma Gamma tack sigma t_1 : sigma S_1$ and $sigma Gamma tack sigma t_2 : sigma S_2$.][于是 $(sigma, sigma S_1)$ 与 $(sigma, sigma S_2)$ 分别是 $(Gamma, t_1, S_1, C_1)$ 与 $(Gamma, t_2, S_2, C_2)$ 的解；由此归纳假设给出 $sigma Gamma tack sigma t_1 : sigma S_1$ 与 $sigma Gamma tack sigma t_2 : sigma S_2$。]

#bi[But since $sigma S_1 = sigma S_2 -> sigma X$, we have $sigma Gamma tack sigma t_1 : sigma S_2 -> sigma X$, and, by T-App, $sigma Gamma tack sigma(t_1 t_2) : sigma X = T$.][但既然 $sigma S_1 = sigma S_2 -> sigma X$，就有 $sigma Gamma tack sigma t_1 : sigma S_2 -> sigma X$；再由 T-App 得 $sigma Gamma tack sigma(t_1 t_2) : sigma X = T$。]

#bi[Other cases: Similar. #h(1fr) □][其他情形：类似。#h(1fr) □]

#bi[The argument for the completeness of constraint typing with respect to the ordinary typing relation is a bit more delicate, because we must deal carefully with fresh names.][论证约束定型相对于普通定型关系的完备性要更微妙一些，因为我们必须谨慎处理新名字。]

#thm("Definition", "定义", "22.3.6", "", "")

#bi[Write $sigma without cal(X)$ for the substitution that is undefined for all the variables in $cal(X)$ and otherwise behaves like $sigma$. #h(1fr) □][用 $sigma without cal(X)$ 表示这样的替换：它对 $cal(X)$ 中的所有变量未定义，而在其他变量上与 $sigma$ 行为相同。#h(1fr) □]

#thm("Theorem", "定理", "22.3.7", [Completeness of constraint typing], [约束定型的完备性])

#bi[Suppose $Gamma tack t : S |_cal(X) C$. If $(sigma, T)$ is a solution for $(Gamma, t)$ and $"dom"(sigma) inter cal(X) = emptyset$, then there is some solution $(sigma', T)$ for $(Gamma, t, S, C)$ such that $sigma' without cal(X) = sigma$. #h(1fr) □][设 $Gamma tack t : S |_cal(X) C$。若 $(sigma, T)$ 是 $(Gamma, t)$ 的解，且 $"dom"(sigma) inter cal(X) = emptyset$，则存在 $(Gamma, t, S, C)$ 的某个解 $(sigma', T)$，使得 $sigma' without cal(X) = sigma$。#h(1fr) □]

#bi[*Proof:* By induction on the given constraint typing derivation.][*证明：*对给定的约束定型推导作归纳。]

#bi[*Case* CT-Var: $t = x$, $x : S in Gamma$.][*情形* CT-Var：$t = x$，$x : S in Gamma$。]

#bi[From the assumption that $(sigma, T)$ is a solution for $(Gamma, x)$, the inversion lemma for the typing relation (9.3.1) tells us that $T = sigma S$.][由 $(sigma, T)$ 是 $(Gamma, x)$ 的解这一假定，定型关系的反演引理（9.3.1）告诉我们 $T = sigma S$。]

#bi[But then $(sigma, T)$ is also a $(Gamma, x, S, {})$-solution.][但于是 $(sigma, T)$ 也是 $(Gamma, x, S, {})$ 的解。]

#bi[*Case* CT-Abs: $t = lambda x : T_1 . t_2$, $Gamma, x : T_1 tack t_2 : S_2 |_cal(X) C$, $S = T_1 -> S_2$.][*情形* CT-Abs：$t = lambda x : T_1 . t_2$，$Gamma, x : T_1 tack t_2 : S_2 |_cal(X) C$，$S = T_1 -> S_2$。]

#bi[From the assumption that $(sigma, T)$ is a solution for $(Gamma, lambda x : T_1 . t_2)$, the inversion lemma for the typing relation yields $sigma Gamma, x : sigma T_1 tack sigma t_2 : T_2$ and $T = sigma T_1 -> T_2$ for some $T_2$.][由 $(sigma, T)$ 是 $(Gamma, lambda x : T_1 . t_2)$ 的解这一假定，定型关系的反演引理给出：对某个 $T_2$，有 $sigma Gamma, x : sigma T_1 tack sigma t_2 : T_2$ 且 $T = sigma T_1 -> T_2$。]

#bi[By the induction hypothesis, there is a solution $(sigma', T_2)$ for $((Gamma, x : T_1), t_2, S_2, C)$ such that $sigma' without cal(X)$ agrees with $sigma$.][由归纳假设，存在 $((Gamma, x : T_1), t_2, S_2, C)$ 的一个解 $(sigma', T_2)$，使得 $sigma' without cal(X)$ 与 $sigma$ 一致。]

#bi[Now, $cal(X)$ cannot include any of the type variables in $T_1$.][现在，$cal(X)$ 不可能包含 $T_1$ 中的任何类型变量。]

#bi[So $sigma' T_1 = sigma T_1$, and $sigma'(S) = sigma'(T_1 -> S_2) = sigma T_1 -> sigma' S_2 = sigma T_1 -> T_2 = T$.][因此 $sigma' T_1 = sigma T_1$，且 $sigma'(S) = sigma'(T_1 -> S_2) = sigma T_1 -> sigma' S_2 = sigma T_1 -> T_2 = T$。]

#bi[Thus, we see that $(sigma', T)$ is a solution for $(Gamma, (lambda x : T_1 . t_2), T_1 -> S_2, C)$.][于是可见 $(sigma', T)$ 是 $(Gamma, (lambda x : T_1 . t_2), T_1 -> S_2, C)$ 的解。]

#bi[*Case* CT-App: $t = t_1 t_2$, $Gamma tack t_1 : S_1 |_(cal(X)_1) C_1$, $Gamma tack t_2 : S_2 |_(cal(X)_2) C_2$, $cal(X)_1 inter cal(X)_2 = emptyset$, $cal(X)_1 inter "FV"(S_2) = emptyset$, $cal(X)_2 inter "FV"(S_1) = emptyset$, $X$ not mentioned in $cal(X)_1$, $cal(X)_2$, $S_1$, $S_2$, $C_1$, $C_2$, $S = X$, $cal(X) = cal(X)_1 union cal(X)_2 union {X}$, $C = C_1 union C_2 union {S_1 = S_2 -> X}$.][*情形* CT-App：$t = t_1 t_2$，$Gamma tack t_1 : S_1 |_(cal(X)_1) C_1$，$Gamma tack t_2 : S_2 |_(cal(X)_2) C_2$，$cal(X)_1 inter cal(X)_2 = emptyset$，$cal(X)_1 inter "FV"(S_2) = emptyset$，$cal(X)_2 inter "FV"(S_1) = emptyset$，$X$ 未在 $cal(X)_1$、$cal(X)_2$、$S_1$、$S_2$、$C_1$、$C_2$ 中提及，$S = X$，$cal(X) = cal(X)_1 union cal(X)_2 union {X}$，$C = C_1 union C_2 union {S_1 = S_2 -> X}$。]

#bi[From the assumption that $(sigma, T)$ is a solution for $(Gamma, t_1 t_2)$, the inversion lemma for the typing relation yields $sigma Gamma tack sigma t_1 : T_1 -> T$ and $sigma Gamma tack sigma t_2 : T_1$.][由 $(sigma, T)$ 是 $(Gamma, t_1 t_2)$ 的解这一假定，定型关系的反演引理给出 $sigma Gamma tack sigma t_1 : T_1 -> T$ 与 $sigma Gamma tack sigma t_2 : T_1$。]

#bi[By the induction hypothesis, there are solutions $(sigma_1, T_1 -> T)$ for $(Gamma, t_1, S_1, C_1)$ and $(sigma_2, T_1)$ for $(Gamma, t_2, S_2, C_2)$, and $sigma_1 without cal(X)_1 = sigma = sigma_2 without cal(X)_2$.][由归纳假设，存在 $(Gamma, t_1, S_1, C_1)$ 的解 $(sigma_1, T_1 -> T)$ 与 $(Gamma, t_2, S_2, C_2)$ 的解 $(sigma_2, T_1)$，且 $sigma_1 without cal(X)_1 = sigma = sigma_2 without cal(X)_2$。]

#bi[We must exhibit a substitution $sigma'$ such that: (1) $sigma' without cal(X)$ agrees with $sigma$; (2) $sigma' X = T$; (3) $sigma'$ unifies $C_1$ and $C_2$; and (4) $sigma'$ unifies ${S_1 = S_2 -> X}$, i.e., $sigma' S_1 = sigma' S_2 -> sigma' X$.][我们必须给出一个替换 $sigma'$，满足：（1）$sigma' without cal(X)$ 与 $sigma$ 一致；（2）$sigma' X = T$；（3）$sigma'$ 合一 $C_1$ 与 $C_2$；（4）$sigma'$ 合一 ${S_1 = S_2 -> X}$，即 $sigma' S_1 = sigma' S_2 -> sigma' X$。]

#bi[Define $sigma'$ as follows:][如下定义 $sigma'$：]

#align(center)[$
  sigma' = cases(
    Y |-> U &"if" Y in.not cal(X) "and" (Y, U) in sigma,
    Y_1 |-> U_1 &"if" Y_1 in cal(X)_1 "and" (Y_1, U_1) in sigma_1,
    Y_2 |-> U_2 &"if" Y_2 in cal(X)_2 "and" (Y_2, U_2) in sigma_2,
    X |-> T &,
  )
$]

#bi[Conditions (1) and (2) are obviously satisfied.][条件（1）与（2）显然得到满足。]

#bi[(3) is satisfied because $cal(X)_1$ and $cal(X)_2$ do not overlap.][（3）得到满足，因为 $cal(X)_1$ 与 $cal(X)_2$ 不重叠。]

#bi[To check (4), first note that the side-conditions about freshness guarantee that $"FV"(S_1) inter (cal(X)_2 union {X}) = emptyset$, so that $sigma' S_1 = sigma_1 S_1$.][为验证（4），首先注意关于新鲜性的边条件保证 $"FV"(S_1) inter (cal(X)_2 union {X}) = emptyset$，从而 $sigma' S_1 = sigma_1 S_1$。]

#bi[Now calculate as follows: $sigma' S_1 = sigma_1 S_1 = T_1 -> T = sigma_2 S_2 -> T = sigma' S_2 -> sigma' X = sigma'(S_2 -> X)$.][现在计算如下：$sigma' S_1 = sigma_1 S_1 = T_1 -> T = sigma_2 S_2 -> T = sigma' S_2 -> sigma' X = sigma'(S_2 -> X)$。]

#bi[Other cases: Similar. #h(1fr) □][其他情形：类似。#h(1fr) □]

#thm("Corollary", "推论", "22.3.8", "", "")

#bi[Suppose $Gamma tack t : S | C$. There is some solution for $(Gamma, t)$ iff there is some solution for $(Gamma, t, S, C)$. #h(1fr) □][设 $Gamma tack t : S | C$。$(Gamma, t)$ 有解当且仅当 $(Gamma, t, S, C)$ 有解。#h(1fr) □]

#bi[*Proof:* By Theorems 22.3.5 and 22.3.7. #h(1fr) □][*证明：*由定理 22.3.5 与 22.3.7。#h(1fr) □]
#bi[#text(weight: "bold")[Exercise 22.3.9 [Recommended, « « «]]: In a production compiler, the nondeterministic choice of a fresh type variable name in the rule CT-App would typically be replaced by a call to a function that generates a new type variable—different from all others that it ever generates, and from all type variables mentioned explicitly in the context or term being checked—each time it is called.][#text(weight: "bold")[练习 22.3.9［推荐，« « «］]：在生产级编译器中，规则 CT-App 中对新类型变量名的非确定性选取，通常会被替换为对某个函数的调用：该函数每被调用一次，就生成一个新的类型变量——它不同于该函数有史以来生成的所有其他变量，也不同于被检查的上下文或项中显式提到的所有类型变量。]

#bi[Because such global “gensym” operations work by side effects on a hidden global variable, they are difficult to reason about formally.][由于这类全局「gensym」操作通过对一个隐藏的全局变量产生副作用来工作，它们很难在形式上加以推理。]

#bi[However, we can mimic their behavior in a fairly accurate and mathematically more tractable way by “threading” a sequence of unused variable names through the constraint generation rules.][不过，我们可以把一串未用过的变量名「穿引」过约束生成规则，从而以相当精确、且在数学上更易处理的方式模拟它们的行为。]

#bi[Let $F$ denote a sequence of distinct type variable names.][设 $F$ 表示一个由互不相同的类型变量名构成的序列。]

#bi[Then, instead of writing $Gamma tack t : T |_cal(X) C$ for the constraint generation relation, we write $Gamma tack t : T |_(F | F') C$, where $Gamma$, $F$, and $t$ are inputs to the algorithm and $T$, $F'$, and $C$ are outputs.][于是，我们不再把约束生成关系写作 $Gamma tack t : T |_cal(X) C$，而写作 $Gamma tack t : T |_(F | F') C$，其中 $Gamma$、$F$ 与 $t$ 是算法的输入，$T$、$F'$ 与 $C$ 是输出。]

#bi[Whenever it needs a fresh type variable, the algorithm takes the front element of $F$ and returns the rest of $F$ as $F'$.][每当需要一个新类型变量时，算法就取 $F$ 的首元素，并把 $F$ 的其余部分作为 $F'$ 返回。]

#bi[Write out the rules for this algorithm.][请写出这个算法的规则。]

#bi[Prove that they are equivalent, in an appropriate sense, to the original constraint generation rules. #h(1fr) □][并证明它们在适当意义下与原来的约束生成规则等价。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.3.10 [Recommended, « «]]: Implement the algorithm from Exercise 22.3.9 in ML. Use the datatype][#text(weight: "bold")[练习 22.3.10［推荐，« «］]：请用 ML 实现练习 22.3.9 中的算法。类型使用如下数据类型：]

#code("type ty =
  TyBool
  | TyArr of ty * ty
  | TyId of string
  | TyNat")

#bi[for types, and][而约束集使用：]

#code("type constr = (ty * ty) list")

#bi[for constraint sets.][来表示。]

#bi[You will also need a representation for infinite sequences of fresh variable names.][你还需要一种表示无穷新变量名序列的方式。]

#bi[There are lots of ways of doing this; here is a fairly direct one using a recursive datatype:][做法有很多；下面是一种使用递归数据类型的相当直接的写法：]

#code("type nextuvar = NextUVar of string * uvargenerator
and uvargenerator = unit -> nextuvar
let uvargen =
  let rec f n () = NextUVar(\"?X_\" ^ string_of_int n, f (n+1))
  in f 0")

#bi[That is, $"uvargen"$ is a function that, when called with argument $()$, returns a value of the form $"NextUVar"(x, f)$, where $x$ is a fresh type variable name and $f$ is another function of the same form. #h(1fr) □][也就是说，$"uvargen"$ 是一个函数：当以参数 $()$ 调用它时，它返回形如 $"NextUVar"(x, f)$ 的值，其中 $x$ 是一个新的类型变量名，$f$ 是另一个同形的函数。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.3.11 [« «]]: Show how to extend the constraint generation algorithm to deal with general recursive function definitions (§11.11). #h(1fr) □][#text(weight: "bold")[练习 22.3.11 [« «]]：请说明如何扩展约束生成算法，以处理一般递归函数定义（§11.11）。#h(1fr) □]

#sec("22.4", [Unification], [合一])

#bi[To calculate solutions to constraint sets, we use the idea, due to Hindley (1969) and Milner (1978), of using unification (Robinson, 1971) to check that the set of solutions is nonempty and, if so, to find a “best” element, in the sense that all solutions can be generated straightforwardly from this one.][为计算约束集的解，我们采用 Hindley（1969）与 Milner（1978）的思想：用合一（Robinson，1971）来检验解集非空；若非空，再找出一个「最佳」元素——所谓最佳，是指所有解都能由它直接生成。]

#fig("assets/fig/fig_p349_0.png", [Figure 22-2: Unification algorithm], [图 22-2：合一算法], 100)

#thm("Definition", "定义", "22.4.1", "", "")

#bi[A substitution $sigma$ is less specific (or more general) than a substitution $sigma'$, written $sigma subset.eq.sq sigma'$, if $sigma' = gamma compose sigma$ for some substitution $gamma$. #h(1fr) □][若对某个替换 $gamma$ 有 $sigma' = gamma compose sigma$，则称替换 $sigma$ 比替换 $sigma'$ 更不具体（或更一般），记作 $sigma subset.eq.sq sigma'$。#h(1fr) □]

#thm("Definition", "定义", "22.4.2", "", "")

#bi[A principal unifier (or sometimes most general unifier) for a constraint set $C$ is a substitution $sigma$ that satisfies $C$ and such that $sigma subset.eq.sq sigma'$ for every substitution $sigma'$ satisfying $C$. #h(1fr) □][约束集 $C$ 的主合一子（有时也称最广合一子）是满足 $C$、且对每个满足 $C$ 的替换 $sigma'$ 都有 $sigma subset.eq.sq sigma'$ 的替换 $sigma$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.4.3 [«]]: Write down principal unifiers (when they exist) for the following sets of constraints:][#text(weight: "bold")[练习 22.4.3 [«]]：请写出下列约束集的主合一子（若存在的话）：]

#align(center)[$
  {X = "Nat", Y = X -> X} &quad quad {"Nat" -> "Nat" = X -> Y} \
  {X -> Y = Y -> Z, Z = U -> W} &quad quad {"Nat" = "Nat" -> Y} \
  {Y = "Nat" -> Y} &quad quad {} " (the empty set of constraints)"
$]

#block(width: 100%, align(right)[□])

#thm("Definition", "定义", "22.4.4", "", "")

#bi[The unification algorithm for types is defined in Figure 22-2.][类型的合一算法定义于图 22-2。]

#bi[The phrase “let ${S = T} union C' = C$” in the second line should be read as “choose a constraint $S = T$ from the set $C$ and let $C'$ denote the remaining constraints from $C$.” #h(1fr) □][第二行中的短语「令 ${S = T} union C' = C$」应读作「从集合 $C$ 中选出一个约束 $S = T$，并用 $C'$ 表示 $C$ 中剩余的约束」。#h(1fr) □]

#bi[The side conditions $X in.not "FV"(T)$ in the fifth line and $X in.not "FV"(S)$ in the seventh are known as the occur check.][第五行的边条件 $X in.not "FV"(T)$ 与第七行的 $X in.not "FV"(S)$ 称为出现检查。]

#bi[Their effect is to prevent the algorithm from generating a solution involving a cyclic substitution like $X |-> X -> X$, which makes no sense if we are talking about finite type expressions.][它们的作用是防止算法生成涉及循环替换（如 $X |-> X -> X$）的解；若讨论的是有限类型表达式，这样的替换毫无意义。]

#bi[(If we expand our language to include infinite type expressions—i.e. recursive types in the sense of Chapters 20 and 21—then the occur check can be omitted.)][（如果我们把语言扩充到包含无限类型表达式——即第 20、21 章意义上的递归类型——那么出现检查可以省略。）]

#thm("Theorem", "定理", "22.4.5", "", "")

#bi[The algorithm $"unify"$ always terminates, failing when given a nonunifiable constraint set as input and otherwise returning a principal unifier.][算法 $"unify"$ 总是终止：当输入为不可合一的约束集时失败，否则返回一个主合一子。]

#bi[More formally:][更形式地说：]

#bi[(1) $"unify"(C)$ halts, either by failing or by returning a substitution, for all $C$;][（1）对所有的 $C$，$"unify"(C)$ 都停机，或以失败告终，或返回一个替换；]

#bi[(2) if $"unify"(C) = sigma$, then $sigma$ is a unifier for $C$;][（2）若 $"unify"(C) = sigma$，则 $sigma$ 是 $C$ 的合一子；]

#bi[(3) if $delta$ is a unifier for $C$, then $"unify"(C) = sigma$ with $sigma subset.eq.sq delta$. #h(1fr) □][（3）若 $delta$ 是 $C$ 的合一子，则 $"unify"(C) = sigma$，且 $sigma subset.eq.sq delta$。#h(1fr) □]

#bi[*Proof:* For part (1), define the degree of a constraint set $C$ to be the pair $(m, n)$, where $m$ is the number of distinct type variables in $C$ and $n$ is the total size of the types in $C$.][*证明：*对第（1）部分，定义约束集 $C$ 的度数为对 $(m, n)$，其中 $m$ 是 $C$ 中不同类型变量的个数，$n$ 是 $C$ 中所有类型的大小之和。]

#bi[It is easy to check that each clause of the $"unify"$ algorithm either terminates immediately (with success in the first case or failure in the last) or else makes a recursive call to $"unify"$ with a constraint set of lexicographically smaller degree.][容易验证，$"unify"$ 算法的每个子句要么立即终止（第一种情形成功，最后一种情形失败），要么以字典序更小的约束集递归调用 $"unify"$。]

#bi[Part (2) is a straightforward induction on the number of recursive calls in the computation of $"unify"(C)$.][第（2）部分是对 $"unify"(C)$ 计算中递归调用次数的直接归纳。]

#bi[All the cases are trivial except for the two involving variables, which depend on the observation that, if $sigma$ unifies $[X |-> T]D$, then $sigma compose [X |-> T]$ unifies ${X = T} union D$ for any constraint set $D$.][除涉及变量的两种情形外，其余情形都是平凡的；这两种情形依赖于如下观察：若 $sigma$ 合一 $[X |-> T]D$，则对任意约束集 $D$，$sigma compose [X |-> T]$ 合一 ${X = T} union D$。]

#bi[Part (3) again proceeds by induction on the number of recursive calls in the computation of $"unify"(C)$.][第（3）部分同样对 $"unify"(C)$ 计算中递归调用次数作归纳。]

#bi[If $C$ is empty, then $"unify"(C)$ immediately returns the trivial substitution $[ ]$; since $delta = delta compose [ ]$, we have $[ ] subset.eq.sq delta$ as required.][若 $C$ 为空，则 $"unify"(C)$ 立即返回平凡替换 $[ ]$；由于 $delta = delta compose [ ]$，故如所需有 $[ ] subset.eq.sq delta$。]

#bi[If $C$ is non-empty, then $"unify"(C)$ chooses some pair $(S, T)$ from $C$ and continues by cases on the shapes of $S$ and $T$.][若 $C$ 非空，则 $"unify"(C)$ 从 $C$ 中选出一对 $(S, T)$，并按 $S$ 与 $T$ 的形状分情形继续。]

#bi[*Case:* $S = T$. Since $delta$ is a unifier for $C$, it also unifies $C'$.][*情形：*$S = T$。由于 $delta$ 是 $C$ 的合一子，它也合一 $C'$。]

#bi[By the induction hypothesis, $"unify"(C) = sigma$ with $sigma subset.eq.sq delta$, as required.][由归纳假设，$"unify"(C) = sigma$ 且 $sigma subset.eq.sq delta$，这正是所需。]

#bi[*Case:* $S = X$ and $X in.not "FV"(T)$. Since $delta$ unifies $S$ and $T$, we have $delta(X) = delta(T)$.][*情形：*$S = X$ 且 $X in.not "FV"(T)$。由于 $delta$ 合一 $S$ 与 $T$，有 $delta(X) = delta(T)$。]

#bi[So, for any type $U$, we have $delta(U) = delta([X |-> T]U)$; in particular, since $delta$ unifies $C'$, it must also unify $[X |-> T]C'$.][于是对任意类型 $U$ 有 $delta(U) = delta([X |-> T]U)$；特别地，既然 $delta$ 合一 $C'$，它必然也合一 $[X |-> T]C'$。]

#bi[The induction hypothesis then tells us that $"unify"([X |-> T]C') = sigma'$, with $delta = gamma compose sigma'$ for some $gamma$.][归纳假设于是告诉我们 $"unify"([X |-> T]C') = sigma'$，且对某个 $gamma$ 有 $delta = gamma compose sigma'$。]

#bi[Since $"unify"(C) = sigma' compose [X |-> T]$, showing that $delta = gamma compose (sigma' compose [X |-> T])$ will complete the argument.][由于 $"unify"(C) = sigma' compose [X |-> T]$，只要证明 $delta = gamma compose (sigma' compose [X |-> T])$ 即可完成论证。]

#bi[So consider any type variable $Y$. If $Y eq.not X$, then clearly $(gamma compose (sigma' compose [X |-> T]))Y = (gamma compose sigma')Y = delta Y$.][于是考虑任意类型变量 $Y$。若 $Y eq.not X$，则显然 $(gamma compose (sigma' compose [X |-> T]))Y = (gamma compose sigma')Y = delta Y$。]

#bi[On the other hand, $(gamma compose (sigma' compose [X |-> T]))X = (gamma compose sigma')T = delta X$, as we saw above.][另一方面，$(gamma compose (sigma' compose [X |-> T]))X = (gamma compose sigma')T = delta X$，正如上面所见。]

#bi[Combining these observations, we see that $delta Y = (gamma compose (sigma' compose [X |-> T]))Y$ for all variables $Y$, that is, $delta = (gamma compose (sigma' compose [X |-> T]))$.][综合这些观察可见，对所有变量 $Y$ 都有 $delta Y = (gamma compose (sigma' compose [X |-> T]))Y$，也就是说 $delta = (gamma compose (sigma' compose [X |-> T]))$。]

#bi[*Case:* $T = X$ and $X in.not "FV"(S)$. Similar.][*情形：*$T = X$ 且 $X in.not "FV"(S)$。类似。]

#bi[*Case:* $S = S_1 -> S_2$ and $T = T_1 -> T_2$. Straightforward.][*情形：*$S = S_1 -> S_2$ 且 $T = T_1 -> T_2$。直接。]

#bi[Just note that $delta$ is a unifier of ${S_1 -> S_2 = T_1 -> T_2} union C'$ iff it is a unifier of $C' union {S_1 = T_1, S_2 = T_2}$.][只需注意：$delta$ 是 ${S_1 -> S_2 = T_1 -> T_2} union C'$ 的合一子，当且仅当它是 $C' union {S_1 = T_1, S_2 = T_2}$ 的合一子。]

#bi[If none of the above cases apply to $S$ and $T$, then $"unify"(C)$ fails.][若上述情形都不适用于 $S$ 与 $T$，则 $"unify"(C)$ 失败。]

#bi[But this can happen in only two ways: either $S$ is $"Nat"$ and $T$ is an arrow type (or vice versa), or else $S = X$ and $X in T$ (or vice versa).][但这只可能以两种方式发生：要么 $S$ 是 $"Nat"$ 而 $T$ 是箭头类型（或反之），要么 $S = X$ 且 $X in T$（或反之）。]

#bi[The first case obviously contradicts the assumption that $C$ is unifiable.][第一种情形显然与 $C$ 可合一这一假定矛盾。]

#bi[To see that the second does too, recall that, by assumption, $delta S = delta T$; if $X$ occurred in $T$, then $delta T$ would always be strictly larger than $delta S$.][要看出第二种情形同样矛盾，回想按假定有 $delta S = delta T$；若 $X$ 出现在 $T$ 中，则 $delta T$ 总会严格大于 $delta S$。]

#bi[Thus, if $"unify"(C)$ fails, then $C$ is not unifiable, contradicting our assumption that $delta$ is a unifier for $C$; so this case cannot occur. #h(1fr) □][因此，若 $"unify"(C)$ 失败，则 $C$ 不可合一，这与「$delta$ 是 $C$ 的合一子」的假定矛盾；所以这种情形不可能发生。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.4.6 [Recommended, « « «]]: Implement the unification algorithm. #h(1fr) □][#text(weight: "bold")[练习 22.4.6［推荐，« « «］]：请实现合一算法。#h(1fr) □]

#sec("22.5", [Principal Types], [主类型])

#bi[We remarked above that if there is some way to instantiate the type variables in a term so that it becomes typable, then there is a most general or principal way of doing so.][上面我们提到：若存在某种方式实例化项中的类型变量使其可定型，那么就存在一种最一般或主的实例化方式。]

#bi[We now formalize this observation.][现在我们把这一观察形式化。]

#thm("Definition", "定义", "22.5.1", "", "")

#bi[A principal solution for $(Gamma, t, S, C)$ is a solution $(sigma, T)$ such that, whenever $(sigma', T')$ is also a solution for $(Gamma, t, S, C)$, we have $sigma subset.eq.sq sigma'$.][$(Gamma, t, S, C)$ 的主解是这样一个解 $(sigma, T)$：只要 $(sigma', T')$ 也是 $(Gamma, t, S, C)$ 的解，就有 $sigma subset.eq.sq sigma'$。]

#bi[When $(sigma, T)$ is a principal solution, we call $T$ a principal type of $t$ under $Gamma$. #h(1fr) □][当 $(sigma, T)$ 是主解时，我们称 $T$ 是 $t$ 在 $Gamma$ 下的一个主类型。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.5.2 [« 3]]: Find a principal type for $lambda x : X . lambda y : Y . lambda z : Z . (x z) (y z)$. #h(1fr) □][#text(weight: "bold")[练习 22.5.2 [« 3]]：请为 $lambda x : X . lambda y : Y . lambda z : Z . (x z) (y z)$ 找出一个主类型。#h(1fr) □]

#thm("Theorem", "定理", "22.5.3", [Principal types], [主类型])

#bi[If $(Gamma, t, S, C)$ has any solution, then it has a principal one.][若 $(Gamma, t, S, C)$ 有任何解，则它有一个主解。]

#bi[The unification algorithm in Figure 22-2 can be used to determine whether $(Gamma, t, S, C)$ has a solution and, if so, to calculate a principal one. #h(1fr) □][图 22-2 中的合一算法可用来判定 $(Gamma, t, S, C)$ 是否有解，并在有解时计算出一个主解。#h(1fr) □]

#bi[*Proof:* By the definition of a solution for $(Gamma, t, S, C)$ and the properties of unification. #h(1fr) □][*证明：*由 $(Gamma, t, S, C)$ 的解的定义以及合一的性质可得。#h(1fr) □]

#thm("Corollary", "推论", "22.5.4", "", "")

#bi[It is decidable whether $(Gamma, t)$ has a solution. #h(1fr) □][$(Gamma, t)$ 是否有解是可判定的。#h(1fr) □]

#bi[*Proof:* By Corollary 22.3.8 and Theorem 22.5.3. #h(1fr) □][*证明：*由推论 22.3.8 与定理 22.5.3。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 22.5.5 [Recommended, « « « 3]]: Combine the constraint generation and unification algorithms from Exercises 22.3.10 and 22.4.6 to build a typechecker that calculates principal types, taking the $"reconbase"$ checker as a starting point.][#text(weight: "bold")[练习 22.5.5［推荐，« « « 3］]：请把练习 22.3.10 与 22.4.6 中的约束生成算法与合一算法结合起来，以 $"reconbase"$ 检查器为起点，构造一个计算主类型的类型检查器。]

#bi[A typical interaction with your typechecker might look like:][与你的类型检查器的一次典型交互可能如下：]

#code("λx:X. x;
▶ <fun> : X → X
λz:ZZ. λy:YY. z (y true);
▶ <fun> : (?X0→?X1) → (Bool→?X0) → ?X1
λw:W. if true then false else w false;
▶ <fun> : (Bool→Bool) → Bool
Type variables with names like ?X0 are automatically generated.")

#bi[#text(weight: "bold")[Exercise 22.5.6 [« « «]]: What difficulties arise in extending the definitions above (22.3.2, etc.) to deal with records? How might they be addressed? #h(1fr) □][#text(weight: "bold")[练习 22.5.6 [« « «]]：把上面的定义（22.3.2 等）扩充到处理记录时，会出现哪些困难？可以如何应对？#h(1fr) □]

#bi[The idea of principal types can be used to build a type reconstruction algorithm that works more incrementally than the one we have developed here.][主类型的思想可用来构造一个比我们这里所发展的算法更具增量性的类型重建算法。]

#bi[Instead of generating all the constraints first and then trying to solve them, we can interleave generation and solving, so that the type reconstruction algorithm actually returns a principal type at each step.][我们不必先生成全部约束、再去求解，而可以把生成与求解交错进行，使类型重建算法在每一步实际上都返回一个主类型。]

#bi[The fact that the types are always principal ensures that the algorithm never needs to re-analyze a subterm: it makes only the minimum commitments needed to achieve typability at each step.][类型始终是主的这一事实，保证算法永远不需要重新分析某个子项：它在每一步只作出达到可定型性所需的最小承诺。]

#bi[One major advantage of such an algorithm is that it can pinpoint errors in the user’s program much more precisely.][这类算法的一个主要优点是，它能更精确地定位用户程序中的错误。]

#bi[#text(weight: "bold")[Exercise 22.5.7 [« « « 3]]: Modify your solution to Exercise 22.5.5 so that it performs unification incrementally and returns principal types. #h(1fr) □][#text(weight: "bold")[练习 22.5.7 [« « « 3]]：请修改你在练习 22.5.5 中的解答，使它增量地执行合一并返回主类型。#h(1fr) □]

#sec("22.6", [Implicit Type Annotations], [隐式类型标注])

#bi[Languages supporting type reconstruction typically allow programmers to completely omit type annotations on lambda-abstractions.][支持类型重建的语言通常允许程序员完全省略 lambda 抽象上的类型标注。]

#bi[One way to achieve this (as we remarked in §22.2) is simply to make the parser fill in omitted annotations with freshly generated type variables.][实现这一点的一种方式（如我们在 §22.2 所述）是让语法分析器用新生成的类型变量填补被省略的标注。]

#bi[A better alternative is to add un-annotated abstractions to the syntax of terms and a corresponding rule to the constraint typing relation.][更好的替代做法是：在项的语法中加入不带标注的抽象，并在约束定型关系中加入相应的规则。]

#rule-box(
  label: "CT-AbsInf",
  premises: (([$X in.not cal(X)$ #h(18pt) $Gamma, x : X tack t_1 : T |_cal(X) C$],),),
  conclusion: ([$Gamma tack lambda x . t_1 : X -> T |_(cal(X) union {X}) C$],),
)

#bi[This account of un-annotated abstractions is a bit more direct than regarding them as syntactic sugar.][这种对不带标注的抽象的处理，比把它们看作语法糖要更直接一些。]

#bi[It is also more expressive, in a small but useful way: if we make several copies of an un-annotated abstraction, the CT-AbsInf rule will allow us to choose a different variable as the argument type of each copy.][它在一种细小但有价值的意义上也更具表达力：若我们复制一个不带标注的抽象若干次，CT-AbsInf 规则允许我们为每个副本选取不同的变量作为其参数类型。]

#bi[By contrast, if we regard a bare abstraction as being annotated with an invisible type variable, then making copies will yield several expressions sharing the same argument type.][相比之下，若我们把裸抽象看作带有一个不可见的类型变量标注，那么复制之后得到的若干表达式将共享同一个参数类型。]

#bi[This difference is important for the discussion of let-polymorphism in the following section.][这一差别对下一节关于 let 多态的讨论很重要。]

#sec("22.7", [Let-Polymorphism], [Let 多态])

#bi[The term polymorphism refers to a range of language mechanisms that allow a single part of a program to be used with different types in different contexts (§23.2 discusses several varieties of polymorphism in more detail).][「多态」一词指一类语言机制：它们允许程序的同一部分在不同上下文中以不同类型使用（§23.2 更详细地讨论了多态的若干变体）。]

#bi[The type reconstruction algorithm shown above can be generalized to provide a simple form of polymorphism known as let-polymorphism (also ML-style or Damas-Milner polymorphism).][上面给出的类型重建算法可以推广，以提供一种称为 let 多态（也称 ML 风格多态或 Damas-Milner 多态）的简单多态形式。]

#bi[This feature was introduced in the original dialect of ML (Milner, 1978) and has been incorporated in a number of successful language designs, where it forms the basis of powerful generic libraries of commonly used structures (lists, arrays, trees, hash tables, streams, user-interface widgets, etc.).][这一特性在 ML 的原始方言中即已引入（Milner，1978），并被纳入若干成功的语言设计之中；在这些语言里，它构成了常用数据结构（表、数组、树、散列表、流、用户界面构件等）之强大通用库的基础。]

#bi[The motivation for let-polymorphism arises from examples like the following.][let 多态的动因来自下面这样的例子。]

#bi[Suppose we define and use a simple function $"double"$, which applies its first argument twice in succession to its second:][假设我们定义并使用一个简单的函数 $"double"$，它把第一个参数连续两次作用于第二个参数：]

#code("let double = λf:Nat→Nat. λa:Nat. f(f(a)) in
double (λx:Nat. succ (succ x)) 2;")

#bi[Because we want to apply $"double"$ to a function of type $"Nat" -> "Nat"$, we choose type annotations that give it type $("Nat" -> "Nat") -> ("Nat" -> "Nat")$.][由于我们想把 $"double"$ 应用于一个类型为 $"Nat" -> "Nat"$ 的函数，我们便选择相应的类型标注，使它具有类型 $("Nat" -> "Nat") -> ("Nat" -> "Nat")$。]

#bi[We can alternatively define $"double"$ so that it can be used to double a boolean function:][我们也可以换一种方式定义 $"double"$，使它可用于把一个布尔函数作用两次：]

#code("let double = λf:Bool→Bool. λa:Bool. f(f(a)) in
double (λx:Bool. x) false;")

#bi[What we cannot do is use the same $"double"$ function with both booleans and numbers: if we need both in the same program, we must define two versions that are identical except for type annotations.][我们做不到的是：让同一个 $"double"$ 函数既用于布尔值又用于数值。若同一程序中两者都需要，我们就必须定义两个除类型标注外完全相同的版本。]

#code("let doubleNat = λf:Nat→Nat. λa:Nat. f(f(a)) in
let doubleBool = λf:Bool→Bool. λa:Bool. f(f(a)) in
let a = doubleNat (λx:Nat. succ (succ x)) 1 in
let b = doubleBool (λx:Bool. x) false in
...")

#bi[Even annotating the abstractions in $"double"$ with a type variable][即使给 $"double"$ 中的抽象标注一个类型变量]

#code("let double = λf:X→X. λa:X. f(f(a)) in ...")

#bi[does not help.][也无济于事。]

#bi[For example, if we write][例如，若我们写]

#code("let double = λf:X→X. λa:X. f(f(a)) in
let a = double (λx:Nat. succ (succ x)) 1 in
let b = double (λx:Bool. x) false in ...")

#bi[then the use of $"double"$ in the definition of $a$ generates the constraint $X -> X = "Nat" -> "Nat"$, while the use of $"double"$ in the definition of $b$ generates the constraint $X -> X = "Bool" -> "Bool"$.][那么 $"double"$ 在 $a$ 的定义中的使用生成约束 $X -> X = "Nat" -> "Nat"$，而 $"double"$ 在 $b$ 的定义中的使用生成约束 $X -> X = "Bool" -> "Bool"$。]

#bi[These constraints place unsatisfiable demands on $X$, making the whole program untypable.][这些约束对 $X$ 提出了无法满足的要求，使整个程序不可定型。]

#bi[What went wrong here?][这里出了什么问题？]

#bi[The variable $X$ plays two distinct roles in the example.][在例子中，变量 $X$ 扮演了两个不同的角色。]

#bi[First, it captures the constraint that the first argument to $"double"$ in the calculation of $a$ must be a function whose domain and range types are the same as the type ($"Nat"$) of the other argument to $"double"$.][第一，它刻画了这样的约束：在计算 $a$ 时，$"double"$ 的第一个参数必须是一个函数，其定义域与值域类型都与 $"double"$ 的另一个参数的类型（$"Nat"$）相同。]

#bi[Second, it captures the constraint that the arguments to $"double"$ in the calculation of $b$ must be similarly related.][第二，它刻画了这样的约束：在计算 $b$ 时，$"double"$ 的各参数之间也必须有类似的关系。]

#bi[Unfortunately, because the same variable $X$ is used in both cases, we also end up with the spurious constraint that the second arguments to the two uses of $"double"$ must have the same type.][不幸的是，由于两种情形使用的是同一个变量 $X$，我们最终还得到了一个虚假的约束：两处使用 $"double"$ 时的第二个参数必须具有相同的类型。]

#bi[What we’d like is to break this last connection—i.e., to associate a different variable $X$ with each use of $"double"$.][我们想要的是切断最后这条联系——也就是说，让每一处使用 $"double"$ 都关联一个不同的变量 $X$。]

#bi[Fortunately, this is easily accomplished.][幸运的是，这很容易做到。]

#bi[The first step is to change the ordinary typing rule for $"let"$ so that, instead of calculating a type for the right-hand side $t_1$ and then using this as the type of the bound variable $x$ while calculating a type for the body $t_2$,][第一步是修改 $"let"$ 的普通定型规则：它不再先为右部 $t_1$ 计算一个类型、再在计算体 $t_2$ 的类型时把这个类型用作约束变量 $x$ 的类型，]

#rule-box(
  label: "T-Let",
  premises: (([$Gamma tack t_1 : T_1$],), ([$Gamma, x : T_1 tack t_2 : T_2$],)),
  conclusion: ([$Gamma tack "let" x = t_1 "in" t_2 : T_2$],),
)

#bi[it instead substitutes $t_1$ for $x$ in the body, and then typechecks this expanded expression:][而是把 $t_1$ 替换到体中的 $x$ 处，然后对这个展开后的表达式做类型检查：]

#rule-box(
  label: "T-LetPoly",
  premises: (([$Gamma tack [x |-> t_1] t_2 : T_2$],),),
  conclusion: ([$Gamma tack "let" x = t_1 "in" t_2 : T_2$],),
)

#bi[We write a constraint-typing rule for $"let"$ in a similar way:][我们用类似的方式写出 $"let"$ 的约束定型规则：]

#rule-box(
  label: "CT-LetPoly",
  premises: (([$Gamma tack [x |-> t_1] t_2 : T_2 |_cal(X) C$],),),
  conclusion: ([$Gamma tack "let" x = t_1 "in" t_2 : T_2 |_cal(X) C$],),
)

#bi[In essence, what we’ve done is to change the typing rules for $"let"$ so that they perform a step of evaluation][本质上，我们所做的是修改 $"let"$ 的定型规则，使它们先执行一步求值]

#align(center)[$ "let" x = v_1 "in" t_2 -> [x |-> v_1] t_2 $]

#bi[before calculating types.][然后再计算类型。]

#bi[The second step is to rewrite the definition of $"double"$ using the implicitly annotated lambda-abstractions from §22.6.][第二步是用 §22.6 中隐式标注的 lambda 抽象重写 $"double"$ 的定义。]

#code("let double = λf. λa. f(f(a)) in
let a = double (λx:Nat. succ (succ x)) 1 in
let b = double (λx:Bool. x) false in ...")

#bi[The combination of the constraint typing rules for $"let"$ (CT-LetPoly) and the implicitly annotated lambda-abstraction (CT-AbsInf) gives us exactly what we need: CT-LetPoly makes two copies of the definition of $"double"$, and CT-AbsInf assigns each of the abstractions a different type variable.][把 $"let"$ 的约束定型规则（CT-LetPoly）与隐式标注的 lambda 抽象（CT-AbsInf）结合起来，恰好给出我们所需的东西：CT-LetPoly 复制出 $"double"$ 定义的两份副本，而 CT-AbsInf 给每个抽象赋予不同的类型变量。]

#bi[The ordinary process of constraint solving does the rest.][其余工作由通常的约束求解过程完成。]

#bi[However, this scheme has some flaws that need to be addressed before we can use it in practice.][然而，这一方案还有一些缺陷，需要加以解决才能在实践中使用。]

#bi[One obvious one is that, if we don’t happen to actually use the $"let"$-bound variable in the body of the $"let"$, then the definition will never actually be typechecked.][一个明显的缺陷是：如果我们碰巧没有在 $"let"$ 的体中使用该 $"let"$ 约束的变量，那么这个定义实际上永远不会被类型检查。]

#bi[For example, a program like][例如，像下面这样的程序]

#code("let x = <utter garbage> in 5")

#bi[will pass the typechecker.][会通过类型检查器。]

#bi[This can be repaired by adding a premise to the typing rule][这可以通过给定型规则增加一个前提来修补：]

#rule-box(
  label: "T-LetPoly",
  premises: (([$Gamma tack [x |-> t_1] t_2 : T_2$],), ([$Gamma tack t_1 : T_1$],)),
  conclusion: ([$Gamma tack "let" x = t_1 "in" t_2 : T_2$],),
)

#bi[and a corresponding premise to CT-LetPoly, ensuring that $t_1$ is well typed.][并给 CT-LetPoly 增加相应的前提，以确保 $t_1$ 是良类型的。]

#bi[A related problem is that, if the body of the $"let"$ contains many occurrences of the $"let"$-bound variable, then the whole right-hand side of the $"let"$-definition will be checked once per occurrence, whether or not it contains any implicitly annotated lambda-abstractions.][一个相关的问题是：若 $"let"$ 的体中含有许多处对该 $"let"$ 约束变量的使用，那么 $"let"$ 定义的整个右部将按每一处使用各检查一次——无论它是否含有任何隐式标注的 lambda 抽象。]

#bi[Since the right-hand side itself can contain $"let"$-bindings, this typing rule can cause the typechecker to perform an amount of work that is exponential in the size of the original term!][由于右部本身还可能含有 $"let"$ 绑定，这条定型规则可能使类型检查器的工作量随原项的大小呈指数增长！]

#bi[To avoid this re-typechecking, practical implementations of languages with let-polymorphism actually use a more clever (though formally equivalent) re-formulation of the typing rules.][为避免这种重复的类型检查，带 let 多态的语言在实际实现中其实采用了一种更巧妙（尽管形式上等价）的定型规则重述。]

#bi[In outline, the typechecking of a term $"let" x = t_1 "in" t_2$ in a context $Gamma$ proceeds as follows:][概括地说，在上下文 $Gamma$ 中对项 $"let" x = t_1 "in" t_2$ 的类型检查按如下步骤进行：]

#bi[(1) We use the constraint typing rules to calculate a type $S_1$ and a set $C_1$ of associated constraints for the right-hand side $t_1$.][（1）我们用约束定型规则为右部 $t_1$ 计算出一个类型 $S_1$ 及一组关联约束 $C_1$。]

#bi[(2) We use unification to find a most general solution $sigma$ to the constraints $C_1$ and apply $sigma$ to $S_1$ (and $Gamma$) to obtain $t_1$’s principal type $T_1$.][（2）我们用合一为约束 $C_1$ 找出一个最一般的解 $sigma$，并把 $sigma$ 作用于 $S_1$（以及 $Gamma$），得到 $t_1$ 的主类型 $T_1$。]

#bi[(3) We generalize any variables remaining in $T_1$. If $X_1 ... X_n$ are the remaining variables, we write $forall X_1 ... X_n . T_1$ for the principal type scheme of $t_1$.][（3）我们对 $T_1$ 中剩余的任何变量作泛化。若剩余变量为 $X_1 ... X_n$，我们就写 $forall X_1 ... X_n . T_1$ 表示 $t_1$ 的主类型模式。]

#bi[One caveat is here that we need to be careful not to generalize variables in $T_1$ that are also mentioned in $Gamma$, since these correspond to real constraints between $t_1$ and its environment.][这里有一点需要注意：我们必须小心，不要泛化 $T_1$ 中那些在 $Gamma$ 里也被提到的变量，因为它们对应着 $t_1$ 与其环境之间的真实约束。]

#bi[For example, in][例如，在]

#code("λf:X→X. λx:X. let g=f in g(x);")

#bi[we should not generalize the variable $X$ in the type $X -> X$ of $g$, since doing so would allow us to type wrong programs like this one:][我们不应当泛化 $g$ 的类型 $X -> X$ 中的变量 $X$，因为这样做会使我们能够为下面这样的错误程序赋予类型：]

#code("(λf:X→X. λx:X. let g=f in g(0))
  (λx:Bool. if x then true else false)
  true;")

#bi[(4) We extend the context to record the type scheme $forall X_1 ... X_n . T_1$ for the bound variable $x$, and start typechecking the body $t_2$.][（4）我们扩充上下文，为约束变量 $x$ 记录类型模式 $forall X_1 ... X_n . T_1$，并开始对体 $t_2$ 做类型检查。]

#bi[In general, the context now associates each free variable with a type scheme, not just a type.][一般而言，上下文现在把每个自由变量与一个类型模式（而不只是一个类型）相关联。]

#bi[(5) Each time we encounter an occurrence of $x$ in $t_2$, we look up its type scheme $forall X_1 ... X_n . T_1$.][（5）每当我们遇到 $x$ 在 $t_2$ 中的一处出现，就查出它的类型模式 $forall X_1 ... X_n . T_1$。]

#bi[We now generate fresh type variables $Y_1 ... Y_n$ and use them to instantiate the type scheme, yielding $[X_1 |-> Y_1, ..., X_n |-> Y_n] T_1$, which we use as the type of $x$.][我们于是生成新的类型变量 $Y_1 ... Y_n$，用它们实例化该类型模式，得到 $[X_1 |-> Y_1, ..., X_n |-> Y_n] T_1$，并把它用作 $x$ 的类型。]

#bi[This algorithm is much more efficient than the simplistic approach of substituting away $"let"$ expressions before typechecking.][这个算法比「在做类型检查之前先把 $"let"$ 表达式替换掉」这种简单做法高效得多。]

#bi[Indeed, decades of experience have shown that in practice it appears “essentially linear” in the size of the input program.][事实上，数十年的经验表明，在实践中它的复杂度对输入程序的大小而言「基本上是线性的」。]

#bi[It therefore came as a significant surprise when Kfoury, Tiuryn, and Urzyczyn (1990) and independently Mairson (1990) showed that its worst-case complexity is still exponential!][因此，当 Kfoury、Tiuryn 与 Urzyczyn（1990）以及独立工作的 Mairson（1990）证明其最坏情形复杂度仍是指数级时，这着实令人大为惊讶！]

#bi[The example they constructed involves using deeply nested sequences of $"let"$s in the right-hand sides of other $"let"$s—rather than in their bodies, where nesting of $"let"$s is common—to build expressions whose types grow exponentially larger than the expressions themselves.][他们所构造的例子，是在其他 $"let"$ 的右部（而不是在常见的那种体中嵌套 $"let"$ 的地方）使用深度嵌套的 $"let"$ 序列，构造出这样的表达式：其类型比表达式本身呈指数级地大。]

#bi[For example, the following OCaml program, due to Mairson (1990), is well typed but takes a very long time to typecheck.][例如，下面这个由 Mairson（1990）给出的 OCaml 程序是良类型的，但类型检查要花费极长的时间。]

#code("let f0 = fun x -> (x,x) in
let f1 = fun y -> f0(f0 y) in
let f2 = fun y -> f1(f1 y) in
let f3 = fun y -> f2(f2 y) in
let f4 = fun y -> f3(f3 y) in
let f5 = fun y -> f4(f4 y) in
f5 (fun z -> z)")

#bi[To see why, try entering $"f0"$, $"f1"$, etc., one at a time, into the OCaml top-level.][要明白其中缘由，可试着把 $"f0"$、$"f1"$ 等逐个输入 OCaml 的顶层。]

#bi[See Kfoury, Tiuryn, and Urzyczyn (1994) for further discussion.][进一步的讨论参见 Kfoury、Tiuryn 与 Urzyczyn（1994）。]

#bi[A final point worth mentioning is that, in designing full-blown programming languages with let-polymorphism, we need to be a bit careful of the interaction of polymorphism and side-effecting features such as mutable storage cells.][最后值得提到的一点是：在设计具有 let 多态的完整程序设计语言时，我们需要对多态与副作用特性（如可变存储单元）之间的相互作用多加小心。]

#bi[A simple example illustrates the danger:][一个简单的例子说明了这种危险：]

#code("let r = ref (λx. x) in
  (r := (λx:Nat. succ x); (!r) true);")

#bi[Using the algorithm sketched above, we calculate $"Ref"(X -> X)$ as the principal type of the right-hand side of the $"let"$; since $X$ appears nowhere else, this type can be generalized to $forall X . "Ref"(X -> X)$, and we assign this type scheme to $r$ when we add it to the context.][用上面概述的算法，我们算出 $"Ref"(X -> X)$ 作为该 $"let"$ 右部的主类型；由于 $X$ 不在别处出现，这个类型可以泛化为 $forall X . "Ref"(X -> X)$，当把 $r$ 加入上下文时我们就给它赋予这个类型模式。]

#bi[When typechecking the assignment in the second line, we instantiate this type to $"Ref"("Nat" -> "Nat")$.][在对第二行的赋值做类型检查时，我们把该类型实例化为 $"Ref"("Nat" -> "Nat")$。]

#bi[When typechecking the third line, we instantiate it to $"Ref"("Bool" -> "Bool")$.][在对第三行做类型检查时，把它实例化为 $"Ref"("Bool" -> "Bool")$。]

#bi[But this is unsound, since when the term is evaluated it will end up applying $"succ"$ to $"true"$.][但这不可靠：因为该项求值时最终会把 $"succ"$ 应用于 $"true"$。]

#bi[The problem here is that the typing rules have gotten out of sync with the evaluation rules.][这里的问题在于，定型规则与求值规则失去了同步。]

#bi[The typing rules introduced in this section tell us that, when we see a $"let"$ expression, we should immediately substitute the right-hand side into the body.][本节引入的定型规则告诉我们：看到 $"let"$ 表达式时，应当立即把右部替换到体中。]

#bi[But the evaluation rules tell us that we may perform this substitution only after the right-hand side has been reduced to a value.][但求值规则告诉我们：只有当右部被归约为一个值之后，才可以执行这一替换。]

#bi[The typing rules see two uses of the $"ref"$ constructor, and analyze them under different assumptions, but at run time only one $"ref"$ is actually allocated.][定型规则看到两处 $"ref"$ 构造器的使用，并在不同假定下分析它们；但在运行时实际只分配了一个 $"ref"$。]

#bi[We can correct this mismatch in two ways—by adjusting evaluation or typing.][我们可以用两种方式纠正这种不匹配——调整求值，或调整定型。]

#bi[In the former case, the evaluation rule for $"let"$ would become][在前一种做法下，$"let"$ 的求值规则将变成]

#align(center)[$ "let" x = t_1 "in" t_2 -> [x |-> t_1] t_2 $]

#bi[Under this strategy, the first step in evaluating our dangerous example from above would replace $r$ by its definition, yielding][按这种策略，求值上面那个危险例子的第一步就会用 $r$ 的定义替换 $r$，得到]

#code("(ref (λx. x)) := (λx:Nat. succ x);
(!(ref (λx. x))) true;")

#bi[which is perfectly safe!][这完全安全！]

#bi[The first line creates a reference cell initially containing the identity function, and stores $(lambda x : "Nat" . "succ" x)$ into it.][第一行创建一个初始含有恒等函数的引用单元，并把 $(lambda x : "Nat" . "succ" x)$ 存入其中。]

#bi[The second creates another reference containing the identity, extracts its contents, and applies it to $"true"$.][第二行创建另一个含有恒等函数的引用，取出其内容，并把它应用于 $"true"$。]

#bi[However, this calculation also demonstrates that changing the evaluation rule to fit the typing rule gives us a language with a rather strange semantics that no longer matches standard intuitions about call-by-value evaluation order.][然而，这个计算也表明：修改求值规则去迁就定型规则，会得到一个语义相当古怪的语言，它不再符合关于按值调用求值顺序的标准直觉。]

#bi[(Imperative languages with non-CBV evaluation strategies are not unheard-of [Augustsson, 1984], but they have never become popular because of the difficulty of understanding and controlling the ordering of side effects at run time.)][（采用非按值调用求值策略的命令式语言并非闻所未闻［Augustsson，1984］，但由于难以理解和控制运行时的副作用顺序，它们从未流行起来。）]

#bi[It is better to change the typing rule to match the evaluation rule.][更好的做法是修改定型规则去迁就求值规则。]

#bi[Fortunately, this is easy: we just impose the restriction (often called the value restriction) that a $"let"$-binding can be treated polymorphically—i.e., its free type variables can be generalized—only if its right-hand side is a syntactic value.][幸运的是，这很容易：我们只需施加这样一个限制（通常称为值限制）——只有当 $"let"$ 绑定的右部是语法值时，该绑定才可以按多态方式处理，即其自由类型变量才可以被泛化。]

#bi[This means that, in the dangerous example, the type assigned to $r$ when we add it to the context will be $X -> X$, not $forall X . X -> X$.][这意味着，在那个危险例子中，把 $r$ 加入上下文时赋予它的类型将是 $X -> X$，而不是 $forall X . X -> X$。]

#bi[The constraints imposed by the second line will force $X$ to be $"Nat"$, and this will cause the typechecking of the third line to fail, since $"Nat"$ cannot be unified with $"Bool"$.][第二行施加的约束将迫使 $X$ 成为 $"Nat"$，这又会导致第三行的类型检查失败，因为 $"Nat"$ 不能与 $"Bool"$ 合一。]

#bi[The value restriction solves our problem with type safety, at some cost in expressiveness: we can no longer write programs in which the right-hand sides of $"let"$ expressions can both perform some interesting computation and be assigned a polymorphic type scheme.][值限制解决了我们的类型安全问题，但在表达力上付出了一些代价：我们再也不能写这样的程序——其中 $"let"$ 表达式的右部既能执行某些有趣的计算，又能被赋予一个多态类型模式。]

#bi[What is surprising is that this restriction makes hardly any difference in practice.][令人惊讶的是，这一限制在实践中几乎没有什么影响。]

#bi[Wright (1995) settled this point by analyzing a huge corpus of code written in an ML dialect—the 1990 definition of Standard ML (Milner, Tofte, and Harper, 1990)—that provided a more flexible $"let"$-typing rule based on weak type variables and observing that all but a tiny handful of right-hand sides were syntactic values anyway.][Wright（1995）通过分析一个用 ML 方言——1990 年版 Standard ML（Milner、Tofte 与 Harper，1990）——写成的大型代码库，解决了这一点：该方言基于弱类型变量提供了更灵活的 $"let"$ 定型规则，而观察结果是，除了极少数例外，所有右部本来就都是语法值。]

#bi[This observation more or less closed the argument, and all major languages with ML-style let-polymorphism now adopt the value restriction.][这一观察大致上终结了争论；如今所有具有 ML 风格 let 多态的主要语言都采用了值限制。]

#bi[#text(weight: "bold")[Exercise 22.7.1 [« « « 3]]: Implement the algorithm sketched in this section. #h(1fr) □][#text(weight: "bold")[练习 22.7.1 [« « « 3]]：请实现本节概述的算法。#h(1fr) □]

#sec("22.8", [Notes], [注记])

#bi[Notions of principal types for the lambda-calculus go back at least to the work of Curry in the 1950s (Curry and Feys, 1958).][lambda 演算的主类型概念至少可以追溯到 20 世纪 50 年代 Curry 的工作（Curry 与 Feys，1958）。]

#bi[An algorithm for calculating principal types based on Curry’s ideas was given by Hindley (1969); similar algorithms were discovered independently by Morris (1968) and Milner (1978).][基于 Curry 思想计算主类型的算法由 Hindley（1969）给出；类似的算法由 Morris（1968）与 Milner（1978）独立发现。]

#bi[In the world of propositional logic, the ideas go back still further, perhaps to Tarski in the 1920s and certainly to the Meredith cousins in the 1950s (Lemmon, Meredith, Meredith, Prior, and Thomas, 1957); their first implementation on a computer was by David Meredith in 1957.][在命题逻辑领域，这些思想还可以追溯得更远——或许可到 20 世纪 20 年代的 Tarski，而肯定可到 20 世纪 50 年代的 Meredith 表兄弟（Lemmon、Meredith、Meredith、Prior 与 Thomas，1957）；它们在计算机上的首次实现由 David Meredith 于 1957 年完成。]

#bi[Additional historical remarks on principal types can be found in Hindley (1997).][关于主类型的更多历史评述可见 Hindley（1997）。]

#bi[Unification (Robinson, 1971) is fundamental to many areas of computer science.][合一（Robinson，1971）是计算机科学许多领域的基础。]

#bi[Thorough introductions can be found, for example, in Baader and Nipkow (1998), Baader and Siekmann (1994), and Lassez and Plotkin (1991).][全面的介绍可见 Baader 与 Nipkow（1998）、Baader 与 Siekmann（1994）以及 Lassez 与 Plotkin（1991）等。]

#bi[ML-style let-polymorphism was first described by Milner (1978).][ML 风格的 let 多态最早由 Milner（1978）描述。]

#bi[A number of type reconstruction algorithms have been proposed, notably the classic Algorithm W (Damas and Milner) of Damas and Milner (1982; also see Lee and Yi, 1998).][人们提出了许多类型重建算法，尤其是 Damas 与 Milner（1982；另见 Lee 与 Yi，1998）的经典算法 W（Damas-Milner 算法）。]

#bi[The main difference between Algorithm W and the presentation in this chapter is that the former is specialized for “pure type reconstruction”—assigning principal types to completely untyped lambda-terms—while we have mixed type checking and type reconstruction, permitting terms to include explicit type annotations that may, but need not, contain variables.][算法 W 与本章表述的主要区别在于：前者专门针对「纯类型重建」——为完全无类型的 lambda 项赋予主类型；而我们则把类型检查与类型重建混合起来，允许项中包含显式类型标注，这些标注可以含有变量，但并非必须含有。]

#bi[This makes our technical presentation a bit more involved (especially the proof of completeness, Theorem 22.3.7, where we must be careful to keep the programmer’s type variables separate from the ones introduced by the constraint generation rules), but it meshes better with the style of the other chapters.][这使我们的技术表述稍显繁复（尤其是完备性证明，即定理 22.3.7，其中我们必须小心地把程序员的类型变量与约束生成规则引入的变量区分开），但它与其他各章的风格更为契合。]

#bi[A classic paper by Cardelli (1987) lays out a number of implementation issues.][Cardelli（1987）的一篇经典论文列出了若干实现问题。]

#bi[Other expositions of type reconstruction algorithms can be found in Appel (1998), Aho et al. (1986), and Reade (1989).][关于类型重建算法的其他阐述可见 Appel（1998）、Aho 等（1986）与 Reade（1989）。]

#bi[A particularly elegant presentation of the core system called mini-ML (Clement, Despeyroux, Despeyroux, and Kahn, 1986) often forms the basis for theoretical discussions.][对称为 mini-ML 的核心系统（Clement、Despeyroux、Despeyroux 与 Kahn，1986）有一种特别优雅的表述，常被用作理论讨论的基础。]

#bi[Tiuryn (1990) surveys a range of type reconstruction problems.][Tiuryn（1990）综述了一系列类型重建问题。]

#bi[Principal types should not be confused with the similar notion of principal typings.][不应当把主类型与类似的主定型概念相混淆。]

#bi[The difference is that, when we calculate principal types, the context $Gamma$ and term $t$ are considered as inputs to the algorithm, while the principal type $T$ is the output.][区别在于：计算主类型时，上下文 $Gamma$ 与项 $t$ 被视为算法的输入，而主类型 $T$ 是输出。]

#bi[An algorithm for calculating principal typings takes just $t$ as input and yields both $Gamma$ and $T$ as outputs—i.e., it calculates the minimal assumptions about the types of the free variables in $t$.][计算主定型的算法只以 $t$ 为输入，同时产出 $Gamma$ 与 $T$ 作为输出——也就是说，它计算关于 $t$ 中自由变量类型的最小假定。]

#bi[Principal typings are useful in supporting separate compilation and “smartest recompilation,” performing incremental type inference, and pinpointing type errors.][主定型有助于支持分离编译与「最智能重编译」、执行增量类型推导，以及精确定位类型错误。]

#bi[Unfortunately, many languages, in particular ML, have principal types but not principal typings.][不幸的是，许多语言（尤其是 ML）具有主类型，却不具有主定型。]

#bi[See Jim (1996).][参见 Jim（1996）。]

#bi[ML-style polymorphism, with its striking combination of power and simplicity, hits a “sweet spot” in the language design space; mixing it with other sophisticated typing features has often proved quite delicate.][ML 风格多态以其力量与简洁的惊人结合，命中了语言设计空间中的一个「甜点」；把它与其他精细的类型特性混合起来，往往相当微妙。]

#bi[The biggest success story in this arena is the elegant account of type reconstruction for record types proposed by Wand (1987) and further developed by Wand (1988, 1989b), Remy (1989, 1990; 1992a, 1992b, 1998), and many others.][这一领域最成功的案例是 Wand（1987）提出的、关于记录类型类型重建的优雅处理，它又由 Wand（1988，1989b）、Remy（1989，1990；1992a，1992b，1998）以及许多其他人进一步发展。]

#bi[The idea is to introduce a new kind of variable, called a row variable, that ranges not over types but over entire “rows” of field labels and associated types.][其思想是引入一种新的变量，称为行变量，它取值的范围不是类型，而是由字段标签与关联类型构成的整个「行」。]

#bi[A simple form of equational unification is used solve constraint sets involving row variables.][一种简单形式的等式合一被用来求解涉及行变量的约束集。]

#bi[See Exercise 22.5.6.][参见练习 22.5.6。]

#bi[Garrigue (1994) and others have developed related methods for variant types.][Garrigue（1994）等人为变体类型发展了相关方法。]

#bi[These techniques have been extended to general notions of type classes (Kaes, 1988; Wadler and Blott, 1989), constraint types (Odersky, Sulzmann, and Wehr, 1999), and qualified types (Jones, 1994b,a), which form the basis of Haskell’s system of type classes (Hall et al., 1996; Hudak et al., 1992; Thompson, 1999); similar ideas appear in Mercury (Somogyi, Henderson, and Conway, 1996) and Clean (Plasmeijer, 1998).][这些技术已被推广到类型类（Kaes，1988；Wadler 与 Blott，1989）、约束类型（Odersky、Sulzmann 与 Wehr，1999）以及限定类型（Jones，1994b，1994a）等一般概念，它们构成了 Haskell 类型类系统的基础（Hall 等，1996；Hudak 等，1992；Thompson，1999）；类似的思想也出现在 Mercury（Somogyi、Henderson 与 Conway，1996）与 Clean（Plasmeijer，1998）中。]

#bi[Type reconstruction for the more powerful form of impredicative polymorphism discussed in Chapter 23 was shown to be undecidable by Wells (1994).][第 23 章所讨论的更强形式的非直谓多态，其类型重建被 Wells（1994）证明是不可判定的。]

#bi[Indeed, several forms of partial type reconstruction for this system also turn out to be undecidable.][事实上，该系统的若干种部分类型重建也被证明是不可判定的。]

#bi[§23.6 and §23.8 give more information on these results and on methods for combining ML-style type reconstruction with stronger forms of polymorphism such as rank-2 polymorphism.][§23.6 与 §23.8 给出了关于这些结果、以及关于把 ML 风格类型重建与更强形式的多态（如秩 2 多态）相结合的方法的更多信息。]

#bi[For the combination of subtyping with ML-style type reconstruction, some promising initial results have been reported (Aiken and Wimmers, 1993; Eifrig, Smith, and Trifonov, 1995; Jagannathan and Wright, 1995; Trifonov and Smith, 1996; Odersky, Sulzmann, and Wehr, 1999; Flanagan and Felleisen, 1997; Pottier, 1997), but practical checkers have yet to see widespread use.][关于子类型化与 ML 风格类型重建的结合，已有一些有希望的初步结果（Aiken 与 Wimmers，1993；Eifrig、Smith 与 Trifonov，1995；Jagannathan 与 Wright，1995；Trifonov 与 Smith，1996；Odersky、Sulzmann 与 Wehr，1999；Flanagan 与 Felleisen，1997；Pottier，1997），但实用的检查器尚未得到广泛使用。]

#bi[Extending ML-style type reconstruction to handle recursive types (Chapter 20) has been shown not to pose significant difficulties (Huet, 1975, 1976).][把 ML 风格类型重建扩充到处理递归类型（第 20 章）已被证明不会带来重大困难（Huet，1975，1976）。]

#bi[The only significant difference from the algorithms presented in this chapter appears in the definition of unification, where we omit the occur check (which ordinarily ensures that the substitution returned by the unification algorithm is acyclic).][与本章所给算法的唯一重大差别出现在合一的定义中：我们省略出现检查（它通常保证合一算法返回的替换是无环的）。]

#bi[Having done this, to ensure termination we also need to modify the representation used by the unification algorithm so that it maintains sharing, e.g., using by destructive operations on (potentially cyclic) pointer structures.][这样做之后，为保证终止，我们还需要修改合一算法所使用的表示，使其保持共享——例如通过对（可能成环的）指针结构作破坏性操作来实现。]

#bi[Such representations are common in high-performance implementations.][这类表示在高性能实现中很常见。]

#bi[The mixture of type reconstruction with recursively defined terms, on the other hand, raises one tricky problem, known as polymorphic recursion.][另一方面，类型重建与递归定义项的混合会带来一个棘手的问题，称为多态递归。]

#bi[A simple (and unproblematic) typing rule for recursive function definitions in ML specifies that a recursive function can be used within the body of its definition only monomorphically (i.e., all recursive calls must have identically typed arguments and results), while occurrences in the rest of the program may be used polymorphically (with arguments and results of different types).][ML 中递归函数定义的一条简单（且无问题）的定型规则规定：递归函数在其定义体内只能以单态方式使用（即所有递归调用的参数与结果类型都必须相同），而在程序其余部分中的出现则可以多态方式使用（参数与结果可以具有不同类型）。]

#bi[Mycroft (1984) and Meertens (1983) proposed a polymorphic typing rule for recursive definitions that allows recursive calls to a recursive function from its own body to be instantiated with different types.][Mycroft（1984）与 Meertens（1983）为递归定义提出了一条多态定型规则，允许递归函数在其自身定义体内的递归调用以不同类型实例化。]

#bi[This extension, often called the Milner-Mycroft Calculus, was shown to have an undecidable reconstruction problem by Henglein (1993) and independently by Kfoury, Tiuryn, and Urzyczyn (1993a); both of these proofs depend on the undecidability of the (unrestricted) semi-unification problem, shown by Kfoury, Tiuryn, and Urzyczyn (1993b).][这一扩充通常称为 Milner-Mycroft 演算，其重建问题被 Henglein（1993）以及独立工作的 Kfoury、Tiuryn 与 Urzyczyn（1993a）证明为不可判定；这两个证明都依赖于（无限制的）半合一问题的不可判定性，而后者由 Kfoury、Tiuryn 与 Urzyczyn（1993b）证明。]
