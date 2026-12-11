#import "../template.typ": *

#chapter("26", [Bounded Quantification], [有界量化])

// 保证每个 #bi（以及规则框、代码块）不被跨页拆开，避免左右两栏错位。
#set block(breakable: false)

#bi[Many of the interesting issues in programming languages arise from interactions between features that are relatively straightforward when considered individually.][程序设计语言中许多有趣的问题，都产生于若干特性之间的相互作用——这些特性若单独考虑，都相当简单。]

#bi[This chapter introduces bounded quantification, which arises when polymorphism and subtyping are combined, substantially increasing both the expressive power of the system and its metatheoretic complexity.][本章介绍有界量化：它出现在多态与子类型化相结合之时，既大大增强了系统的表达能力，也显著增加了其元理论复杂度。]

#bi[The calculus we will be studying, called F<: (“F sub”), has played a central role in programming language research since it was developed in the mid ’80s, in particular in studies on the foundations of object-oriented programming.][我们将要研究的演算称为 $F_(<:)$（读作“F sub”），自 20 世纪 80 年代中期诞生以来，它一直在程序设计语言研究中居于核心地位，尤其是在面向对象程序设计基础的研究中。]

#sec("26.1", [Motivation], [动机])

#bi[The simplest way of combining subtyping and polymorphism is to take them as completely orthogonal features—i.e., to consider a system that is essentially the union of the systems from Chapters 15 and 23.][把子类型化与多态结合起来的最简单方式，是把它们当作完全正交的特性——也就是考虑一个本质上为第 15 章与第 23 章两个系统之并的系统。]

#bi[This system is theoretically unproblematic, and is useful for all of the reasons that subtyping and polymorphism are individually.][这个系统在理论上没有问题，并且具有子类型化与多态各自单独带来的全部用处。]

#bi[However, once we have both features in the same language, it is tempting to mix them in more interesting ways.][然而，一旦同一门语言同时具备这两种特性，我们就会忍不住以更有意思的方式把它们混合起来。]

#bi[To illustrate, let us consider a very simple example—we will see others in §26.3 and some larger and more pragmatic case studies in Chapters 27 and 32.][为说明这一点，我们先看一个非常简单的例子——§26.3 还会给出别的例子，第 27 章与第 32 章则有一些更大、更实用的案例研究。]

#bi[Suppose $f$ is the identity function on records with a numeric field $a$:][设 $f$ 是带数值字段 $a$ 的记录上的恒等函数：]

#code("f = λx:{a:Nat}. x;\n  ▶ f : {a:Nat} → {a:Nat}")

#bi[If $r_a$ is a record with an $a$ field,][若 $r_a$ 是一个含有 $a$ 字段的记录，]

#code("ra = {a=0};")

#bi[then we can apply $f$ to $r_a$—in any of the type systems that we have seen in previous chapters—yielding a record of the same type.][那么在前面各章见过的任何一种类型系统中，我们都可以把 $f$ 应用于 $r_a$，得到一个同类型的记录。]

#code("f ra;\n  ▶ {a=0} : {a:Nat}")

#bi[Similarly, if we define a larger record $r_("ab")$ with two fields, $a$ and $b$,][类似地，若定义一个大一些的记录 $r_("ab")$，它有两个字段 $a$ 与 $b$，]

#code("rab = {a=0, b=true};")

#bi[we can also apply $f$ to $r_("ab")$ by using the rule of subsumption (T-Sub, Figure 15-1) to promote the type of $r_("ab")$ to ${a: "Nat"}$ to match the type expected by $f$.][我们也可以把 $f$ 应用于 $r_("ab")$：用包含规则（T-Sub，图 15-1）把 $r_("ab")$ 的类型提升为 ${a: "Nat"}$，以匹配 $f$ 所期望的类型。]

#code("f rab;\n  ▶ {a=0, b=true} : {a:Nat}")

#bi[However, the result type of this application has only the field $a$, which means that a term like $(f thin r_("ab")).b$ will be judged ill typed.][然而，这次应用的结果类型只有字段 $a$，这意味着像 $(f thin r_("ab")).b$ 这样的项会被判定为不良类型。]

#bi[In other words, by passing $r_("ab")$ through the identity function, we have lost the ability to access its $b$ field!][换句话说，让 $r_("ab")$ 经过这个恒等函数之后，我们就失去了访问其 $b$ 字段的能力！]

#bi[Using the polymorphism of System F, we can write $f$ in a different way:][利用 System F 的多态，我们可以换一种方式书写 $f$：]

#code("fpoly = λX. λx:X. x;\n  ▶ fpoly : ∀X. X → X")

#bi[The application of $"fpoly"$ to $r_("ab")$ (and an appropriate type argument) yields the desired result:][把 $"fpoly"$ 应用于 $r_("ab")$（并给出适当的类型实参），就能得到想要的结果：]

#code("fpoly [{a:Nat, b:Bool}] rab;\n  ▶ {a=0, b=true} : {a:Nat, b:Bool}")

#bi[But in making the type of $x$ into a variable, we have given up some information that we might have wanted to use.][但把 $x$ 的类型变成类型变量之后，我们也放弃了一些可能想利用的信息。]

#bi[For example, suppose we want to write a different version of $f$ that returns a pair of its original argument and the numeric successor of its $a$ field.][例如，假设要写另一个版本的 $f$，它返回一个数对：原来的参数，以及该参数 $a$ 字段的数值后继。]

#code("f2 = λx:{a:Nat}. {orig=x, asucc=succ(x.a)};\n  ▶ f2 : {a:Nat} → {orig:{a:Nat}, asucc:Nat}")

#bi[Again, using subtyping, we can apply $f_2$ to both $r_a$ and $r_("ab")$, losing the $b$ field in the second case.][同样借助子类型化，我们可以把 $f_2$ 应用于 $r_a$ 与 $r_("ab")$，但在第二种情形下会丢掉 $b$ 字段。]

#code("f2 ra;\n  ▶ {orig={a=0}, asucc=1} : {orig:{a:Nat}, asucc:Nat}\nf2 rab;\n  ▶ {orig={a=0,b=true}, asucc=1} : {orig:{a:Nat}, asucc:Nat}")

#bi[But this time polymorphism offers us no solution.][但这一次，多态帮不了我们。]

#bi[If we replace the type of $x$ by a variable $X$ as before, we lose the constraint that $x$ must be a record with an $a$ field, which is required to compute the $"asucc"$ field of the result.][若像先前那样把 $x$ 的类型换成类型变量 $X$，我们就失去了「$x$ 必须是带 $a$ 字段的记录」这一约束，而计算结果的 $"asucc"$ 字段正需要它。]

#code("f2poly = λX. λx:X. {orig=x, asucc=succ(x.a)};\n  ▶ Error: Expected record type")

#bi[The fact about the operational behavior of $f_2$ that we want to express in its type is that it takes an argument of any record type $R$ that includes a numeric $a$ field and returns as its result a record containing a field of type $R$ and a field of type $"Nat"$.][关于 $f_2$ 的操作行为，我们想在它的类型中表达的事实是：它接受任意记录类型 $R$ 的参数，只要 $R$ 含有数值型的 $a$ 字段；并返回一个记录，其中含有一个类型为 $R$ 的字段和一个类型为 $"Nat"$ 的字段。]

#bi[We can use the subtype relation to express this concisely: $f_2$ takes an argument of any subtype $R$ of the type ${a: "Nat"}$ and returns a record containing a field of type $R$ and a field of type $"Nat"$.][用子类型关系可以简洁地表达这一点：$f_2$ 接受类型 ${a: "Nat"}$ 的任意子类型 $R$ 作为参数，并返回一个含有类型为 $R$ 的字段和类型为 $"Nat"$ 的字段的记录。]

#bi[This intuition can be formalized by introducing a subtyping constraint on the bound variable $X$ of $"f2poly"$.][只要对 $"f2poly"$ 的界变量 $X$ 引入一个子类型化约束，就能把这一直觉形式化。]

#code("f2poly = λX<:{a:Nat}. λx:X. {orig=x, asucc=succ(x.a)};\n  ▶ f2poly : ∀X<:{a:Nat}. X → {orig:X, asucc:Nat}")

#bi[This so-called *bounded quantification* is the characteristic feature of System $F_(<:)$.][这种所谓的*有界量化*，正是 $F_(<:)$ 系统的标志性特征。]

#sec("26.2", [Definitions], [定义])

#bi[Formally, $F_(<:)$ is obtained by combining the types and terms of System F from Chapter 23 with the subtype relation from Chapter 15 and refining universal quantifiers to carry subtyping constraints.][形式地说，$F_(<:)$ 是把第 23 章 System F 的类型与项同第 15 章的子类型关系结合起来，并把全称量词精化为携带子类型化约束的量词而得到的。]

#bi[Bounded existential quantifiers can be defined similarly, as we shall see in §26.5.][有界存在量词可以类似地定义，我们将在 §26.5 看到。]

#bi[There are actually two reasonable ways of defining the subtyping relation of $F_(<:)$, differing in their formulation of the rule for comparing bounded quantifiers (S-All): a more tractable but less flexible version called the *kernel rule*, and a more expressive but technically somewhat problematic *full subtyping rule*.][实际上，$F_(<:)$ 的子类型关系有两种合理的定义方式，它们的区别在于比较有界量词的规则（S-All）如何表述：一种更易处理但灵活性较差，称为*内核规则*；另一种表达能力更强，但在技术上有些麻烦，称为*完整子类型化规则*。]

#bi[We discuss both versions in detail in the following subsections, introducing the kernel variant in the first several subsections and then the full variant in §26.2.][我们将在随后几个小节详细讨论这两种版本：先在前几小节介绍内核变体，然后在 §26.2 后半部分介绍完整变体。]

#bi[When we need to be precise about which variant we are talking about, we call the versions of the whole system with these rules *kernel $F_(<:)$* and *full $F_(<:)$*, respectively.][需要明确指出讨论的是哪一种变体时，我们分别把采用这些规则的整个系统称为*内核 $F_(<:)$* 与*完整 $F_(<:)$*。]

#bi[The unqualified name $F_(<:)$ refers to both systems.][不加限定的名称 $F_(<:)$ 则同时指这两个系统。]

#bi[Figure 26-1 presents the full definition of kernel $F_(<:)$, with differences from previous systems highlighted.][图 26-1 给出内核 $F_(<:)$ 的完整定义，与先前系统不同之处以高亮标出。]

#fig("assets/fig/fig_p414_0.png", [Figure 26-1: Bounded quantification (kernel F<:)], [图 26-1：有界量化（内核 F<:）], 100)

#subsec("", [Bounded and Unbounded Quantification], [有界量化与无界量化])

#bi[One point that is immediately obvious from this figure is that the syntax of $F_(<:)$ provides only bounded quantification: the ordinary, unbounded quantification of pure System F has disappeared.][从这张图立刻可以看出一点：$F_(<:)$ 的语法只提供有界量化；纯 System F 中普通的无界量化不见了。]

#bi[The reason for this is that we do not need it: a bounded quantifier whose bound is $"Top"$ ranges over all subtypes of $"Top"$—that is, over all types.][原因是并不需要它：界为 $"Top"$ 的有界量词取遍 $"Top"$ 的所有子类型——也就是取遍所有类型。]

#bi[So we recover unbounded quantification as an abbreviation:][于是我们把无界量化恢复为一个缩写：]

$ forall X . T equiv forall X <: "Top" . T $

#bi[We use this abbreviation frequently below.][下文会经常使用这个缩写。]

#subsec("", [Scoping], [辖域])

#bi[An important technical detail that is not obvious in Figure 26-1 concerns the scoping of type variables.][图 26-1 中一个并不显眼却重要的技术细节，与类型变量的辖域有关。]

#bi[Obviously, whenever we talk about a typing statement of the form $Gamma tack t : T$, we intend that the free type variables in $t$ and $T$ should be in the domain of $Gamma$.][显然，每当我们谈论形如 $Gamma tack t : T$ 的定型陈述时，都意图让 $t$ 与 $T$ 中的自由类型变量位于 $Gamma$ 的定义域中。]

#bi[But what about free type variables appearing in the types inside $Gamma$?][可是，出现在 $Gamma$ 内部各类型中的自由类型变量又当如何？]

#bi[In particular, which of the following contexts should be considered to be well-scoped?][具体地说，下面哪些类型上下文应当被视为良辖域的？]

$ Gamma_1 = X <: "Top", y : X -> "Nat" \
  Gamma_2 = y : X -> "Nat", X <: "Top" \
  Gamma_3 = X <: {a: "Nat", b: X} \
  Gamma_4 = X <: {a: "Nat", b: Y}, Y <: {c: "Bool", d: X} $

#bi[$Gamma_1$ is certainly well-scoped: it introduces a type variable $X$ and then a term variable $y$ whose type involves $X$.][$Gamma_1$ 当然是良辖域的：它先引入类型变量 $X$，再引入一个类型涉及 $X$ 的项变量 $y$。]

#bi[A term that might give rise to this context during typechecking would have the form $lambda X <: "Top" . lambda y : X -> "Nat" . t$, and it is clear that the $X$ in the type of $y$ is bound by the enclosing $lambda$.][在类型检查中可能产生这个上下文的项应具有 $lambda X <: "Top" . lambda y : X -> "Nat" . t$ 的形式，而 $y$ 的类型中的 $X$ 显然由外层的 $lambda$ 约束。]

#bi[On the other hand, by the same reasoning $Gamma_2$ looks wrong, since in the sort of term that would give rise to it—e.g., $lambda y : X -> "Nat" . lambda X <: "Top" . t$—it is not clear what the intended scope of $X$ is.][另一方面，按同样的推理，$Gamma_2$ 看起来是错的：在会产生它的那类项中——例如 $lambda y : X -> "Nat" . lambda X <: "Top" . t$——$X$ 的意图辖域并不清楚。]

#bi[$Gamma_3$ is a more interesting case.][$Gamma_3$ 是更有意思的情形。]

#bi[We could argue that it is clear, in a term like $lambda X <: {a: "Nat", b: X} . t$, where the second $X$ is bound.][我们或许可以主张它没有问题：在 $lambda X <: {a: "Nat", b: X} . t$ 这样的项中，第二个 $X$ 是被约束的。]

#bi[All we need to do is to regard the scope of the binding for $X$ as including its own upper bound (and everything to the right of the binding, as usual).][只需把 $X$ 的绑定辖域看作包括它自己的上界（以及照例包括该绑定右侧的一切）。]

#bi[The variety of bounded quantification incorporating this refinement is called *F-bounded quantification* (Canning, Cook, Hill, Olthoff, and Mitchell, 1989b).][融入这一细化的有界量化变体称为*F 有界量化*（F-bounded quantification；Canning、Cook、Hill、Olthoff 与 Mitchell，1989b）。]

#bi[F-bounded quantification often appears in discussions of types for object-oriented programming, and has been used in the GJ language design (Bracha, Odersky, Stoutamire, and Wadler, 1998).][F 有界量化常出现在面向对象程序设计的类型讨论中，也曾用于 GJ 语言的设计（Bracha、Odersky、Stoutamire 与 Wadler，1998）。]

#bi[However, its theory is somewhat more complex than that of ordinary $F_(<:)$ (Ghelli, 1997; Baldan, Ghelli, and Raffaetà, 1999), and it only becomes really interesting when recursive types are also included in the system (no non-recursive type $X$ could satisfy a constraint like $X <: {a: "Nat", b: X}$).][不过，它的理论比普通 $F_(<:)$ 的理论更复杂一些（Ghelli，1997；Baldan、Ghelli 与 Raffaetà，1999）；而且只有当系统同时包含递归类型时，它才真正有意思（没有任何非递归类型 $X$ 能满足 $X <: {a: "Nat", b: X}$ 这样的约束）。]

#bi[Yet more general contexts like $Gamma_4$, permitting mutual recursion between type variables via their upper bounds, are not unheard of.][像 $Gamma_4$ 这样更一般的上下文——允许类型变量通过各自的上界相互递归——也并非闻所未闻。]

#bi[In such calculi, each new variable binding is generally allowed to introduce an arbitrary set of inequations involving the new variable and all the existing ones.][在这类演算中，通常允许每个新的变量绑定引入一组任意的（不）等式，涉及新变量与所有已有变量。]

#bi[We will not consider F-bounded quantification further in this book, and will take all of $Gamma_2$, $Gamma_3$, and $Gamma_4$ to be ill-scoped.][本书不再进一步考虑 F 有界量化，并把 $Gamma_2$、$Gamma_3$ 与 $Gamma_4$ 全都视为非良辖域的。]

#bi[More formally, we will require that, whenever we mention a type $T$ in a context, the free variables of $T$ should be bound in the portion of the context to the left of where $T$ appears.][更形式地说，我们要求：每当在上下文中提到一个类型 $T$，$T$ 的自由变量都应在该上下文中位于 $T$ 出现位置左侧的那一部分里被约束。]

#subsec("", [Subtyping], [子类型化])

#bi[Type variables in $F_(<:)$ have associated bounds (just as ordinary term variables have associated types), and we must keep track of these bounds during both subtyping and typechecking.][$F_(<:)$ 中的类型变量带有相伴的界（正如普通项变量带有相伴的类型），我们必须在子类型化与类型检查这两项工作中追踪这些界。]

#bi[We do this by changing the type bindings in contexts to include an upper bound for each type variable.][做法是修改上下文中的类型绑定，使每个类型变量都带有一个上界。]

#bi[These bounds are used during subtyping to justify steps of the form “the type variable $X$ is a subtype of the type $T$ because we assumed it was.”][在子类型化过程中，这些界用来证成这样的步骤：「类型变量 $X$ 是类型 $T$ 的子类型，因为我们曾如此假定。」]

#rule-box(
  label: "S-TVar",
  premises: ([$X <: T in Gamma$],),
  conclusion: ([$Gamma tack X <: T$],),
)

#bi[Adding this rule implies that subtyping now becomes a three-place relation—that is, every subtyping statement will now have the form $Gamma tack S <: T$, pronounced “$S$ is a subtype of $T$ under assumptions $Gamma$.”][加入这条规则意味着子类型化现在变成一个三元关系——也就是说，每条子类型陈述现在都具有 $Gamma tack S <: T$ 的形式，读作「在假定 $Gamma$ 下，$S$ 是 $T$ 的子类型」。]

#bi[We complete this refinement by adding contexts to all the other subtyping rules (see Figure 26-1).][我们为其他所有子类型化规则都补上上下文，从而完成这一精化（见图 26-1）。]

#bi[Besides the new rule for variables, we must also add a subtyping rule for comparing quantified types (S-All).][除了关于变量的新规则之外，还必须为比较量化类型增加一条子类型化规则（S-All）。]

#bi[Figure 26-1 gives the simpler variant, called the *kernel rule*, in which the bounds of the two quantifiers being compared must be identical.][图 26-1 给出较简单的变体，称为*内核规则*：被比较的两个量词的界必须完全相同。]

#rule-box(
  label: "S-All",
  premises: ([$Gamma, X <: U_1 tack S_2 <: T_2$],),
  conclusion: ([$Gamma tack forall X <: U_1 . S_2 <: forall X <: U_1 . T_2$],),
)

#bi[The term “kernel” comes from Cardelli and Wegner’s original paper (1985), where this variant of $F_(<:)$ was called Kernel Fun.][「内核」一词来自 Cardelli 与 Wegner 的原始论文（1985），其中把 $F_(<:)$ 的这个变体称为 Kernel Fun。]

#bi[#text(weight: "bold")[Exercise 26.2.1 [★]]: Draw a subtyping derivation tree showing that $B -> Y <: X -> B$ under the context $Gamma = B <: "Top", X <: B, Y <: X$. #h(1fr) □][#text(weight: "bold")[练习 26.2.1［★］]：在上下文 $Gamma = B <: "Top", X <: B, Y <: X$ 下，画出子类型推导树，证明 $B -> Y <: X -> B$。#h(1fr) □]

#subsec("", [Typing], [定型])

#bi[We must also refine the typing rules for ordinary universal types.][我们还必须精化普通全称类型的定型规则。]

#bi[These extensions are straightforward: in the introduction rule for bounded quantifiers, we carry the bound from the abstraction into the context during the typechecking of the body,][这些扩展很直接：在有界量词的引入规则中，我们在对体作类型检查时把抽象上的界带入上下文，]

#rule-box(
  label: "T-TAbs",
  premises: ([$Gamma, X <: T tack t_2 : T_2$],),
  conclusion: ([$Gamma tack lambda X <: T . t_2 : forall X <: T . T_2$],),
)

#bi[and in the elimination rule we check that the supplied type argument actually satisfies the bound:][而在消去规则中，我们检查所提供的类型实参确实满足该界：]

#rule-box(
  label: "T-TApp",
  premises: ([$Gamma tack t_1 : forall X <: T_(11) . T_(12)$], [$Gamma tack T_2 <: T_(11)$]),
  conclusion: ([$Gamma tack t_1 [T_2] : [X |-> T_2] T_(12)$],),
)

#bi[In kernel $F_(<:)$, two quantified types can be compared only if their upper bounds are identical.][在内核 $F_(<:)$ 中，只有当两个量化类型的上界完全相同时，才能比较它们。]

#bi[If we think of a quantifier as a sort of arrow type (whose elements are functions from types to terms), then the kernel rule corresponds to a “covariant” restriction of the standard subtyping rule for arrows, in which the domain of an arrow type is not allowed to vary in subtypes:][若把量词看作某种箭头类型（其元素是从类型到项的函​​数），那么内核规则就对应于箭头标准子类型化规则的一种「协变」限制：箭头类型的定义域不允许在子类型中变化：]

#rule-box(
  premises: ([$S_1 = T_1$], [$S_2 <: T_2$]),
  conclusion: ([$S_1 -> S_2 <: T_1 -> T_2$],),
)

#bi[This restriction looks rather unnatural, both for arrows and for quantifiers.][无论对箭头还是对量词，这种限制都显得相当不自然。]

#bi[This analogy suggests that we should refine the kernel S-All rule to allow contravariant subtyping in the “left-hand side” of bounded quantifiers, as shown in Figure 26-2.][这一类比提示我们应当精化内核 S-All 规则，允许在有界量词的「左侧」作逆变子类型化，如图 26-2 所示。]

#fig("assets/fig/fig_p417_0.png", [Figure 26-2: “Full” bounded quantification], [图 26-2：「完整」有界量化], 100)

#bi[Intuitively, the full version of S-All can be understood as follows.][直观上，完整版 S-All 可以这样理解。]

#bi[A type $T = forall X <: T_1 . T_2$ describes a collection of functions from types to values, each mapping subtypes of $T_1$ to instances of $T_2$.][类型 $T = forall X <: T_1 . T_2$ 描述的是一族从类型到值的函​​数，其中每个函数把 $T_1$ 的子类型映到 $T_2$ 的实例。]

#bi[If $T_1$ is a subtype of $S_1$, then the domain of $T$ is smaller than that of $S = forall X <: S_1 . S_2$, so $S$ is a stronger constraint and describes a smaller collection of polymorphic values.][若 $T_1$ 是 $S_1$ 的子类型，则 $T$ 的定义域比 $S = forall X <: S_1 . S_2$ 的定义域更小，因此 $S$ 是更强的约束，所描述的多态值集合也更小。]

#bi[Moreover, if, for each type $U$ that is an acceptable argument to the functions in both collections (i.e., one that satisfies the more stringent requirement $U <: T_1$), the $U$-instance of $S_2$ is a subtype of the $U$-instance of $T_2$, then $S$ is a “pointwise stronger” constraint and again describes a smaller collection of values.][此外，若对每一个可同时作为两族函数实参的类型 $U$（即满足更严格的要求 $U <: T_1$ 者），$S_2$ 的 $U$ 实例都是 $T_2$ 的 $U$ 实例的子类型，那么 $S$ 就是一个「逐点更强」的约束，同样描述更小的值集合。]

#bi[The system with just the kernel subtyping rule for quantified types is called *Kernel $F_(<:)$*.][只采用量化类型内核子类型化规则的系统称为*Kernel $F_(<:)$*。]

#bi[The same system with the full quantifier subtyping rule is called *Full $F_(<:)$*.][采用完整量词子类型化规则的同一系统称为*Full $F_(<:)$*。]

#bi[The bare name $F_(<:)$ refers ambiguously to both systems.][不加限定的名称 $F_(<:)$ 则含糊地兼指这两个系统。]

#bi[#text(weight: "bold")[Exercise 26.2.2 [★]]: Give a couple of examples of pairs of types that are related by the subtype relation of full $F_(<:)$ but are not subtypes in kernel $F_(<:)$. #h(1fr) □][#text(weight: "bold")[练习 26.2.2［★］]：给出几对类型的例子，它们在完整 $F_(<:)$ 的子类型关系下相关，但在内核 $F_(<:)$ 中不是子类型。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 26.2.3 [★★★★]]: Can you find any useful examples with this property? #h(1fr) □][#text(weight: "bold")[练习 26.2.3［★★★★］]：你能找到具有这一性质的有用例子吗？#h(1fr) □]

#sec("26.3", [Examples], [例子])

#bi[This section presents some small examples of programming in $F_(<:)$.][本节给出若干 $F_(<:)$ 程序设计的小例子。]

#bi[These examples are intended to illustrate the properties of the system, rather than to demonstrate its practical application; larger and more sophisticated examples will be found in later chapters (27 and 32).][这些例子意在说明该系统的性质，而不是展示它的实际应用；更大、更精细的例子将在后面的章节（第 27 章与第 32 章）中出现。]

#bi[All the examples in this chapter work in both kernel and full $F_(<:)$.][本章所有例子在内核 $F_(<:)$ 与完整 $F_(<:)$ 中都能成立。]

#subsec("", [Encoding Products], [编码数对])

#bi[In §23.4, we gave an encoding of pairs of numbers in System F.][在 §23.4 中，我们给出了 System F 中数对的编码。]

#bi[This encoding can easily be generalized to pairs of arbitrary types: the elements of the type][这一编码可以很容易地推广到任意类型的数对：类型]

$ "Pair" T_1 T_2 = forall X . (T_1 -> T_2 -> X) -> X $

#bi[represent pairs of $T_1$ and $T_2$.][的元素表示 $T_1$ 与 $T_2$ 的数对。]

#bi[The constructor $"pair"$ and the destructors $"fst"$ and $"snd"$ are defined as follows. (The ascription in the definition of $"pair"$ helps the typechecker print its type in a readable form.)][构造子 $"pair"$ 与解构子 $"fst"$、$"snd"$ 定义如下。（$"pair"$ 定义中的类型标注有助于类型检查器以可读的形式打印其类型。）]

#code("pair = λX. λY. λx:X. λy:Y. (λR. λp:X→Y→R. p x y) as Pair X Y;\n  ▶ pair : ∀X. ∀Y. X → Y → Pair X Y\nfst = λX. λY. λp: Pair X Y. p [X] (λx:X. λy:Y. x);\n  ▶ fst : ∀X. ∀Y. Pair X Y → X\nsnd = λX. λY. λp: Pair X Y. p [Y] (λx:X. λy:Y. y);\n  ▶ snd : ∀X. ∀Y. Pair X Y → Y")

#bi[Clearly, the same encoding can be used in $F_(<:)$, since $F_(<:)$ contains all the features of System F.][显然，同样的编码可用于 $F_(<:)$，因为 $F_(<:)$ 包含 System F 的全部特性。]

#bi[What is more interesting, though, is that this encoding also has some natural subtyping properties.][不过，更有意思的是，这个编码还具有一些自然的子类型化性质。]

#bi[In fact, the expected subtyping rule for pairs][事实上，数对所期望的子类型化规则]

#rule-box(
  premises: ([$Gamma tack S_1 <: T_1$], [$Gamma tack S_2 <: T_2$]),
  conclusion: ([$Gamma tack "Pair" S_1 S_2 <: "Pair" T_1 T_2$],),
)

#bi[follows directly from the encoding.][可直接由该编码推出。]

#bi[#text(weight: "bold")[Exercise 26.3.1 [★]]: Show this. #h(1fr) □][#text(weight: "bold")[练习 26.3.1［★］]：证明这一点。#h(1fr) □]

#subsec("", [Encoding Records], [编码记录])

#bi[It is interesting to observe that records and record types—including their subtyping laws—can actually be encoded in pure $F_(<:)$.][有意思的是，记录与记录类型——包括它们的子类型化定律——实际上可以在纯 $F_(<:)$ 中编码。]

#bi[The encoding presented here was discovered by Cardelli (1992).][这里给出的编码由 Cardelli（1992）发现。]

#bi[We begin by defining *flexible tuples* as follows.][我们先如下定义*灵活元组*。]

#bi[They are “flexible” because they can be expanded on the right during subtyping, unlike ordinary tuples.][它们之所以「灵活」，是因为与普通元组不同，它们可以在子类型化过程中向右扩展。]

#thm("Definition", "定义", "26.3.2", "", "")

#bi[For each $n >= 0$ and types $T_1$ through $T_n$, let][对每个 $n >= 0$ 以及类型 $T_1$ 到 $T_n$，令]

$ {T_i}^(i in 1..n) = "Pair" T_1 ("Pair" T_2 ... ("Pair" T_n "Top")...) $

#bi[In particular, ${} = "Top"$.][特别地，${} = "Top"$。]

#bi[Similarly, for terms $t_1$ through $t_n$, let][类似地，对项 $t_1$ 到 $t_n$，令]

$ {t_i}^(i in 1..n) = "pair" t_1 ("pair" t_2 ... ("pair" t_n "top")...) $

#bi[where we elide the type arguments to $"pair"$, for the sake of brevity. (The term $"top"$ here is just some arbitrary element of $"Top"$—i.e., an arbitrary closed, well-typed term.)][其中为简洁起见省略了传给 $"pair"$ 的类型实参。（这里的项 $"top"$ 只是 $"Top"$ 的某个任意元素——即任意一个闭合的良类型项。）]

#bi[The projection $t.n$ (again eliding type arguments) is:][投影 $t.n$（同样省略类型实参）为：]

$ t.n = "fst" ("snd" ("snd" ... ("snd" t)...)) quad (n - 1 "times") $

#bi[From this abbreviation, we immediately obtain the following rules for subtyping and typing of flexible tuples.][由这个缩写，我们立刻得到灵活元组的下列子类型化与定型规则。]

#rule-box(
  premises: ([$Gamma tack S_i <: T_i "for each" i in 1..n$],),
  conclusion: ([$Gamma tack {S_i}^(i in 1..n) <: {T_i}^(i in 1..n)$],),
)

#rule-box(
  premises: ([$Gamma tack t_i : T_i "for each" i in 1..n$],),
  conclusion: ([$Gamma tack {t_i}^(i in 1..n) : {T_i}^(i in 1..n)$],),
)

#rule-box(
  premises: ([$Gamma tack t : {T_i}^(i in 1..n)$],),
  conclusion: ([$Gamma tack t.n : T_n$],),
)

#bi[Now, let $cal(L)$ be a countable set of labels, with a fixed total ordering given by the bijective function $"label-with-index" : NN -> cal(L)$.][现在设 $cal(L)$ 是一个可数标签集合，并给定由双射 $"label-with-index" : NN -> cal(L)$ 确定的全序。]

#bi[We define records as follows.][我们如下定义记录。]

#block(breakable: false)[
#thm("Definition", "定义", "26.3.3", "", "")

#bi[Let $L$ be a finite subset of $cal(L)$ and let $S_l$ be a type for each $l in L$.][设 $L$ 是 $cal(L)$ 的有限子集，并为每个 $l in L$ 指定一个类型 $S_l$。]
]

#bi[Let $m$ be the maximal index of any element of $L$, and define][设 $m$ 为 $L$ 中任一元素的最大下标，并定义]

$ hat(S)_i = cases(
  S_l &"if" "label-with-index"(i) = l in L,
  "Top" &"otherwise"
) $

#bi[The record type ${l: S_l}^(l in L)$ is defined as the flexible tuple ${hat(S)_i}^(i in 1..m)$.][记录类型 ${l: S_l}^(l in L)$ 定义为灵活元组 ${hat(S)_i}^(i in 1..m)$。]

#bi[Similarly, if $t_l$ is a term for each $l in L$, then][类似地，若对每个 $l in L$，$t_l$ 是一个项，则]

$ hat(t)_i = cases(
  t_l &"if" "label-with-index"(i) = l in L,
  "top" &"otherwise"
) $

#bi[The record value ${l = t_l}^(l in L)$ is ${hat(t)_i}^(i in 1..m)$.][记录值 ${l = t_l}^(l in L)$ 就是 ${hat(t)_i}^(i in 1..m)$。]

#bi[The projection $t.l$ is just the tuple projection $t.i$, where $"label-with-index"(i) = l$. #h(1fr) □][投影 $t.l$ 就是元组投影 $t.i$，其中 $"label-with-index"(i) = l$。#h(1fr) □]

#bi[This encoding validates the expected rules for typing and subtyping of records (rules S-RcdWidth, S-RcdDepth, S-RcdPerm, T-Rcd, and T-Proj from Figures 15-2 and 15-3).][这一编码使记录所期望的定型与子类型化规则成立（图 15-2 与 15-3 中的规则 S-RcdWidth、S-RcdDepth、S-RcdPerm、T-Rcd 与 T-Proj）。]

#bi[However, its interest is mainly theoretical—from a practical standpoint, the reliance on a global ordering of all field labels is a serious drawback: it means that, in a language with separate compilation, numbers cannot be assigned to labels on a module-by-module basis, but must instead be assigned all at once, i.e., at link time.][然而，它的意义主要是理论上的——从实践角度看，依赖所有字段标签的全局排序是一个严重缺陷：这意味着在支持分离编译的语言中，编号不能按模块逐个分配，而必须一次性分配，即在链接时分配。]

#subsec("", [Church Encodings with Subtyping], [带子类型化的 Church 编码])

#bi[As a final illustration of the expressiveness of $F_(<:)$, let’s look at what happens when we add bounded quantification to the encoding of Church numerals in System F (§23.4).][作为 $F_(<:)$ 表达能力的最后一个例证，我们来看看把有界量化加到 System F 中 Church 数的编码（§23.4）上会发生什么。]

#bi[There, the type of Church numerals was:][在那里，Church 数的类型是：]

$ "CNat" = forall X . (X -> X) -> X -> X $

#bi[An intuitive anthropomorphic reading of this type is: “Tell me a result type $T$; now give me a function on $T$ and a ‘base element’ of $T$, and I’ll give you back another element of $T$ formed by iterating the function you gave me $n$ times over the base element you gave.”][对这个类型的一种直观的拟人化读法是：「告诉我一个结果类型 $T$；再给我一个 $T$ 上的函数和一个 $T$ 的『基元素』，我就会把所给函数在你所给基元素上迭代 $n$ 次，还给你另一个 $T$ 的元素。」]

#bi[We can generalize this by adding two bounded quantifiers and refining the types of the parameters $s$ and $z$.][我们可以通过增加两个有界量词并精化参数 $s$ 与 $z$ 的类型来推广它。]

$ "SNat" = forall X <: "Top" . forall S <: X . forall Z <: X . (X -> S) -> Z -> X $

#bi[Intuitively, this type reads: “Give me a generic result type $X$ and two subtypes $S$ and $Z$. Now give me a function that maps from the whole set $X$ into the subset $S$ and an element of the special set $Z$, and I’ll return you an element of $X$ formed by iterating the function $n$ times over the base element.”][直观上，这个类型读作：「给我一个一般的结果类型 $X$ 以及两个子类型 $S$ 与 $Z$。再给我一个从整个集合 $X$ 映入子集 $S$ 的函数，以及特殊集合 $Z$ 的一个元素，我就会把该函数在基元素上迭代 $n$ 次，返回给你一个 $X$ 的元素。」]

#bi[To see why this is interesting, consider this slightly different type:][要看出这为什么有意思，考虑下面这个略有不同的类型：]

$ "SZero" = forall X <: "Top" . forall S <: X . forall Z <: X . (X -> S) -> Z -> Z $

#bi[Although $"SZero"$ has almost the same form as $"SNat"$, it says something much stronger about the behavior of its elements, since it promises that its final result will be an element of $Z$, not just of $X$.][尽管 $"SZero"$ 的形式与 $"SNat"$ 几乎相同，但它对其元素的行为作出了强得多的断言，因为它承诺最终结果会是 $Z$ 的元素，而不仅仅是 $X$ 的元素。]

#bi[In fact, there is just one way that this can happen—namely by yielding the argument $z$ itself.][事实上，只有一种方式能做到这一点——即直接返回参数 $z$ 本身。]

#bi[In other words, the value][换句话说，值]

#code("szero = λX. λS<:X. λZ<:X. λs:X→S. λz:Z. z;\n  ▶ szero : SZero")

#bi[is the only inhabitant of the type $"SZero"$ (in the sense that every other element of $"SZero"$ behaves the same as $"szero"$).][是类型 $"SZero"$ 唯一的居留者（意思是 $"SZero"$ 的其他每个元素的行为都与 $"szero"$ 相同）。]

#bi[Since $"SZero"$ is a subtype of $"SNat"$, we also have $"szero" : "SNat"$.][由于 $"SZero"$ 是 $"SNat"$ 的子类型，我们也有 $"szero" : "SNat"$。]

#bi[On the other hand, the similar type][另一方面，类似的类型]

$ "SPos" = forall X <: "Top" . forall S <: X . forall Z <: X . (X -> S) -> Z -> S $

#bi[has more inhabitants; for example,][有更多居留者；例如，]

#code("sone  = λX. λS<:X. λZ<:X. λs:X→S. λz:Z. s z;\nstwo  = λX. λS<:X. λZ<:X. λs:X→S. λz:Z. s (s z);\nsthree = λX. λS<:X. λZ<:X. λs:X→S. λz:Z. s (s (s z));")

#bi[and so on.][如此等等。]

#bi[Indeed, $"SPos"$ is inhabited by all the elements of $"SNat"$ except $"szero"$.][确实，除了 $"szero"$ 之外，$"SNat"$ 的所有元素都居留于 $"SPos"$。]

#bi[We can similarly refine the typings of operations defined on Church numerals.][我们可以类似地精化定义在 Church 数上的各运算的定型。]

#bi[For example, the type system can be used to check that the successor function always returns a positive number:][例如，可以用类型系统检查后继函数总是返回正数：]

#code("ssucc = λn:SNat.\n        λX. λS<:X. λZ<:X. λs:X→S. λz:Z.\n        s (n [X] [S] [Z] s z);\n  ▶ ssucc : SNat → SPos")

#bi[Similarly, by refining the types of its parameters, we can write the function $"plus"$ in such a way that the typechecker gives it the type $"SPos" -> "SPos" -> "SPos"$.][类似地，通过精化各参数的类型，我们可以把函数 $"plus"$ 写成让类型检查器赋予它类型 $"SPos" -> "SPos" -> "SPos"$ 的形式。]

#code("spluspp = λn:SPos. λm:SPos.\n          λX. λS<:X. λZ<:X. λs:X→S. λz:Z.\n          n [X] [S] [S] s (m [X] [S] [Z] s z);\n  ▶ spluspp : SPos → SPos → SPos")

#bi[#text(weight: "bold")[Exercise 26.3.4 [★★]]: Write another variant of $"plus"$, identical to the one above except for type annotations, that has type $"SZero" -> "SZero" -> "SZero"$. Write one with type $"SPos" -> "SNat" -> "SPos"$. #h(1fr) □][#text(weight: "bold")[练习 26.3.4［★★］]：再写一个 $"plus"$ 的变体，除类型标注外与上面的完全相同，使其具有类型 $"SZero" -> "SZero" -> "SZero"$。再写一个具有类型 $"SPos" -> "SNat" -> "SPos"$ 的变体。#h(1fr) □]

#bi[The previous example and exercise raise an interesting point.][上一个例子与练习提出了一个有意思的问题。]

#bi[Clearly, we don’t want to write several different versions of $"plus"$ with different names and then have to decide which to apply based on the expected types of its arguments: we want to have a single version of $"plus"$ whose type contains all these possibilities—something like][显然，我们不希望写出若干个名字不同的 $"plus"$ 版本，然后还得根据参数的期望类型决定该用哪一个：我们希望有一个 $"plus"$ 版本，其类型包含所有这些可能性——就像]

$ "plus" : & "SZero" -> "SZero" -> "SZero" \
  &and "SNat" -> "SPos" -> "SPos" \
  &and "SPos" -> "SNat" -> "SPos" \
  &and "SNat" -> "SNat" -> "SNat" $

#bi[where $t : S and T$ means “$t$ has both type $S$ and type $T$.”][其中 $t : S and T$ 的意思是「$t$ 同时具有类型 $S$ 与类型 $T$」。]

#bi[The desire to support this kind of overloading has led to the study of systems combining intersection types (§15.7) with bounded quantification.][支持这种重载的愿望，促使人们研究把交类型（§15.7）与有界量化结合起来的系统。]

#bi[See Pierce (1997b).][参见 Pierce（1997b）。]

#bi[#text(weight: "bold")[Exercise 26.3.5 [Recommended, ★★]]: Following the model of $"SNat"$ and friends, generalize the type $"CBool"$ of Church booleans (§23.4) to a type $"SBool"$ and two subtypes $"STrue"$ and $"SFalse"$. Write a function $"notft"$ with type $"SFalse" -> "STrue"$ and a similar one $"nottf"$ with type $"STrue" -> "SFalse"$. #h(1fr) □][#text(weight: "bold")[练习 26.3.5［推荐，★★］]：仿照 $"SNat"$ 及其同类，把 Church 布尔值（§23.4）的类型 $"CBool"$ 推广为一个类型 $"SBool"$ 以及两个子类型 $"STrue"$ 与 $"SFalse"$。写一个具有类型 $"SFalse" -> "STrue"$ 的函数 $"notft"$，以及一个类似的、具有类型 $"STrue" -> "SFalse"$ 的函数 $"nottf"$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 26.3.6 [★]]: We observed in the introduction to this chapter that subtyping and polymorphism can be combined in a more straightforward and orthogonal way than is done in $F_(<:)$.][#text(weight: "bold")[练习 26.3.6［★］]：我们在本章导言中观察到，子类型化与多态可以按比 $F_(<:)$ 更直接、更正交的方式结合。]

#bi[We start with System F (perhaps enriched with records, etc.) and add a subtype relation (as in the simply typed lambda-calculus with subtyping) but leave quantification unbounded.][我们从 System F（或许还加上记录等）出发，加入一个子类型关系（如同带子类型化的简单类型 lambda 演算），但让量化保持无界。]

#bi[The only extension to the subtype relation is a covariant subtyping rule for the bodies of ordinary quantifiers:][对子类型关系的唯一扩展是普通量词体上的一条协变子类型化规则：]

#rule-box(
  premises: ([$S <: T$],),
  conclusion: ([$forall X . S <: forall X . T$],),
)

#bi[Which examples in this chapter can be formulated in this simpler system? #h(1fr) □][本章中哪些例子可以在这一更简单的系统中表述？#h(1fr) □]

#sec("26.4", [Safety], [安全性])

#bi[The type preservation property can be established quite directly for both the kernel and full variants of $F_(<:)$.][对内核与完整两种 $F_(<:)$ 变体，类型保持性质都可以相当直接地建立。]

#bi[We give proofs in detail here for kernel $F_(<:)$; the argument for full $F_(<:)$ is very similar.][我们在此详细给出内核 $F_(<:)$ 的证明；完整 $F_(<:)$ 的论证非常相似。]

#bi[When we consider subtyping and typechecking algorithms in Chapter 28, however, the two variants will turn out to be more different than the basic arguments in this chapter might suggest.][不过，当我们在第 28 章考虑子类型化与类型检查算法时，这两个变体的差异会比本章这些基本论证所显示的更大。]

#bi[We will find many points where the full system is much more complex to analyze than the kernel system, or indeed where the full system lacks useful properties (including decidable typechecking!) enjoyed by the kernel system.][我们会发现许多地方：完整系统比内核系统难分析得多，甚至完整系统缺少内核系统所享有的一些有用性质（包括可判定的类型检查！）。]

#bi[We begin with some preliminary technical facts about the typing and subtype relations.][我们先给出关于定型关系与子类型关系的一些预备技术事实。]

#bi[Their proofs proceed by routine induction on derivations.][它们的证明通过对推导作例行归纳得到。]

#thm("Lemma", "引理", "26.4.1", [Permutation], [置换])

#bi[Suppose that $Gamma$ is a well-formed context and that $Delta$ is a permutation of $Gamma$—that is, $Delta$ has the same bindings as $Gamma$, and their ordering in $Delta$ preserves the scopes of type variables from $Gamma$, in the sense that, if one binding in $Gamma$ introduces a type variable that is mentioned in another binding further to the right, then these bindings appear in the same order in $Delta$.][设 $Gamma$ 是良形式上下文，$Delta$ 是 $Gamma$ 的一个置换——即 $Delta$ 与 $Gamma$ 含有相同的绑定，且它们在 $Delta$ 中的顺序保持 $Gamma$ 中类型变量的辖域关系：若 $Gamma$ 中某个绑定引入了一个类型变量，而该变量在更靠右的另一个绑定中被提及，则这两个绑定在 $Delta$ 中也以相同顺序出现。]

#bi[(1) If $Gamma tack t : T$, then $Delta tack t : T$. (2) If $Gamma tack S <: T$, then $Delta tack S <: T$. #h(1fr) □][（1）若 $Gamma tack t : T$，则 $Delta tack t : T$。（2）若 $Gamma tack S <: T$，则 $Delta tack S <: T$。#h(1fr) □]

#block(breakable: false)[
#thm("Lemma", "引理", "26.4.2", [Weakening], [弱化])

#bi[(1) If $Gamma tack t : T$ and $Gamma, x : U$ is well formed, then $Gamma, x : U tack t : T$. (2) If $Gamma tack t : T$ and $Gamma, X <: U$ is well formed, then $Gamma, X <: U tack t : T$. (3) If $Gamma tack S <: T$ and $Gamma, x : U$ is well formed, then $Gamma, x : U tack S <: T$. (4) If $Gamma tack S <: T$ and $Gamma, X <: U$ is well formed, then $Gamma, X <: U tack S <: T$. #h(1fr) □][（1）若 $Gamma tack t : T$ 且 $Gamma, x : U$ 良形式，则 $Gamma, x : U tack t : T$。（2）若 $Gamma tack t : T$ 且 $Gamma, X <: U$ 良形式，则 $Gamma, X <: U tack t : T$。（3）若 $Gamma tack S <: T$ 且 $Gamma, x : U$ 良形式，则 $Gamma, x : U tack S <: T$。（4）若 $Gamma tack S <: T$ 且 $Gamma, X <: U$ 良形式，则 $Gamma, X <: U tack S <: T$。#h(1fr) □]
]

#bi[#text(weight: "bold")[Exercise 26.4.3 [★]]: Where does the proof of weakening rely on permutation? #h(1fr) □][#text(weight: "bold")[练习 26.4.3［★］]：弱化的证明在哪里依赖于置换？#h(1fr) □]

#thm("Lemma", "引理", "26.4.4", [Strengthening for term variables in subtyping derivations], [子类型推导中项变量的强化])

#bi[If $Gamma, x : T, Delta tack S <: U$, then $Gamma, Delta tack S <: U$. #h(1fr) □][若 $Gamma, x : T, Delta tack S <: U$，则 $Gamma, Delta tack S <: U$。#h(1fr) □]

#bi[*Proof:* Obvious: typing assumptions play no role in subtype derivations. #h(1fr) □][*证明：*显然：定型假定在子类型推导中不起任何作用。#h(1fr) □]

#bi[As usual, the proof of type preservation relies on several lemmas relating substitution with the typing and subtype relations.][一如往常，类型保持的证明依赖于若干把替换与定型关系和子类型关系联系起来的引理。]

#thm("Lemma", "引理", "26.4.5", [Narrowing], [窄化])

#bi[(1) If $Gamma, X <: Q, Delta tack S <: T$ and $Gamma tack P <: Q$, then $Gamma, X <: P, Delta tack S <: T$. (2) If $Gamma, X <: Q, Delta tack t : T$ and $Gamma tack P <: Q$, then $Gamma, X <: P, Delta tack t : T$.][（1）若 $Gamma, X <: Q, Delta tack S <: T$ 且 $Gamma tack P <: Q$，则 $Gamma, X <: P, Delta tack S <: T$。（2）若 $Gamma, X <: Q, Delta tack t : T$ 且 $Gamma tack P <: Q$，则 $Gamma, X <: P, Delta tack t : T$。]

#bi[These properties are often called narrowing because they involve restricting (narrowing) the range of the variable $X$. #h(1fr) □][这些性质常被称为窄化，因为它们涉及限制（窄化）变量 $X$ 的取值范围。#h(1fr) □]

#bi[*Proof:* Exercise [★]. #h(1fr) □][*证明：*练习［★］。#h(1fr) □]

#bi[Next, we have the usual lemma relating substitution and the typing relation.][接下来是通常那条把替换与定型关系联系起来的引理。]

#thm("Lemma", "引理", "26.4.6", [Substitution preserves typing], [替换保持定型])

#bi[If $Gamma, x : Q, Delta tack t : T$ and $Gamma tack q : Q$, then $Gamma, Delta tack [x |-> q]t : T$. #h(1fr) □][若 $Gamma, x : Q, Delta tack t : T$ 且 $Gamma tack q : Q$，则 $Gamma, Delta tack [x |-> q]t : T$。#h(1fr) □]

#bi[*Proof:* Induction on a derivation of $Gamma, x : Q, Delta tack t : T$, using the properties above. #h(1fr) □][*证明：*对 $Gamma, x : Q, Delta tack t : T$ 的推导作归纳，并使用上面的性质。#h(1fr) □]

#bi[Since we may substitute types for type variables during reduction, we also need a lemma relating type substitution and typing.][由于在归约过程中可能用类型替换类型变量，我们还需要一个联系类型替换与定型的引理。]

#bi[The proof of this lemma (specifically, the T-Sub case) depends on a new lemma relating substitution and subtyping.][这个引理的证明（具体来说是 T-Sub 情形）依赖于一个新的、联系替换与子类型化的引理。]

#thm("Definition", "定义", "26.4.7", "", "")

#bi[We write $[X |-> S]Gamma$ for the context obtained by substituting $S$ for $X$ in the right-hand sides of all of the bindings in $Gamma$. #h(1fr) □][我们用 $[X |-> S]Gamma$ 表示把 $Gamma$ 中所有绑定右侧的 $X$ 替换为 $S$ 所得到的上下文。#h(1fr) □]

#thm("Lemma", "引理", "26.4.8", [Type substitution preserves subtyping], [类型替换保持子类型化])

#bi[If $Gamma, X <: Q, Delta tack S <: T$ and $Gamma tack P <: Q$, then $Gamma, [X |-> P]Delta tack [X |-> P]S <: [X |-> P]T$. #h(1fr) □][若 $Gamma, X <: Q, Delta tack S <: T$ 且 $Gamma tack P <: Q$，则 $Gamma, [X |-> P]Delta tack [X |-> P]S <: [X |-> P]T$。#h(1fr) □]

#bi[Note that we need to substitute for $X$ only in the part of the environment that follows the binding of $X$, since our conventions about scoping require that the types to the left of the binding of $X$ do not contain $X$.][注意，我们只需在环境中 $X$ 绑定之后的那部分里替换 $X$，因为我们的辖域约定要求 $X$ 绑定左侧的类型不含 $X$。]

#bi[*Proof:* By induction on a derivation of $Gamma, X <: Q, Delta tack S <: T$. The only interesting cases are the last two:][*证明：*对 $Gamma, X <: Q, Delta tack S <: T$ 的推导作归纳。只有最后两种情形值得注意：]

#bi[*Case* $"S-TVar"$: $S = Y$, $Y <: T in (Gamma, X <: Q, Delta)$. There are two subcases to consider.][*情形* $"S-TVar"$：$S = Y$，$Y <: T in (Gamma, X <: Q, Delta)$。有两种子情形需要考虑。]

#bi[If $Y != X$, then the result is immediate from S-TVar.][若 $Y != X$，则结果直接由 S-TVar 得到。]

#bi[On the other hand, if $Y = X$, then we have $T = Q$ and $[X |-> P]S = P$, so the result follows from the assumption $Gamma tack P <: Q$.][另一方面，若 $Y = X$，则 $T = Q$ 且 $[X |-> P]S = P$，故结果由假定 $Gamma tack P <: Q$ 得到。]

#bi[*Case* $"S-All"$: $S = forall Z <: U_1 . S_2$, $T = forall Z <: U_1 . T_2$, $Gamma, X <: Q, Delta, Z <: U_1 tack S_2 <: T_2$.][*情形* $"S-All"$：$S = forall Z <: U_1 . S_2$，$T = forall Z <: U_1 . T_2$，$Gamma, X <: Q, Delta, Z <: U_1 tack S_2 <: T_2$。]

#bi[By the induction hypothesis, $Gamma, [X |-> P]Delta, Z <: [X |-> P]U_1 tack [X |-> P]S_2 <: [X |-> P]T_2$.][由归纳假设，$Gamma, [X |-> P]Delta, Z <: [X |-> P]U_1 tack [X |-> P]S_2 <: [X |-> P]T_2$。]

#bi[By S-All, $Gamma, [X |-> P]Delta tack forall Z <: [X |-> P]U_1 . [X |-> P]S_2 <: forall Z <: [X |-> P]U_1 . [X |-> P]T_2$, that is, $Gamma, [X |-> P]Delta tack [X |-> P](forall Z <: U_1 . S_2) <: [X |-> P](forall Z <: U_1 . T_2)$, as required. #h(1fr) □][由 S-All，$Gamma, [X |-> P]Delta tack forall Z <: [X |-> P]U_1 . [X |-> P]S_2 <: forall Z <: [X |-> P]U_1 . [X |-> P]T_2$，即 $Gamma, [X |-> P]Delta tack [X |-> P](forall Z <: U_1 . S_2) <: [X |-> P](forall Z <: U_1 . T_2)$，此即所需。#h(1fr) □]

#bi[A similar lemma relates type substitution and typing.][有一个类似的引理联系类型替换与定型。]

#thm("Lemma", "引理", "26.4.9", [Type substitution preserves typing], [类型替换保持定型])

#bi[If $Gamma, X <: Q, Delta tack t : T$ and $Gamma tack P <: Q$, then $Gamma, [X |-> P]Delta tack [X |-> P]t : [X |-> P]T$. #h(1fr) □][若 $Gamma, X <: Q, Delta tack t : T$ 且 $Gamma tack P <: Q$，则 $Gamma, [X |-> P]Delta tack [X |-> P]t : [X |-> P]T$。#h(1fr) □]

#bi[*Proof:* By induction on a derivation of $Gamma, X <: Q, Delta tack t : T$. We give just the interesting cases.][*证明：*对 $Gamma, X <: Q, Delta tack t : T$ 的推导作归纳。我们只给出值得注意的情形。]

#bi[*Case* $"T-TApp"$: $t = t_1 [T_2]$, $Gamma, X <: Q, Delta tack t_1 : forall Z <: T_(11) . T_(12)$, $T = [Z |-> T_2]T_(12)$.][*情形* $"T-TApp"$：$t = t_1 [T_2]$，$Gamma, X <: Q, Delta tack t_1 : forall Z <: T_(11) . T_(12)$，$T = [Z |-> T_2]T_(12)$。]

#bi[By the induction hypothesis, $Gamma, [X |-> P]Delta tack [X |-> P]t_1 : [X |-> P](forall Z <: T_(11) . T_(12))$, i.e., $Gamma, [X |-> P]Delta tack [X |-> P]t_1 : forall Z <: [X |-> P]T_(11) . [X |-> P]T_(12)$.][由归纳假设，$Gamma, [X |-> P]Delta tack [X |-> P]t_1 : [X |-> P](forall Z <: T_(11) . T_(12))$，即 $Gamma, [X |-> P]Delta tack [X |-> P]t_1 : forall Z <: [X |-> P]T_(11) . [X |-> P]T_(12)$。]

#bi[By T-TApp, $Gamma, [X |-> P]Delta tack [X |-> P]t_1 [[X |-> P]T_2] : [Z |-> [X |-> P]T_2]([X |-> P]T_(12))$, i.e., $Gamma, [X |-> P]Delta tack [X |-> P](t_1 [T_2]) : [X |-> P]([Z |-> T_2]T_(12))$.][由 T-TApp，$Gamma, [X |-> P]Delta tack [X |-> P]t_1 [[X |-> P]T_2] : [Z |-> [X |-> P]T_2]([X |-> P]T_(12))$，即 $Gamma, [X |-> P]Delta tack [X |-> P](t_1 [T_2]) : [X |-> P]([Z |-> T_2]T_(12))$。]

#bi[*Case* $"T-Sub"$: $Gamma, X <: Q, Delta tack t : S$, $Gamma, X <: Q, Delta tack S <: T$.][*情形* $"T-Sub"$：$Gamma, X <: Q, Delta tack t : S$，$Gamma, X <: Q, Delta tack S <: T$。]

#bi[By the induction hypothesis, $Gamma, [X |-> P]Delta tack [X |-> P]t : [X |-> P]S$. By the preservation of subtyping under substitution (Lemma 26.4.8), we have $Gamma, [X |-> P]Delta tack [X |-> P]S <: [X |-> P]T$, and the result follows by T-Sub. #h(1fr) □][由归纳假设，$Gamma, [X |-> P]Delta tack [X |-> P]t : [X |-> P]S$。由子类型化在替换下的保持（引理 26.4.8），有 $Gamma, [X |-> P]Delta tack [X |-> P]S <: [X |-> P]T$，再由 T-Sub 即得结果。#h(1fr) □]

#bi[Next, we establish some simple structural properties of subtyping.][接下来，我们建立子类型化的一些简单结构性质。]

#thm("Lemma", "引理", "26.4.10", [Inversion of the subtype relation, from right to left], [子类型关系的反演（从右到左）])

#bi[(1) If $Gamma tack S <: X$, then $S$ is a type variable. (2) If $Gamma tack S <: T_1 -> T_2$, then either $S$ is a type variable or else $S$ has the form $S_1 -> S_2$, with $Gamma tack T_1 <: S_1$ and $Gamma tack S_2 <: T_2$. (3) If $Gamma tack S <: forall X <: U_1 . T_2$, then either $S$ is a type variable or else $S$ has the form $forall X <: U_1 . S_2$ with $Gamma, X <: U_1 tack S_2 <: T_2$. #h(1fr) □][（1）若 $Gamma tack S <: X$，则 $S$ 是类型变量。（2）若 $Gamma tack S <: T_1 -> T_2$，则 $S$ 要么是类型变量，要么具有 $S_1 -> S_2$ 的形式，且 $Gamma tack T_1 <: S_1$、$Gamma tack S_2 <: T_2$。（3）若 $Gamma tack S <: forall X <: U_1 . T_2$，则 $S$ 要么是类型变量，要么具有 $forall X <: U_1 . S_2$ 的形式，且 $Gamma, X <: U_1 tack S_2 <: T_2$。#h(1fr) □]

#bi[*Proof:* Part (1) is an easy induction on subtyping derivations.][*证明：*第（1）部分是对子类型推导的简单归纳。]

#bi[The only interesting case is the rule S-Trans, which proceeds by two uses of the induction hypothesis, first on the right premise and then on the left premise.][唯一值得注意的情形是规则 S-Trans，它要两次使用归纳假设：先对右前提，再对左前提。]

#bi[The arguments for the other parts are similar, using part (1) in the transitivity cases. #h(1fr) □][其余部分的论证类似，在传递性情形中使用第（1）部分。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 26.4.11 [Recommended, ★★]]: Show the following “left to right inversion” properties:][#text(weight: "bold")[练习 26.4.11［推荐，★★］]：证明下列「从左到右反演」性质：]

#bi[(1) If $Gamma tack S_1 -> S_2 <: T$, then either $T = "Top"$ or else $T = T_1 -> T_2$ with $Gamma tack T_1 <: S_1$ and $Gamma tack S_2 <: T_2$. (2) If $Gamma tack forall X <: U . S_2 <: T$, then either $T = "Top"$ or else $T = forall X <: U . T_2$ with $Gamma, X <: U tack S_2 <: T_2$. (3) If $Gamma tack X <: T$, then either $T = "Top"$ or $T = X$ or $Gamma tack S <: T$ with $X <: S in Gamma$. (4) If $Gamma tack "Top" <: T$, then $T = "Top"$. #h(1fr) □][（1）若 $Gamma tack S_1 -> S_2 <: T$，则 $T = "Top"$，或者 $T = T_1 -> T_2$ 且 $Gamma tack T_1 <: S_1$、$Gamma tack S_2 <: T_2$。（2）若 $Gamma tack forall X <: U . S_2 <: T$，则 $T = "Top"$，或者 $T = forall X <: U . T_2$ 且 $Gamma, X <: U tack S_2 <: T_2$。（3）若 $Gamma tack X <: T$，则 $T = "Top"$，或 $T = X$，或存在 $X <: S in Gamma$ 使得 $Gamma tack S <: T$。（4）若 $Gamma tack "Top" <: T$，则 $T = "Top"$。#h(1fr) □]

#bi[Lemma 26.4.10 is used, in turn, to establish one straightforward structural property of the typing relation that is needed in the critical cases of the type preservation proof.][反过来，引理 26.4.10 又用来建立定型关系的一个直接结构性质，它在类型保持证明的关键情形中需要用到。]

#thm("Lemma", "引理", "26.4.12", "", "")

#bi[(1) If $Gamma tack lambda x : S_1 . s_2 : T$ and $Gamma tack T <: U_1 -> U_2$, then $Gamma tack U_1 <: S_1$ and there is some $S_2$ such that $Gamma, x : S_1 tack s_2 : S_2$ and $Gamma tack S_2 <: U_2$. (2) If $Gamma tack lambda X <: S_1 . s_2 : T$ and $Gamma tack T <: forall X <: U_1 . U_2$, then $U_1 = S_1$ and there is some $S_2$ such that $Gamma, X <: S_1 tack s_2 : S_2$ and $Gamma, X <: S_1 tack S_2 <: U_2$. #h(1fr) □][（1）若 $Gamma tack lambda x : S_1 . s_2 : T$ 且 $Gamma tack T <: U_1 -> U_2$，则 $Gamma tack U_1 <: S_1$，且存在某个 $S_2$ 使得 $Gamma, x : S_1 tack s_2 : S_2$ 且 $Gamma tack S_2 <: U_2$。（2）若 $Gamma tack lambda X <: S_1 . s_2 : T$ 且 $Gamma tack T <: forall X <: U_1 . U_2$，则 $U_1 = S_1$，且存在某个 $S_2$ 使得 $Gamma, X <: S_1 tack s_2 : S_2$ 且 $Gamma, X <: S_1 tack S_2 <: U_2$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations, using Lemma 26.4.10 for the induction case (rule T-Sub). #h(1fr) □][*证明：*对定型推导作直接的归纳，在归纳情形（规则 T-Sub）中使用引理 26.4.10。#h(1fr) □]

#bi[With these facts in hand, the proof of type preservation is straightforward.][有了这些事实，类型保持的证明就直截了当了。]

#thm("Theorem", "定理", "26.4.13", [Preservation], [维型性])

#bi[If $Gamma tack t : T$ and $t -> t'$, then $Gamma tack t' : T$. #h(1fr) □][若 $Gamma tack t : T$ 且 $t -> t'$，则 $Gamma tack t' : T$。#h(1fr) □]

#bi[*Proof:* By induction on a derivation of $Gamma tack t : T$. All of the cases are straightforward, using the facts established above.][*证明：*对 $Gamma tack t : T$ 的推导作归纳。所有情形都很直接，只需使用上面建立的事实。]

#bi[*Case* $"T-Var"$, $"T-Abs"$, $"T-TAbs"$: $t = x$, $t = lambda x : T_1 . t_2$, or $t = lambda X <: U . t$. These cases cannot actually arise, since we assumed $t -> t'$ and there are no evaluation rules for variables, abstractions, or type abstractions.][*情形* $"T-Var"$、$"T-Abs"$、$"T-TAbs"$：$t = x$，$t = lambda x : T_1 . t_2$，或 $t = lambda X <: U . t$。这些情形实际上不可能出现，因为我们假定了 $t -> t'$，而变量、抽象与类型抽象都没有求值规则。]

#bi[*Case* $"T-App"$: $t = t_1 t_2$, $Gamma tack t_1 : T_(11) -> T_(12)$, $T = T_(12)$, $Gamma tack t_2 : T_(11)$. By the definition of the evaluation relation, there are three subcases:][*情形* $"T-App"$：$t = t_1 t_2$，$Gamma tack t_1 : T_(11) -> T_(12)$，$T = T_(12)$，$Gamma tack t_2 : T_(11)$。按求值关系的定义，有三种子情形：]

#bi[*Subcase:* $t_1 -> t'_1$, $t' = t'_1 t_2$. Then the result follows from the induction hypothesis and T-App.][*子情形：*$t_1 -> t'_1$，$t' = t'_1 t_2$。此时结果由归纳假设与 T-App 得到。]

#bi[*Subcase:* $t_1$ is a value, $t_2 -> t'_2$, $t' = t_1 t'_2$. Ditto.][*子情形：*$t_1$ 是值，$t_2 -> t'_2$，$t' = t_1 t'_2$。同上。]

#bi[*Subcase:* $t_1 = lambda x : U_(11) . u_(12)$, $t' = [x |-> t_2]u_(12)$.][*子情形：*$t_1 = lambda x : U_(11) . u_(12)$，$t' = [x |-> t_2]u_(12)$。]

#bi[By Lemma 26.4.12, $Gamma, x : U_(11) tack u_(12) : U_(12)$ for some $U_(12)$ with $Gamma tack T_(11) <: U_(11)$ and $Gamma tack U_(12) <: T_(12)$.][由引理 26.4.12，对某个 $U_(12)$ 有 $Gamma, x : U_(11) tack u_(12) : U_(12)$，且 $Gamma tack T_(11) <: U_(11)$、$Gamma tack U_(12) <: T_(12)$。]

#bi[By the preservation of typing under substitution (Lemma 26.4.6), $Gamma tack [x |-> t_2]u_(12) : U_(12)$, from which we obtain $Gamma tack [x |-> t_2]u_(12) : T_(12)$ by T-Sub.][由定型在替换下的保持（引理 26.4.6），$Gamma tack [x |-> t_2]u_(12) : U_(12)$，再由 T-Sub 得到 $Gamma tack [x |-> t_2]u_(12) : T_(12)$。]

#bi[*Case* $"T-TApp"$: $t = t_1 [T_2]$, $Gamma tack t : forall X <: T_(11) . T_(12)$, $T = [X |-> T_2]T_(12)$, $Gamma tack T_2 <: T_(11)$. By the definition of the evaluation relation, there are two subcases:][*情形* $"T-TApp"$：$t = t_1 [T_2]$，$Gamma tack t : forall X <: T_(11) . T_(12)$，$T = [X |-> T_2]T_(12)$，$Gamma tack T_2 <: T_(11)$。按求值关系的定义，有两种子情形：]

#bi[*Subcase:* $t_1 -> t'_1$, $t' = t'_1 [T_2]$. The result follows from the induction hypothesis and T-TApp.][*子情形：*$t_1 -> t'_1$，$t' = t'_1 [T_2]$。结果由归纳假设与 T-TApp 得到。]

#bi[*Subcase:* $t_1 = lambda X <: U_(11) . u_(12)$, $t' = [X |-> T_2]u_(12)$.][*子情形：*$t_1 = lambda X <: U_(11) . u_(12)$，$t' = [X |-> T_2]u_(12)$。]

#bi[By Lemma 26.4.12, $U_(11) = T_(11)$ and $Gamma, X <: U_(11) tack u_(12) : U_(12)$ with $Gamma, X <: U_(11) tack U_(12) <: T_(12)$.][由引理 26.4.12，$U_(11) = T_(11)$，且 $Gamma, X <: U_(11) tack u_(12) : U_(12)$、$Gamma, X <: U_(11) tack U_(12) <: T_(12)$。]

#bi[By the preservation of typing under substitution (Lemma 26.4.9), $Gamma tack [X |-> T_2]u_(12) : [X |-> T_2]U_(12)$, from which $Gamma tack [X |-> T_2]u_(12) : [X |-> T_2]T_(12)$ follows by Lemma 26.4.8 and T-Sub.][由定型在替换下的保持（引理 26.4.9），$Gamma tack [X |-> T_2]u_(12) : [X |-> T_2]U_(12)$，再由引理 26.4.8 与 T-Sub 得到 $Gamma tack [X |-> T_2]u_(12) : [X |-> T_2]T_(12)$。]

#bi[*Case* $"T-Sub"$: $Gamma tack t : S$, $Gamma tack S <: T$. By the induction hypothesis, $Gamma tack t' : S$, and the result follows by T-Sub. #h(1fr) □][*情形* $"T-Sub"$：$Gamma tack t : S$，$Gamma tack S <: T$。由归纳假设，$Gamma tack t' : S$，再由 T-Sub 即得结果。#h(1fr) □]

#bi[The progress theorem for $F_(<:)$ is a straightforward extension of the one for the simply typed lambda-calculus with subtyping.][$F_(<:)$ 的可进性定理是带子类型化的简单类型 lambda 演算相应定理的直接推广。]

#bi[As always, we begin by recording a canonical forms property telling us the possible shapes of closed values of arrow and quantifier types.][一如既往，我们先记录一条典范形式性质，说明箭头类型与量词类型的闭合值可能具有的形状。]

#thm("Lemma", "引理", "26.4.14", [Canonical Forms], [典范形式])

#bi[(1) If $v$ is a closed value of type $T_1 -> T_2$, then $v$ has the form $lambda x : S_1 . t_2$. (2) If $v$ is a closed value of type $forall X <: T_1 . T_2$, then $v$ has the form $lambda X <: T_1 . t_2$. #h(1fr) □][（1）若 $v$ 是类型 $T_1 -> T_2$ 的闭合值，则 $v$ 具有 $lambda x : S_1 . t_2$ 的形式。（2）若 $v$ 是类型 $forall X <: T_1 . T_2$ 的闭合值，则 $v$ 具有 $lambda X <: T_1 . t_2$ 的形式。#h(1fr) □]

#bi[*Proof:* Both parts proceed by induction on typing derivations; we give the argument just for the second part.][*证明：*两部分都对定型推导作归纳；我们只给出第二部分的论证。]

#bi[By inspection of the typing rules, it is clear that the final rule in a derivation of $tack v : forall X <: T_1 . T_2$ must be either T-TAbs or T-Sub.][查看定型规则即可清楚：$tack v : forall X <: T_1 . T_2$ 的推导中最后一条规则必定是 T-TAbs 或 T-Sub。]

#bi[If it is T-TAbs, then the desired result is immediate from the premise of the rule.][若是 T-TAbs，则由该规则的前提立刻得到所需结论。]

#bi[So suppose the last rule is T-Sub.][于是假设最后一条规则是 T-Sub。]

#bi[From the premises of this rule, we have $tack v : S$ and $S <: forall X <: T_1 . T_2$.][由该规则的前提，我们有 $tack v : S$ 且 $S <: forall X <: T_1 . T_2$。]

#bi[From the inversion lemma (26.4.10), we know that $S$ has the form $forall X <: T_1 . S_2$.][由反演引理（26.4.10）可知 $S$ 具有 $forall X <: T_1 . S_2$ 的形式。]

#bi[The result now follows from the induction hypothesis. #h(1fr) □][现在由归纳假设即得结果。#h(1fr) □]

#bi[With this in hand, the proof of progress is straightforward.][有了这一结果，可进性的证明就直截了当了。]

#thm("Theorem", "定理", "26.4.15", [Progress], [可进性])

#bi[If $t$ is a closed, well-typed $F_(<:)$ term, then either $t$ is a value or else there is some $t'$ with $t -> t'$. #h(1fr) □][若 $t$ 是闭合的良类型 $F_(<:)$ 项，则 $t$ 要么是值，要么存在某个 $t'$ 使得 $t -> t'$。#h(1fr) □]

#bi[*Proof:* By induction on typing derivations.][*证明：*对定型推导作归纳。]

#bi[The variable case cannot occur because $t$ is closed.][变量情形不可能出现，因为 $t$ 是闭合的。]

#bi[The two cases for lambda-abstractions are immediate, since both term and type abstractions are values.][两个 lambda 抽象情形是直接的，因为项抽象与类型抽象都是值。]

#bi[The cases for application, type application, and subsumption are more interesting; we show just the latter two (term application is similar to type application).][应用、类型应用与包含三种情形更有意思；我们只展示后两种（项应用与类型应用类似）。]

#bi[*Case* $"T-TApp"$: $t = t_1 [T_2]$, $tack t_1 : forall X <: T_(11) . T_(12)$, $Gamma tack T_2 <: T_(11)$, $T = [X |-> T_2]T_(12)$.][*情形* $"T-TApp"$：$t = t_1 [T_2]$，$tack t_1 : forall X <: T_(11) . T_(12)$，$Gamma tack T_2 <: T_(11)$，$T = [X |-> T_2]T_(12)$。]

#bi[By the induction hypothesis, either $t_1$ is a value or else it can make a step of evaluation.][由归纳假设，$t_1$ 要么是值，要么可以走一步求值。]

#bi[If $t_1$ can take a step, then rule E-TApp1 applies to $t$.][若 $t_1$ 能走一步，则规则 E-TApp1 适用于 $t$。]

#bi[Otherwise, if $t_1$ is a value, then part (2) of the canonical forms lemma (26.4.14) tells us that $t_1$ has the form $lambda X <: T_(11) . t_(12)$, so rule E-TAppTAbs applies to $t$.][否则，若 $t_1$ 是值，则由典范形式引理（26.4.14）的第（2）部分可知 $t_1$ 具有 $lambda X <: T_(11) . t_(12)$ 的形式，因此规则 E-TAppTAbs 适用于 $t$。]

#bi[*Case* $"T-Sub"$: $Gamma tack t : S$, $Gamma tack S <: T$. The result follows directly from the induction hypothesis. #h(1fr) □][*情形* $"T-Sub"$：$Gamma tack t : S$，$Gamma tack S <: T$。结果直接由归纳假设得到。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 26.4.16 [★★★]]: Extend the argument in this section to full $F_(<:)$. #h(1fr) □][#text(weight: "bold")[练习 26.4.16［★★★］]：把本节的论证推广到完整 $F_(<:)$。#h(1fr) □]

#fig("assets/fig/fig_p428_0.png", [Figure 26-3: Bounded existential quantification (kernel variant)], [图 26-3：有界存在量化（内核变体）], 100)

#sec("26.5", [Bounded Existential Types], [有界存在类型])

#bi[We can add bounds to existential types (Chapter 24) just as we have done for universal types, obtaining bounded existentials as shown in Figure 26-3.][我们可以像对全称类型所做的那样，为存在类型（第 24 章）加上界，从而得到图 26-3 所示的有界存在类型。]

#bi[As with bounded universals, the subtyping rule S-Some comes in two flavors, one where the bounds of the two quantifiers being compared must be identical, and one where they may be different.][与有界全称类型一样，子类型化规则 S-Some 也有两种形式：一种要求被比较的两个量词的界完全相同，另一种允许它们不同。]

#bi[#text(weight: "bold")[Exercise 26.5.1 [★]]: What is the full variant of S-Some? #h(1fr) □][#text(weight: "bold")[练习 26.5.1［★］]：S-Some 的完整变体是什么？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 26.5.2 [★]]: In pure System F with records and existential types (but no subtyping), how many different ways can you find of choosing $T$ to make][#text(weight: "bold")[练习 26.5.2［★］]：在带记录与存在类型（但没有子类型化）的纯 System F 中，你能找到多少种不同的方式选择 $T$，使]

$ {"*Nat", {a=5, b=7}} "as" T $

#bi[well typed? If we add subtyping and bounded existentials, do we get more? #h(1fr) □][成为良类型的？若加入子类型化与有界存在类型，会得到更多方式吗？#h(1fr) □]

#bi[We saw in §24.2 how ordinary existentials can be used to implement abstract data types.][我们在 §24.2 看到，普通存在类型如何用来实现抽象数据类型。]

#bi[When we add bounds to existential quantifiers, we obtain a corresponding refinement at the level of ADTs, dubbed *partially abstract types* by Cardelli and Wegner (1985).][当为存在量词加上界时，我们在抽象数据类型层面得到相应的精化，Cardelli 与 Wegner（1985）称之为*部分抽象类型*。]

#bi[The key intuition is that a bounded existential reveals some of the structure of its representation type to the outside world, while keeping the exact identity of the representation type hidden.][关键直觉是：有界存在类型向外界揭示其表示类型的部分结构，同时仍隐藏表示类型的确切身份。]

#bi[For example, suppose we implement an ADT of counters as in §24.2, but add the bound $"Counter" <: "Nat"$ to the type annotation.][例如，假设我们像 §24.2 那样实现一个计数器 ADT，但在类型标注中加上界 $"Counter" <: "Nat"$。]

#code("counterADT =\n  {*Nat, {new = 1, get = λi:Nat. i, inc = λi:Nat. succ(i)}}\n  as {∃Counter<:Nat,\n      {new: Counter, get: Counter→Nat, inc: Counter→Counter}};\n  ▶ counterADT : {∃Counter<:Nat,\n                  {new:Counter,get:Counter→Nat,inc:Counter→Counter}}")

#bi[We can use this counter ADT exactly as we did before, binding its type and term components to the variables $"Counter"$ and $"counter"$ and then using the fields of $"counter"$ to perform operations on counters][我们可以完全像以前那样使用这个计数器 ADT：把它的类型分量与项分量分别绑定到变量 $"Counter"$ 与 $"counter"$，然后用 $"counter"$ 的字段对计数器执行操作]

#code("let {Counter,counter} = counterADT in\ncounter.get (counter.inc (counter.inc counter.new));\n  ▶ 3 : Nat")

#bi[Moreover, we are now permitted to use $"Counter"$ values directly as numbers:][此外，现在允许把 $"Counter"$ 的值直接当作数来使用：]

#code("let {Counter,counter} = counterADT in\nsucc (succ (counter.inc counter.new));\n  ▶ 4 : Nat")

#bi[On the other hand, we are still not able to use numbers as $"Counter"$s:][另一方面，我们仍然不能把数当作 $"Counter"$ 使用：]

#code("let {Counter,counter} = counterADT in\ncounter.inc 3;\n  ▶ Error: parameter type mismatch")

#bi[In effect, in this version of the counter abstraction, we have chosen to make it easier for the outside world to use counters by revealing their representation, while retaining control over how counters can be created.][实际上，在这个版本的计数器抽象中，我们选择向外界揭示计数器的表示，从而让外界更容易使用它们，同时保留对计数器如何创建的控制。]

#bi[#text(weight: "bold")[Exercise 26.5.3 [★★★]]: Suppose we want to define two abstract data types, $"Counter"$ and $"ResetCounter"$, such that (1) both ADTs provide operations $"new"$, $"get"$, and $"inc"$, (2) $"ResetCounter"$ additionally provides a $"reset"$ operation that takes a counter and returns a new counter set to some fixed value, say $1$, (3) clients of the two ADTs are allowed to use a $"ResetCounter"$ in place of a $"Counter"$ (i.e., we have $"ResetCounter" <: "Counter"$), and (4) nothing more is revealed to clients about how counters and reset counters are represented.][#text(weight: "bold")[练习 26.5.3［★★★］]：假设我们想定义两个抽象数据类型 $"Counter"$ 与 $"ResetCounter"$，使得（1）两个 ADT 都提供操作 $"new"$、$"get"$ 与 $"inc"$；（2）$"ResetCounter"$ 还额外提供一个 $"reset"$ 操作，它接受一个计数器并返回一个设为某个固定值（比如 $1$）的新计数器；（3）两个 ADT 的客户允许用 $"ResetCounter"$ 代替 $"Counter"$（即 $"ResetCounter" <: "Counter"$）；（4）不再向客户揭示关于计数器与重置计数器如何表示的更多信息。]

#bi[Can this be accomplished using bounded existential packages? #h(1fr) □][这能用有界存在类型包做到吗？#h(1fr) □]

#bi[We can make a similar refinement of our encodings of objects in terms of existentials from §24.2.][我们可以对 §24.2 中用存在类型编码对象的方式作类似的精化。]

#bi[There, the witness types of existential packages were used to represent the types of the internal states of objects, which were records of instance variables.][在那里，存在类型包的见证类型用来表示对象内部状态的类型，而内部状态是实例变量的记录。]

#bi[By using a bounded existential in place of an unbounded one, we can reveal the names and types of some, but not all, of an object’s instance variables to the outside world.][用有界存在类型代替无界存在类型，我们可以向外界揭示对象实例变量中一部分（而非全部）的名称与类型。]

#bi[For example, here is a counter object with a partially visible internal state that shows just its $x$ field while restricting the visibility of its (not very interesting) private field:][例如，下面是一个内部状态部分可见的计数器对象：它只显示其 $x$ 字段，同时限制其（并不十分有趣的）$"private"$ 字段的可见性：]

#code("c = {*{x:Nat, private:Bool},\n     {state = {x=5, private=false},\n      methods = {get = λs:{x:Nat}. s.x,\n                 inc = λs:{x:Nat,private:Bool}.\n                       {x=succ(s.x), private=s.private}}}}\n    as {∃X<:{x:Nat}, {state:X, methods: {get:X→Nat, inc:X→X}}};\n  ▶ c : {∃X<:{x:Nat}, {state:X,methods:{get:X→Nat,inc:X→X}}}")

#bi[As with our partially abstract counter ADT above, such a counter object gives us the choice of accessing its value either by invoking its $"get"$ method or by directly reaching inside and looking at the $x$ field of its state.][与我们上面那个部分抽象的计数器 ADT 一样，这样的计数器对象让我们可以选择：或者调用它的 $"get"$ 方法访问其值，或者直接深入内部查看其状态的 $x$ 字段。]

#bi[#text(weight: "bold")[Exercise 26.5.4 [★★]]: Show how to extend the encoding of existentials in terms of universals from §24.3 to an encoding of bounded existentials in terms of bounded universals.][#text(weight: "bold")[练习 26.5.4［★★］]：说明如何把 §24.3 中用全称类型编码存在类型的方式，扩展为用有界全称类型编码有界存在类型的方式。]

#bi[Check that the subtyping rule S-Some follows from the encoding and the subtyping rules for bounded universals. #h(1fr) □][验证子类型化规则 S-Some 可由该编码以及有界全称类型的子类型化规则推出。#h(1fr) □]

#sec("26.6", [Notes], [注记])

#bi[CLU (Liskov et al., 1977, 1981; Schaffert, 1978; Scheifler, 1978) appears to have been the earliest language with typesafe bounded quantification.][带类型安全有界量化的最早语言似乎是 CLU（Liskov 等，1977，1981；Schaffert，1978；Scheifler，1978）。]

#bi[CLU’s notion of parameter bounds is essentially quantification-bounded quantification (§26.2) generalized to multiple type parameters.][CLU 的参数界概念本质上就是把有界量化（§26.2）推广到多个类型参数。]

#bi[The idea of bounded quantification in the form presented here was introduced by Cardelli and Wegner (1985) in the language Fun.][这里所呈现形式的有界量化思想，由 Cardelli 与 Wegner（1985）在语言 Fun 中提出。]

#bi[Their “Kernel Fun” calculus corresponds to our kernel $F_(<:)$.][他们的 “Kernel Fun” 演算对应于我们的内核 $F_(<:)$。]

#bi[Based on earlier informal ideas by Cardelli and formalized using techniques developed by Mitchell (1984b), Fun integrated Girard-Reynolds polymorphism (Girard, 1972; Reynolds, 1974) with Cardelli’s first-order calculus of subtyping (1984).][Fun 基于 Cardelli 早先的非形式想法，并用 Mitchell（1984b）发展的技术加以形式化，把 Girard–Reynolds 多态（Girard，1972；Reynolds，1974）与 Cardelli 的一阶子类型演算（1984）结合起来。]

#bi[The original Fun was simplified and slightly generalized by Bruce and Longo (1990), and again by Curien and Ghelli (1992), yielding the calculus we call full $F_(<:)$.][最初的 Fun 先由 Bruce 与 Longo（1990）简化并略作推广，后又由 Curien 与 Ghelli（1992）简化并推广，最终得到我们称为完整 $F_(<:)$ 的演算。]

#bi[The most comprehensive paper on bounded quantification is the survey by Cardelli, Martini, Mitchell, and Scedrov (1994).][关于有界量化最全面的论文是 Cardelli、Martini、Mitchell 与 Scedrov（1994）的综述。]

#bi[$F_(<:)$ and its relatives have been studied extensively by programming language theorists and designers.][$F_(<:)$ 及其亲属系统已被程序设计语言理论家与设计者广泛研究。]

#bi[Cardelli and Wegner’s survey paper gives the first programming examples using bounded quantification; more are developed in Cardelli’s study of power kinds (1988a).][Cardelli 与 Wegner 的综述论文给出了使用有界量化的第一批程序设计例子；更多例子在 Cardelli 关于幂种类的研究（1988a）中得到发展。]

#bi[Curien and Ghelli (1992, Ghelli, 1990) address a number of syntactic properties of $F_(<:)$.][Curien 与 Ghelli（1992；Ghelli，1990）讨论了 $F_(<:)$ 的若干语法性质。]

#bi[Semantic aspects of closely related systems have been studied by Bruce and Longo (1990), Martini (1988), Breazu-Tannen, Coquand, Gunter, and Scedrov (1991), Cardone (1989), Cardelli and Longo (1991), Cardelli, Martini, Mitchell, and Scedrov (1994), Curien and Ghelli (1992, 1991), and Bruce and Mitchell (1992).][密切相关系统的语义方面已由 Bruce 与 Longo（1990）、Martini（1988）、Breazu-Tannen、Coquand、Gunter 与 Scedrov（1991）、Cardone（1989）、Cardelli 与 Longo（1991）、Cardelli、Martini、Mitchell 与 Scedrov（1994）、Curien 与 Ghelli（1992，1991）以及 Bruce 与 Mitchell（1992）研究过。]

#bi[$F_(<:)$ has been extended to include record types and richer notions of inheritance by Cardelli and Mitchell (1991), Bruce (Bruce, 1991), Cardelli (1992), and Canning, Cook, Hill, Olthoff, and Mitchell (1989b).][$F_(<:)$ 已被 Cardelli 与 Mitchell（1991）、Bruce（Bruce，1991）、Cardelli（1992）以及 Canning、Cook、Hill、Olthoff 与 Mitchell（1989b）扩展，以包含记录类型与更丰富的继承概念。]

#bi[Bounded quantification also plays a key role in Cardelli’s programming language Quest (1991, Cardelli and Longo, 1991), in the Abel language developed at HP Labs (Canning, Cook, Hill, and Olthoff, 1989a; Canning, Cook, Hill, Olthoff, and Mitchell, 1989b; Canning, Hill, and Olthoff, 1988; Cook, Hill, and Canning, 1990), and in more recent designs such as GJ (Bracha, Odersky, Stoutamire, and Wadler, 1998), Pict (Pierce and Turner, 2000), and Funnel (Odersky, 2000).][有界量化在 Cardelli 的程序设计语言 Quest（1991；Cardelli 与 Longo，1991）中、在惠普实验室开发的 Abel 语言中（Canning、Cook、Hill 与 Olthoff，1989a；Canning、Cook、Hill、Olthoff 与 Mitchell，1989b；Canning、Hill 与 Olthoff，1988；Cook、Hill 与 Canning，1990），以及在 GJ（Bracha、Odersky、Stoutamire 与 Wadler，1998）、Pict（Pierce 与 Turner，2000）与 Funnel（Odersky，2000）等较新设计中，也起着关键作用。]

#bi[The effect of bounded quantification on Church encodings of algebraic datatypes (§26.3) was considered by Ghelli (1990) and by Cardelli, Martini, Mitchell, and Scedrov (1994).][有界量化对代数数据类型的 Church 编码（§26.3）的影响，由 Ghelli（1990）以及 Cardelli、Martini、Mitchell 与 Scedrov（1994）考虑过。]

#bi[An extension of $F_(<:)$ with intersection types (§15.7) was studied by Pierce (1991b, 1997b).][Pierce（1991b，1997b）研究了带交类型（§15.7）的 $F_(<:)$ 扩展。]

#bi[A variant of the system with higher kinds was applied to the modeling of object-oriented languages with multiple inheritance by Compagnoni and Pierce (1996); its metatheoretic properties were analyzed by Compagnoni (1994).][Compagnoni 与 Pierce（1996）把该系统的一个带高阶种类的变体应用于多继承面向对象语言的建模；其元理论性质由 Compagnoni（1994）分析。]

// 恢复全局默认，避免影响后续章节。
#set block(breakable: true)
