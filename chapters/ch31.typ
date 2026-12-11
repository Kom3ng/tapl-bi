#import "../template.typ": *

#chapter("31", [Higher-Order Subtyping], [高阶子类型化])

#bi[The last system we will consider, called $F_(omega <:)$ (“F-omega-sub”), is again a combination of features we have previously studied in isolation—this time, of type operators and subtyping.][我们最后要考察的系统称为 $F_(omega <:)$（「F-omega-sub」），它同样是此前分别研究过的若干特性的组合——这一次是类型算子与子类型化的组合。]

#bi[It can be viewed as the extension of System $F_(<:)$, the second-order polymorphic lambda-calculus with bounded quantification, with type operators.][它可以看作系统 $F_(<:)$——带上有界量化的二阶多态 lambda 演算——在类型算子方向上的扩展。]

#bi[The most interesting new feature is the extension of the subtyping relation from kind $*$ to types of higher kinds.][其中最有意思的新特性，是把子类型关系从种类 $*$ 扩展到种类更高的类型。]

#bi[Several different versions of $F_(omega <:)$ have been proposed, varying in expressiveness and metatheoretic complexity.][人们已经提出了若干种不同的 $F_(omega <:)$ 版本，它们在表达力与元理论复杂度上各不相同。]

#bi[The one used here is very close to that of Pierce and Steffen (1994), one of the simplest.][这里采用的版本与 Pierce 和 Steffen（1994）的版本非常接近，属于最简单的版本之一。]

#bi[We will not prove any properties of the system; interested readers are referred to Pierce and Steffen (1994), or to Compagnoni (1994) or Abadi and Cardelli (1996), which treat similar systems.][我们不会证明该系统的任何性质；感兴趣的读者可参阅 Pierce 和 Steffen（1994），或 Compagnoni（1994）、Abadi 和 Cardelli（1996），它们讨论的是类似的系统。]

#bi[(Multiplying the complexity of Chapter 28 by that of §30.3 gives an indication of how much space these proofs consume.)][（把第 28 章的复杂度乘以 §30.3 的复杂度，就能大致看出这些证明要占多少篇幅。）]

#bi[The main reason for discussing $F_(omega <:)$ is that it forms the setting for the last case study in object-oriented programming (Chapter 32).][讨论 $F_(omega <:)$ 的主要理由在于：它为面向对象程序设计的最后一个案例研究（第 32 章）提供了框架。]

#bi[The examples do not exercise any esoteric aspects of $F_(omega <:)$’s definition—all that is needed is the ability to write a bounded quantifier ranging over the subtypes of a given type operator.][这些例子并不会用到 $F_(omega <:)$ 定义中任何深奥的方面——所需要的只是能够写出一个在给定类型算子的子类型上取值的界定量词。]

#bi[Readers may therefore wish to skim this chapter on a first reading and come back to it later if questions arise.][因此，读者初读时不妨略读本章，遇到问题再回头细看。]

#sec("31.1", [Intuitions], [直观])

#bi[The interaction of subtyping and bounded quantification with type operators raises several design issues in the formulation of the combined system.][子类型化与有界量化同类型算子的交互，在构造这一组合系统时引出了若干设计问题。]

#bi[We discuss these briefly before proceeding to the definition of the system.][我们先简要讨论这些问题，然后再给出系统的定义。]

#bi[The first question is whether, in the presence of subtyping, type operators like $lambda X "::" K_1 . T_2$ should be generalized to bounded type operators of the form $lambda X <: T_1 . T_2$.][第一个问题是：在存在子类型化的情况下，像 $lambda X "::" K_1 . T_2$ 这样的类型算子是否应当推广为形如 $lambda X <: T_1 . T_2$ 的有界类型算子。]

#bi[We choose simplicity over regularity in this chapter, defining a system with bounded quantification and unbounded type operators.][本章我们宁可取简单而不取规整，定义一个带上有界量化与无界类型算子的系统。]

#bi[The next issue is how to extend the subtype relation to include type operators.][下一个问题是如何把子类型关系扩展到类型算子。]

#bi[There are several alternatives.][这有若干种可选方案。]

#bi[The simplest one, which we choose here, is to lift the subtype relation on proper types pointwise to type operators.][其中最简单的一种（也是我们这里选择的）是把真类型上的子类型关系逐点提升到类型算子。]

#bi[For abstractions, we say that $lambda X . S$ is a subtype of $lambda X . T$ whenever applying both to any argument $U$ yields types that are in the subtype relation.][对于抽象，我们说 $lambda X . S$ 是 $lambda X . T$ 的子类型，只要把它们应用于任意参数 $U$ 所得到的类型都处于子类型关系中。]

#bi[For example, $lambda X . "Top" -> X$ is a subtype of $lambda X . X -> "Top"$ because $"Top" -> U$ is a subtype of $U -> "Top"$ for every $U$.][例如，$lambda X . "Top" -> X$ 是 $lambda X . X -> "Top"$ 的子类型，因为对每个 $U$，$"Top" -> U$ 都是 $U -> "Top"$ 的子类型。]

#bi[Equivalently, we can say that $lambda X . S$ is a subtype of $lambda X . T$ if $S$ is a subtype of $T$ when we hold $X$ abstract, making no assumptions about its subtypes and supertypes.][等价地说，若在把 $X$ 视为抽象、对其子类型与超类型不作任何假设时 $S$ 是 $T$ 的子类型，则 $lambda X . S$ 是 $lambda X . T$ 的子类型。]

#bi[The latter view leads directly to the following rule:][后一种看法直接导出下面这条规则：]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-Abs",
  premises: (([$Gamma, X <: "Top"[K_1] tack S_2 <: T_2$],),),
  conclusion: (([$Gamma tack lambda X "::" K_1 . S_2 <: lambda X "::" K_1 . T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#bi[Conversely, if $F$ and $G$ are type operators with $F <: G$, then $F U <: G U$.][反过来，若 $F$ 与 $G$ 是满足 $F <: G$ 的类型算子，则 $F U <: G U$。]

#rule-box(
  label: "S-App",
  premises: (([$Gamma tack F <: G$], [$Gamma tack U "::" K_1$]),),
  conclusion: (([$Gamma tack F U <: G U$],),),
)
]

#bi[Note that this rule applies only when $F$ and $G$ are applied to the same argument $U$—knowing that $F$ is pointwise a subtype of $G$ tells us nothing about their behavior when applied to different arguments.][注意，这条规则只在 $F$ 与 $G$ 应用于同一个参数 $U$ 时才适用——知道 $F$ 逐点是 $G$ 的子类型，并不能告诉我们它们应用于不同参数时的行为。]

#bi[(Some more complex variants of $F_(omega <:)$ that do consider this case are mentioned in §31.4.)][（§31.4 提到了一些确实考虑这种情形的更复杂的 $F_(omega <:)$ 变体。）]

#bi[One additional rule arises from the intended meaning of the type equivalence relation.][还有一条规则源自类型等价关系的预期含义。]

#bi[If $S equiv T$, then $S$ and $T$ have the same members.][若 $S equiv T$，则 $S$ 与 $T$ 具有相同的成员。]

#bi[But types that have the same members are surely subtypes of one another.][但具有相同成员的类型无疑互为子类型。]

#bi[This leads to another subtyping rule, which includes definitional equivalence as a base case.][这导出另一条子类型化规则，它把定义等价作为一种基本情形纳入其中。]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-Eq",
  premises: (([$Gamma tack S "::" K$], [$Gamma tack T "::" K$], [$S equiv T$]),),
  conclusion: (([$Gamma tack S <: T$],),),
)
]

#bi[Having lifted subtyping from kind $*$ to kind $* => *$, we can repeat the process for more complex kinds.][把子类型化从种类 $*$ 提升到种类 $* => *$ 之后，我们可以对更复杂的种类重复这一过程。]

#bi[For example, if $P$ and $Q$ are type operators of kind $* => * => *$, then we say $P <: Q$ if, for each $U$, the application $P U$ is a subtype of $Q U$ in kind $* => *$.][例如，若 $P$ 与 $Q$ 是种类 $* => * => *$ 的类型算子，则我们说 $P <: Q$，当且仅当对每个 $U$，应用 $P U$ 都是 $Q U$ 在种类 $* => *$ 中的子类型。]

#bi[A useful side effect of this definition is that the subtype relations for higher kinds all have maximal elements.][这个定义的一个有用副产品是：所有更高种类的子类型关系都具有最大元。]

#bi[If we let $"Top"[*] = "Top"$ and define][若令 $"Top"[*] = "Top"$，并定义]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (([$"Top"[K_1 => K_2] = lambda X "::" K_1 . "Top"[K_2]$],),),
)
]

#bi[then a simple induction shows that $Gamma tack S <: "Top"[K]$ (whenever $S$ has kind $K$).][那么一个简单的归纳就能说明 $Gamma tack S <: "Top"[K]$（只要 $S$ 具有种类 $K$）。]

#bi[We exploit this effect in the rules in the following section.][我们在下一节的规则中利用了这一点。]

#bi[The step from ordinary bounded quantifiers to higher-order bounded quantifiers is a straightforward one.][从普通界定量词迈向高阶界定量词，是直接的一步。]

#bi[$F_(omega <:)$ inherits from $F_(<:)$ bounded quantifiers of the form $forall X <: T_1 . T_2$.][$F_(omega <:)$ 从 $F_(<:)$ 继承了形如 $forall X <: T_1 . T_2$ 的界定量词。]

#bi[Generalizing to higher-order (i.e., to quantification over type operators) requires no change to this syntax: we just observe that $T_1$ here may be any type expression, including a type operator.][推广到高阶（即对类型算子作量化）不需要改动这一语法：我们只需注意到，这里的 $T_1$ 可以是任何类型表达式，包括类型算子。]

#bi[The unbounded higher-order quantifiers that we inherit from $F_omega$ can be treated as abbreviations for bounded quantifiers with maximal bounds—i.e., we regard $forall X "::" K_1 . T_2$ as an abbreviation for $forall X <: "Top"[K_1] . T_2$.][我们从 $F_omega$ 继承的无界高阶量词，可以看作具有最大界的界定量词的缩写——也就是说，我们把 $forall X "::" K_1 . T_2$ 视为 $forall X <: "Top"[K_1] . T_2$ 的缩写。]

#bi[Lastly, $F_(omega <:)$ inherits from $F_(<:)$ the issue of whether to use the more tractable kernel variant or the more powerful full variant of the rule S-All.][最后，$F_(omega <:)$ 从 $F_(<:)$ 继承了这样一个问题：规则 S-All 是采用较易处理的核心变体，还是采用更强的完整变体。]

#bi[We choose the kernel variant here; the full variant also makes semantic sense, but its metatheoretic properties (even those that one would expect should hold, by analogy with full $F_(<:)$) have not yet been established.][这里我们选择核心变体；完整变体在语义上也说得通，但它的元理论性质（甚至是那些按完整 $F_(<:)$ 作类比应当成立的性质）尚未得到确立。]

#sec("31.2", [Definitions], [定义])

#bi[The rules defining $F_(omega <:)$ are listed in Figure 31-1.][定义 $F_(omega <:)$ 的规则列于图 31-1。]

#bi[One technicality in the definition is that, although the system provides two different sorts of binding for type variables ($X "::" K$ in type operators and $X <: T$ in quantifiers), we allow only the latter form of binding in contexts.][定义中有一个技术细节：尽管系统为类型变量提供了两种不同的绑定（类型算子中的 $X "::" K$ 与量词中的 $X <: T$），但在类型上下文中我们只允许后一种形式。]

#bi[When we move an $X "::" K$ binder from the right-hand side of the turnstile to the left, in rules K-Abs and S-Abs, we change it to $X <: "Top"[K]$.][在规则 K-Abs 与 S-Abs 中，当我们把 $X "::" K$ 绑定器从 $tack$ 的右侧移到左侧时，会把它改为 $X <: "Top"[K]$。]

#bi[Another fine point is that the rules S-Refl from $F_(<:)$ and T-Eq from $F_omega$ are dropped in $F_(omega <:)$.][另一个细微之处是：在 $F_(omega <:)$ 中，$F_(<:)$ 的规则 S-Refl 与 $F_omega$ 的规则 T-Eq 都被删去了。]

#bi[Instances of the old S-Refl are immediate consequences of S-Eq and Q-Refl, while T-Eq is derivable from T-Sub and S-Eq.][旧的 S-Refl 的实例是 S-Eq 与 Q-Refl 的直接推论，而 T-Eq 可由 T-Sub 与 S-Eq 导出。]

#block(breakable: false, width: 100%)[
#fig("assets/fig/fig_p492_0.png", [Figure 31-1: Higher-order bounded quantification ($F_(omega <:)$), based on $F_omega$ (30-1) and kernel $F_(<:)$ (26-1)], [图 31-1：高阶有界量化（$F_(omega <:)$），基于 $F_omega$（30-1）与核心 $F_(<:)$（26-1）], 90)
]

#bi[#text(weight: "bold")[Exercise 31.2.1 [«]]: If we define $"Id" = lambda X . X$ and $Gamma = B <: "Top", A <: B, F <: "Id"$ then which of the following subtype statements are derivable?][#text(weight: "bold")[练习 31.2.1 [«]]：若定义 $"Id" = lambda X . X$ 与 $Gamma = B <: "Top", A <: B, F <: "Id"$，那么下列子类型陈述中哪些是可导出的？]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (
    ([$Gamma tack A <: "Id" B$],),
    ([$Gamma tack "Id" A <: B$],),
    ([$Gamma tack lambda X . X <: lambda X . "Top"$],),
    ([$Gamma tack lambda X . forall Y <: X . Y <: lambda X . forall Y <: "Top" . Y$],),
    ([$Gamma tack lambda X . forall Y <: X . Y <: lambda X . forall Y <: X . X$],),
    ([$Gamma tack F B <: B$],),
    ([$Gamma tack B <: F B$],),
    ([$Gamma tack F B <: F B$],),
    ([$Gamma tack forall F <: (lambda Y . "Top" -> Y) . F A <: forall F <: (lambda Y . "Top" -> Y) . "Top" -> B$],),
    ([$Gamma tack forall F <: (lambda Y . "Top" -> Y) . F A <: forall F <: (lambda Y . "Top" -> Y) . F B$],),
    ([$Gamma tack "Top"[* => *] <: "Top"[* => * => *]$],),
  ),
)
#align(right)[□]
]

#block(breakable: false, width: 100%)[
#bi[#text(weight: "bold")[Subtyping] #h(1em) $Gamma tack S <: T$][#text(weight: "bold")[子类型化] #h(1em) $Gamma tack S <: T$]

#rule-box(
  label: "S-TVar",
  premises: (([$X <: T in Gamma$],),),
  conclusion: (([$Gamma tack X <: T$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-Trans",
  premises: (([$Gamma tack S <: T$], [$Gamma tack T <: U$]),),
  conclusion: (([$Gamma tack S <: U$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-Top",
  premises: (([$Gamma tack S "::" K$],),),
  conclusion: (([$Gamma tack S <: "Top"[K]$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-Arrow",
  premises: (([$Gamma tack T_1 <: S_1$], [$Gamma tack S_2 <: T_2$]),),
  conclusion: (([$Gamma tack S_1 -> S_2 <: T_1 -> T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-All",
  premises: (([$Gamma tack T_1 <: S_1$], [$Gamma, X <: T_1 tack S_2 <: T_2$]),),
  conclusion: (([$Gamma tack forall X <: S_1 . S_2 <: forall X <: T_1 . T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-Abs",
  premises: (([$Gamma, X <: "Top"[K_1] tack S_2 <: T_2$],),),
  conclusion: (([$Gamma tack lambda X "::" K_1 . S_2 <: lambda X "::" K_1 . T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-App",
  premises: (([$Gamma tack S <: T$], [$Gamma tack U "::" K_1$]),),
  conclusion: (([$Gamma tack S U <: T U$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "S-Eq",
  premises: (([$Gamma tack S "::" K$], [$Gamma tack T "::" K$], [$S equiv T$]),),
  conclusion: (([$Gamma tack S <: T$],),),
)
]

#block(breakable: false, width: 100%)[
#bi[#text(weight: "bold")[Typing] #h(1em) $Gamma tack t : T$][#text(weight: "bold")[定型] #h(1em) $Gamma tack t : T$]

#rule-box(
  label: "T-Var",
  premises: (([$x : T in Gamma$],),),
  conclusion: (([$Gamma tack x : T$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "T-Abs",
  premises: (([$Gamma tack T_1 "::" *$], [$Gamma, x : T_1 tack t_2 : T_2$]),),
  conclusion: (([$Gamma tack lambda x : T_1 . t_2 : T_1 -> T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "T-App",
  premises: (([$Gamma tack t_1 : T_(11) -> T_(12)$], [$Gamma tack t_2 : T_(11)$]),),
  conclusion: (([$Gamma tack t_1 t_2 : T_(12)$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "T-TAbs",
  premises: (([$Gamma tack T_1 "::" *$], [$Gamma, X <: T_1 tack t_2 : T_2$]),),
  conclusion: (([$Gamma tack lambda X <: T_1 . t_2 : forall X <: T_1 . T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "T-TApp",
  premises: (([$Gamma tack t_1 : forall X <: T_(11) . T_(12)$], [$Gamma tack T_2 <: T_(11)$]),),
  conclusion: (([$Gamma tack t_1 [T_2] : [X |-> T_2] T_(12)$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "T-Sub",
  premises: (([$Gamma tack t : S$], [$Gamma tack S <: T$], [$Gamma tack T "::" *$]),),
  conclusion: (([$Gamma tack t : T$],),),
)
]

#block(breakable: false, width: 100%)[
#bi[#text(weight: "bold")[Type equivalence] #h(1em) $S equiv T$][#text(weight: "bold")[类型等价] #h(1em) $S equiv T$]

#rule-box(
  label: "Q-Refl",
  premises: (),
  conclusion: (([$S equiv S$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "Q-Symm",
  premises: (([$S equiv T$],),),
  conclusion: (([$T equiv S$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "Q-Trans",
  premises: (([$S equiv U$], [$U equiv T$]),),
  conclusion: (([$S equiv T$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "Q-Arrow",
  premises: (([$S_1 equiv T_1$], [$S_2 equiv T_2$]),),
  conclusion: (([$S_1 -> S_2 equiv T_1 -> T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "Q-All",
  premises: (([$S_1 equiv T_1$], [$S_2 equiv T_2$]),),
  conclusion: (([$forall X <: S_1 . S_2 equiv forall X <: T_1 . T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "Q-Abs",
  premises: (([$S_2 equiv T_2$],),),
  conclusion: (([$lambda X "::" K_1 . S_2 equiv lambda X "::" K_1 . T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "Q-App",
  premises: (([$S_1 equiv T_1$], [$S_2 equiv T_2$]),),
  conclusion: (([$S_1 S_2 equiv T_1 T_2$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  label: "Q-AppAbs",
  premises: (),
  conclusion: (([$(lambda X "::" K_1 . T_(12)) T_2 equiv [X |-> T_2] T_(12)$],),),
)
]

#v(0.2em)
#grid(columns: (1fr, 1fr), column-gutter: 20pt,
  text(size: 8pt)[Figure 31-1: Higher-order bounded quantification (continued)],
  text(font: cjk-font, size: 8.4pt)[图 31-1：高阶有界量化（续）],
)

#sec("31.3", [Properties], [性质])

#bi[Proofs of fundamental properties of $F_(omega <:)$, including preservation of types during reduction, progress, and minimal typing, for (a near relative of) this system can be found in the papers cited at the beginning of the chapter.][关于 $F_(omega <:)$（的一个近亲）的基本性质的证明，包括类型在归约过程中的保持（维型性）、可进性以及最小定型，可在本章开头引用的论文中找到。]

#bi[These proofs must, of course, address all the issues raised by subtyping, bounded quantification, and type operators in isolation.][当然，这些证明必须处理子类型化、有界量化与类型算子各自单独提出的全部问题。]

#bi[In addition, one significant new complication arises when we try to define an alternative, syntax-directed presentation of the subtyping rules: not only can the type variable rule be used in combination with transitivity in an essential way in subtyping derivations (as we saw in §28.3), but so can type equivalence (rule S-Eq) together with transitivity.][此外，当我们试图为子类型规则给出另一种语法导向的表述时，还会出现一个重要的新麻烦：在子类型推导中，不仅类型变量规则可以本质性地与传递性结合使用（正如我们在 §28.3 所见），类型等价（规则 S-Eq）也可以与传递性结合使用。]

#bi[For example, in the context $Gamma = X <: "Top", F <: lambda Y . Y$, the statement $Gamma tack F X <: X$ is provable as follows (ignoring kinding):][例如，在类型上下文 $Gamma = X <: "Top", F <: lambda Y . Y$ 中，陈述 $Gamma tack F X <: X$ 可如下证明（忽略定类）：]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (
    ([$Gamma tack F <: lambda Y . Y$ #h(6pt) #text(size: 8pt, font: sans-font)[S-TVar]], [$Gamma tack (lambda Y . Y) X <: X$ #h(6pt) #text(size: 8pt, font: sans-font)[S-Eq]]),
    ([$Gamma tack F X <: (lambda Y . Y) X$ #h(6pt) #text(size: 8pt, font: sans-font)[S-App]],),
  ),
  conclusion: ([$Gamma tack F X <: X$ #h(6pt) #text(size: 8pt, font: sans-font)[S-Trans]],),
)
]

#bi[Moreover, note that we cannot get around this interaction simply by reducing all type expressions to their normal forms, since the expression $F A$ is not a redex—it only becomes one when, during subtype checking, the variable $F$ is promoted to its upper bound $lambda Y . Y$.][此外，请注意，我们不能仅靠把所有类型表达式归约到范式来绕开这种交互，因为表达式 $F A$ 并不是一个可归约表达式——只有在子类型检查过程中变量 $F$ 被提升到其上界 $lambda Y . Y$ 时，它才成为可归约表达式。]

#bi[The solution is to normalize type expressions once at the beginning of the subtype check and then re-normalize as necessary during the promotion operation.][解决办法是：在子类型检查开始时把类型表达式规范化一次，然后在提升操作中按需重新规范化。]

#sec("31.4", [Notes], [注记])

#bi[Many of the ideas behind $F_(omega <:)$ are due to Cardelli, particularly to his paper, “Structural Subtyping and the Notion of Power Type” (1988a); the extension of the subtype relation to type operators was developed by Cardelli (1990) and Mitchell (1990a).][$F_(omega <:)$ 背后的许多思想归功于 Cardelli，尤其是他的论文“Structural Subtyping and the Notion of Power Type”（1988a）；把子类型关系扩展到类型算子的工作由 Cardelli（1990）与 Mitchell（1990a）发展起来。]

#bi[An early semantic model was given by Cardelli and Longo (1991) using partial equivalence relations.][Cardelli 与 Longo（1991）利用部分等价关系给出了一个早期的语义模型。]

#bi[Compagnoni and Pierce (1996) gave a model for an extension of $F_(omega <:)$ with intersection types.][Compagnoni 与 Pierce（1996）给出了 $F_(omega <:)$ 带交类型扩展的一个模型。]

#bi[A more powerful model including recursive types was given by Bruce and Mitchell (1992); a related model can be found in Abadi and Cardelli (1996).][Bruce 与 Mitchell（1992）给出了一个包含递归类型的更强模型；相关的模型可见于 Abadi 与 Cardelli（1996）。]

#bi[Basic metatheoretic properties of the variant of $F_(omega <:)$ given here were proved by Pierce and Steffen (1994), and independently (using a cleverer proof technique that simplifies one of the main arguments) by Compagnoni (1994).][这里给出的 $F_(omega <:)$ 变体的基本元理论性质由 Pierce 与 Steffen（1994）证明，并由 Compagnoni（1994）独立证明（后者使用了一种更巧妙的证明技术，简化了其中一个主要论证）。]

#bi[Compagnoni’s technique was also used by Abadi and Cardelli (1996) for a variant of $F_(omega <:)$ with their object calculus, rather than the lambda-calculus, as its core term language.][Abadi 与 Cardelli（1996）也把 Compagnoni 的技术用于 $F_(omega <:)$ 的一个变体，该变体以其对象演算而不是 lambda 演算作为核心项语言。]

#bi[The pointwise definition of subtyping between type operators can be generalized to allow subtyping between applications of different type operators to different arguments ($F S <: G T$) if we refine the kind system so that it tracks the polarity of type operators.][类型算子之间子类型化的逐点定义可以推广，使不同算子应用于不同参数时也能比较子类型（$F S <: G T$），前提是我们细化种类系统，使其跟踪类型算子的极性。]

#bi[We say that an operator $F$ is covariant if $F S <: F T$ whenever $S <: T$ and contravariant if $F T <: F S$ whenever $S <: T$.][我们说算子 $F$ 是协变的，若只要 $S <: T$ 就有 $F S <: F T$；是逆变的，若只要 $S <: T$ 就有 $F T <: F S$。]

#bi[If we introduce two new subtyping rules reflecting these properties][如果我们引入两条反映这些性质的新子类型规则]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (([$Gamma tack S <: T$], [$F " is covariant"$]),),
  conclusion: (([$Gamma tack F S <: F T$],),),
)
]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (([$Gamma tack S <: T$], [$F " is contravariant"$]),),
  conclusion: (([$Gamma tack F T <: F S$],),),
)
]

#bi[then it follows (by transitivity) that $F S <: G T$ if $F <: G$, $S <: T$, and $G$ is covariant.][那么（由传递性）可得：若 $F <: G$、$S <: T$ 且 $G$ 是协变的，则 $F S <: G T$。]

#bi[To make all this work, we also need to mark type variables with their polarities, and to restrict higher-order quantifiers to range only over operators with certain polarities.][为使这一切成立，我们还需要用极性标记类型变量，并限制高阶量词只取值范围具有特定极性的算子。]

#bi[Versions of $F_(omega <:)$ with polarities have been considered by Cardelli (1990), Steffen (1998), and Duggan and Compagnoni (1999).][带极性的 $F_(omega <:)$ 版本已由 Cardelli（1990）、Steffen（1998）以及 Duggan 与 Compagnoni（1999）考察过。]

#bi[Another possible generalization of the presentation of $F_(omega <:)$ used here is generalizing unbounded type operators $lambda X "::" K_1 . T_2$ to bounded type operators $lambda X <: T_1 . T_2$.][对这里所用 $F_(omega <:)$ 表述的另一种可能推广，是把无界类型算子 $lambda X "::" K_1 . T_2$ 推广为有界类型算子 $lambda X <: T_1 . T_2$。]

#bi[This is an appealing step, because it matches the way we generalized quantifiers to bounded quantifiers when we formed $F_(<:)$ by adding subtyping to System F.][这一步很有吸引力，因为它与我们通过给 System F 添加子类型化而形成 $F_(<:)$ 时把量词推广为界定量词的方式相吻合。]

#bi[On the other hand, it substantially complicates the system, since we must also generalize the kind system to include kinds like $forall X <: T_1 . K_2$; this, in turn, introduces a mutual dependency between the kinding and subtyping rules that requires significant work to untangle.][另一方面，它会大大增加系统的复杂性，因为我们还必须推广种类系统，使其包含像 $forall X <: T_1 . K_2$ 这样的种类；这又引入定类规则与子类型规则之间的相互依赖，要理清它需要相当多的工作。]

#bi[See Compagnoni and Goguen (1997a; 1997b).][参见 Compagnoni 与 Goguen（1997a; 1997b）。]

#bi[Extensions of $F_(omega <:)$ with dependent types have been studied by Chen and Longo (1996) and Zwanenburg (1999).][$F_(omega <:)$ 带依赖类型的扩展已由 Chen 与 Longo（1996）以及 Zwanenburg（1999）研究过。]
