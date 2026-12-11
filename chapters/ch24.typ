#import "../template.typ": *

#chapter("24", [Existential Types], [存在类型])

// 保持每对中英文同页，避免 grid 单元被分页拆开
#let bi0 = bi
#let p20 = p2
#let bi24(en, zh) = block(breakable: false, above: 0pt, below: 0pt)[#bi0(en, zh)]
#let p224(en, zh) = block(breakable: false, above: 0pt, below: 0pt)[#p20(en, zh)]

#bi24[Having examined the role of universal quantifiers in type systems (Chapter 23), it is natural to wonder whether existential quantifiers might also be useful in programming.][在考察了全称量词在类型系统中的作用之后（第 23 章），自然会问：存在量词在程序设计中是否也同样有用。]

#bi24[Indeed they are, offering an elegant foundation for data abstraction and information hiding.][它们确实有用，为数据抽象与信息隐藏提供了优雅的基础。]

#sec("24.1", [Motivation], [动机])

#bi24[Existential types are fundamentally no more complicated than universal types (in fact, we will see in §24.3 that existentials can straightforwardly be encoded in terms of universals).][存在类型从根本上并不比全称类型更复杂（事实上，我们将在 §24.3 看到，存在类型可以直接用全称类型编码）。]

#bi24[However, the introduction and elimination forms for existential types are syntactically a bit heavier than the simple type abstraction and application associated with universals, and some people find them slightly puzzling initially.][然而，存在类型的引入形式与消去形式在语法上比全称类型对应的简单类型抽象与应用略为笨重，有些人起初会觉得它们有点费解。]

#bi24[The following intuitions may be helpful in getting through this phase.][下面的直观解释或许有助于度过这个阶段。]

#p224[The universal types in Chapter 23 can be viewed in two different ways.][第 23 章的全称类型可以从两种不同角度来看。]

#bi24[A logical intuition is that an element of the type $forall X . T$ is a value that has type $[X |-> S] T$ for all choices of $S$.][逻辑的直观是：类型 $forall X . T$ 的元素是一个值，它对所有选取的 $S$ 都具有类型 $[X |-> S] T$。]

#bi24[This intuition corresponds to a type-erasure view of behavior: for example, the polymorphic identity function $lambda X . lambda x : X . x$ erases to the untyped identity function $lambda x . x$, which maps an argument from any type $S$ to a result of the same type.][这种直观对应一种类型擦除的行为观：例如，多态恒等函数 $lambda X . lambda x : X . x$ 擦除后就是无类型恒等函数 $lambda x . x$，它把来自任意类型 $S$ 的参数映射为同类型的结果。]

#bi24[By contrast, a more operational intuition is that an element of $forall X . T$ is a function mapping a type $S$ to a specialized term with type $[X |-> S] T$.][相比之下，更具操作性的直观是：$forall X . T$ 的元素是一个函数，它把类型 $S$ 映射为具有类型 $[X |-> S] T$ 的特化项。]

#bi24[This intuition corresponds to our definition of System F in Chapter 23, where the reduction of a type application is considered an actual step of computation.][这种直观对应第 23 章对系统 F 的定义，其中类型应用的归约被视为实际的计算步骤。]

#p224[Similarly, there are two different ways of looking at an existential type, written ${exists X, T}$.][类似地，存在类型（写作 ${exists X, T}$）也有两种不同的看法。]

#bi24[The logical intuition is that an element of ${exists X, T}$ is a value of type $[X |-> S] T$, for some type $S$.][逻辑的直观是：${exists X, T}$ 的元素是某个类型 $S$ 下具有类型 $[X |-> S] T$ 的值。]

#bi24[The operational intuition, on the other hand, is that an element of ${exists X, T}$ is a pair, written ${*S, t}$, of a type $S$ and a term $t$ of type $[X |-> S] T$.][另一方面，操作性的直观是：${exists X, T}$ 的元素是一个对，写作 ${*S, t}$，由一个类型 $S$ 与一个具有类型 $[X |-> S] T$ 的项 $t$ 组成。]

#p224[We will emphasize the operational view of existential types in this chapter, because it provides a closer analogy between existentials and the modules and abstract data types found in programming languages.][本章将强调存在类型的操作性观点，因为它使存在类型与程序设计语言中的模块和抽象数据类型之间的类比更为贴切。]

#bi24[Our concrete syntax for existential types reflects this analogy: we write ${exists X, T}$—the curly braces emphasizing that an existential value is a form of tuple—instead of the more standard notation $exists X . T$.][我们对存在类型的具体语法反映了这一类比：我们写作 ${exists X, T}$——花括号强调存在类型的值是一种元组——而不是更标准的记法 $exists X . T$。]

#bi24[To understand existential types, we need to know two things: how to build (or introduce, in the jargon of §9.4) elements that inhabit them, and how to use (or eliminate) these values in computations.][要理解存在类型，我们需要知道两件事：如何构造（用 §9.4 的术语说，引入）居留于其中的元素，以及如何在计算中使用（或消去）这些值。]

#p224[An existentially typed value is introduced by pairing a type with a term, written ${*S, t}$.#footnote[We mark the type component of the pair with a #raw("*") to avoid confusion with ordinary term-tuples (§11.7). Another common notation for existential introduction is $"pack" X = S "with" t$. #text(font: cjk-font)[我们用 #raw("*") 标记对中的类型成分，以免与普通的项元组（§11.7）混淆。存在类型引入的另一种常见记法是 $"pack" X = S "with" t$。]]][存在类型的值通过把一个类型与一个项配对来引入，写作 ${*S, t}$。]

#bi24[A useful concrete intuition is to think of a value ${*S, t}$ of type ${exists X, T}$ as a simple form of package or module with one (hidden) type component and one term component.#footnote[Obviously, one could imagine generalizing these modules to many type and/or term components, but let's stick with just one of each to keep the notation tractable. The effect of multiple type components can be achieved by nesting single-type existentials, while the effect of multiple term components can be achieved by using a tuple or record as the right-hand component: ${*S_1, *S_2, t_1, t_2} = {*S_1, {*S_2, {t_1, t_2}}}$. #text(font: cjk-font)[显然，可以设想把这些模块推广到多个类型成分和/或项成分，但我们只保留每种一个，以使记号易于处理。多个类型成分的效果可以通过嵌套单类型存在类型来达到，而多个项成分的效果可以通过把元组或记录用作右部成分来达到：${*S_1, *S_2, t_1, t_2} = {*S_1, {*S_2, {t_1, t_2}}}$。]]][一个有用的具体直观是：把类型为 ${exists X, T}$ 的值 ${*S, t}$ 看作一种简单的包（package）或模块，它带有一个（隐藏的）类型成分和一个项成分。]

#bi24[The type $S$ is often called the hidden representation type, or sometimes (to emphasize a connection with logic, cf. §9.4) the witness type of the package.][类型 $S$ 常被称为隐藏的表示类型，有时（为强调与逻辑的联系，参见 §9.4）也被称为该包的见证类型。]

#bi24[For example, the package $p$][例如，包 $p$]

#block(breakable: false, above: 0pt, below: 0pt)[#code("p = {*Nat, {a=5, f=λx:Nat. succ(x)}} as {∃X, {a:X, f:X→X}};")]

#bi24[has the existential type ${exists X, {a:X, f:X -> X}}$.][具有存在类型 ${exists X, {a:X, f:X -> X}}$。]

#bi24[The type component of $p$ is $"Nat"$, and the value component is a record containing a field $a$ of type $X$ and a field $f$ of type $X -> X$, for some $X$ (namely $"Nat"$).][$p$ 的类型成分是 $"Nat"$，值成分是一个记录，包含一个类型为 $X$ 的字段 $a$ 和一个类型为 $X -> X$ 的字段 $f$，其中 $X$ 是某个类型（即 $"Nat"$）。]

#p224[The same package $p$ also has the type ${exists X, {a:X, f:X -> "Nat"}}$, since its right-hand component is a record with fields $a$ and $f$ of type $X$ and $X -> "Nat"$, for some $X$ (namely $"Nat"$).][同一个包 $p$ 也具有类型 ${exists X, {a:X, f:X -> "Nat"}}$，因为它的右部成分是一个记录，其字段 $a$ 与 $f$ 分别具有类型 $X$ 与 $X -> "Nat"$，其中 $X$ 是某个类型（即 $"Nat"$）。]

#bi24[This example shows that, in general, the typechecker cannot make an automatic decision about which existential type a given package belongs to: the programmer must specify which one is intended.][这个例子表明，一般而言，类型检查器无法自动判定一个给定包属于哪个存在类型：程序员必须指明想要的是哪一个。]

#bi24[The simplest way to do this is just to add an annotation to every package that explicitly gives its intended type.][最简单的做法就是给每个包加上标注，明确给出其预期的类型。]

#bi24[So the full introduction form for existentials will look like this,][于是存在类型的完整引入形式如下：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("p = {*Nat, {a=5, f=λx:Nat. succ(x)}} as {∃X, {a:X, f:X→X}};\n▶ p : {∃X, {a:X,f:X→X}}")]

#bi24[or (the same package with a different type):][或者（同一个包，但具有不同的类型）：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("p1 = {*Nat, {a=5, f=λx:Nat. succ(x)}} as {∃X, {a:X, f:X→Nat}};\n▶ p1 : {∃X, {a:X,f:X→Nat}}")]

#p224[The type annotation introduced by $"as"$ is similar to the ascription construct introduced in §11.4, which allows any term to be annotated with its intended type.][由 $"as"$ 引入的类型标注类似于 §11.4 引入的归赋（ascription）构造，它允许用预期类型标注任意项。]

#bi24[We are essentially incorporating a single ascription as part of the concrete syntax of the package construct.][我们实质上把一次单独的归赋并入了包构造的具体语法之中。]

#bi24[The typing rule for existential introduction is as follows:][存在类型引入的定型规则如下：]

#rule-box(
  label: "T-Pack",
  premises: (([$Gamma tack t_2 : [X |-> U] T_2$],),),
  conclusion: ([$Gamma tack {*U, t_2} "as" {exists X, T_2} : {exists X, T_2}$],),
)

#p224[One thing to notice about this rule is that packages with different hidden representation types can inhabit the same existential type.][关于这条规则要注意的一点是：具有不同隐藏表示类型的包可以居留于同一个存在类型。]

#bi24[For example:][例如：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("p2 = {*Nat, 0} as {∃X,X};\n▶ p2 : {∃X, X}\n\np3 = {*Bool, true} as {∃X,X};\n▶ p3 : {∃X, X}")]

#bi24[Or, more usefully:][或者，更有用地：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("p4 = {*Nat, {a=0, f=λx:Nat. succ(x)}} as {∃X, {a:X, f:X→Nat}};\n▶ p4 : {∃X, {a:X,f:X→Nat}}\n\np5 = {*Bool, {a=true, f=λx:Bool. 0}} as {∃X, {a:X, f:X→Nat}};\n▶ p5 : {∃X, {a:X,f:X→Nat}}")]

#thm("Exercise", "练习", "24.1.1", [«], [«])

#bi24[Here are three more variations on the same theme:][下面是同一主题的另外三个变体：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("p6 = {*Nat, {a=0, f=λx:Nat. succ(x)}} as {∃X, {a:X, f:X→X}};\n▶ p6 : {∃X, {a:X,f:X→X}}\n\np7 = {*Nat, {a=0, f=λx:Nat. succ(x)}} as {∃X, {a:X, f:Nat→X}};\n▶ p7 : {∃X, {a:X,f:Nat→X}}\n\np8 = {*Nat, {a=0, f=λx:Nat. succ(x)}} as {∃X, {a:Nat, f:Nat→Nat}};\n▶ p8 : {∃X, {a:Nat,f:Nat→Nat}}")]

#bi24[In what ways are these less useful than $p_4$ and $p_5$? #h(1fr) □][这些包在哪些方面不如 $p_4$ 与 $p_5$ 有用？#h(1fr) □]

#fig("assets/fig/fig_p388_0.png", [Figure 24-1: Existential types], [图 24-1：存在类型], 100)

#p224[The analogy with modules also offers a helpful intuition for the existential elimination construct.][与模块的类比也为存在类型的消去构造提供了有用的直观。]

#bi24[If an existential package corresponds to a module, then package elimination is like an $"open"$ or $"import"$ directive: it allows the components of the module to be used in some other part of the program, but holds abstract the identity of the module's type component.][如果把存在类型的包看作一个模块，那么包的消去就像 $"open"$ 或 $"import"$ 指令：它允许模块的各成分在程序的另一部分中使用，但对模块类型成分的身份保持抽象。]

#bi24[This can be achieved with a kind of pattern-matching binding:][这可以通过一种模式匹配式的绑定来实现：]

#rule-box(
  label: "T-Unpack",
  premises: (([$Gamma tack t_1 : {exists X, T_(12)}$], [$Gamma, X, x : T_(12) tack t_2 : T_2$]),),
  conclusion: ([$Gamma tack "let" {X, x} = t_1 "in" t_2 : T_2$],),
)

#p224[That is, if $t_1$ is an expression that yields an existential package, then we can bind its type and term components to the pattern variables $X$ and $x$ and use them in computing $t_2$.][也就是说，如果 $t_1$ 是一个产生存在类型包的表达式，我们就可以把它的类型成分与项成分分别绑定到模式变量 $X$ 与 $x$，并在计算 $t_2$ 时使用它们。]

#bi24[(Another common concrete syntax for existential elimination is $"open" t_1 "as" {X, x} "in" t_2$.)][（存在类型消去另一种常见具体语法是 $"open" t_1 "as" {X, x} "in" t_2$。）]

#p224[For example, take the package $p_4$, of type ${exists X, {a:X, f:X -> "Nat"}}$, defined above.][例如，取上面定义的、类型为 ${exists X, {a:X, f:X -> "Nat"}}$ 的包 $p_4$。]

#bi24[The elimination expression][消去表达式]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {X,x}=p4 in (x.f x.a);\n▶ 1 : Nat")]

#bi24[opens $p_4$ and uses the fields of its body ($x.f$ and $x.a$) to compute a numeric result.][打开 $p_4$，并使用其主体中的字段（$x.f$ 与 $x.a$）计算出一个数值结果。]

#bi24[The body of the elimination form can also involve the type variable $X$:][消去形式的主体也可以涉及类型变量 $X$：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {X,x}=p4 in (λy:X. x.f y) x.a;\n▶ 1 : Nat")]

#p224[The fact that the package's representation type is held abstract during the typechecking of the body means that the only operations allowed on $x$ are those warranted by its “abstract type” ${a:X, f:X -> "Nat"}$.][包的表示类型在主体类型检查期间保持抽象，这一事实意味着：对 $x$ 允许的运算仅限于其「抽象类型」${a:X, f:X -> "Nat"}$ 所保证的那些。]

#bi24[In particular, we are not allowed to use $x.a$ concretely as a number:][特别地，我们不允许把 $x.a$ 具体地当作数值使用：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {X,x}=p4 in succ(x.a);\n▶ Error: argument of succ is not a number")]

#bi24[This restriction makes good sense, since we saw above that a package with the same existential type as $p_4$ might use either $"Nat"$ or $"Bool"$ (or anything else) as its representation type.][这一限制完全合理，因为上面已经看到：与 $p_4$ 具有相同存在类型的包，可能用 $"Nat"$ 或 $"Bool"$（或任何其他类型）作为其表示类型。]

#p224[There is another, more subtle, way in which typechecking of the existential elimination construct may fail.][存在类型消去构造的类型检查还可能以另一种更微妙的方式失败。]

#bi24[In the rule $"T-Unpack"$, the type variable $X$ appears in the context in which $t_2$'s type is calculated, but does not appear in the context of the rule's conclusion.][在规则 $"T-Unpack"$ 中，类型变量 $X$ 出现在计算 $t_2$ 类型的类型上下文中，却不出现在规则结论的类型上下文里。]

#bi24[This means that the result type $T_2$ cannot contain $X$ free, since any free occurrences of $X$ will be out of scope in the conclusion.][这意味着结果类型 $T_2$ 不能自由包含 $X$，因为 $X$ 的任何自由出现都会在结论中超出作用域。]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {X,x}=p in x.a;\n▶ Error: Scoping error!")]

#bi24[This point is discussed in more detail in §25.5.][这一点将在 §25.5 中更详细地讨论。]

#p224[The computation rule for existentials is straightforward:][存在类型的计算规则很直接：]

#rule-box(
  label: "E-UnpackPack",
  premises: (),
  conclusion: ([$"let" {X, x} = ({*T_(11), v_(12)} "as" T_1) "in" t_2 -> [X |-> T_(11)][x |-> v_(12)] t_2$],),
)

#bi24[If the first subexpression of the $"let"$ has already been reduced to a concrete package, then we may substitute the components of this package for the variables $X$ and $x$ in the body $t_2$.][如果 $"let"$ 的第一个子表达式已经归约到一个具体的包，我们就可以用这个包的成分替换主体 $t_2$ 中的变量 $X$ 与 $x$。]

#bi24[In terms of the analogy with modules, this rule can be viewed as a linking step, in which symbolic names ($X$ and $x$) referring to the components of a separately compiled module are replaced by the actual contents of the module.][用与模块的类比来说，这条规则可以看作一个链接步骤：指向单独编译的模块各成分的符号名（$X$ 与 $x$）被模块的实际内容所替换。]

#p224[Since the type variable $X$ is substituted away by this rule, the resulting program actually has concrete access to the package's internals.][由于类型变量 $X$ 被这条规则替换掉，所得程序实际上可以具体访问包的内部。]

#bi24[This is just another example of a phenomenon we have seen several times: expressions can become “more typed” as computation proceeds—in particular an ill-typed expression can reduce to a well-typed one.][这不过是我们已多次见到的一个现象的又一例：随着计算的进行，表达式可以变得「更加有类型」——特别地，一个非良类型的表达式可以归约为一个良类型的表达式。]

#p224[The rules defining the extension of System F with existential types are summarized in Figure 24-1.][用存在类型扩展系统 F 的规则汇总于图 24-1。]

#sec("24.2", [Data Abstraction with Existentials], [用存在类型进行数据抽象])

#bi24[The introductory chapter (§1.2) argued that the uses of type systems go far beyond their role in detecting small-scale programming errors like $2 + "true"$: they also offer crucial support for programming in the large.][导论章（§1.2）曾论证，类型系统的用途远不止检测 $2 + "true"$ 这类小规模的程序设计错误：它们还为大规模程序设计提供关键支持。]

#bi24[In particular, types can be used to enforce not only the abstractions built into the language, but also programmer-defined abstractions—i.e., not only protecting the machine from the program, but protecting parts of the program from each other.#footnote[For the sake of fairness, we should note that types are not the only way of protecting programmer-defined abstractions. In untyped languages, similar effects can be achieved using function closures, objects, or special-purpose constructs such as MzScheme's units (Flatt and Felleisen, 1998). #text(font: cjk-font)[为公平起见，应当指出，类型并不是保护程序员定义抽象的唯一方式。在无类型语言中，可以用函数闭包、对象或 MzScheme 的 units（Flatt 与 Felleisen，1998）这类专用构造达到类似效果。]]][特别地，类型不仅可以用来强制执行语言内置的抽象，还可以强制执行程序员定义的抽象——也就是说，不仅保护机器免受程序之害，还保护程序的各部分彼此不受侵害。]

#bi24[This section considers two different styles of abstraction—classical abstract data types, and objects—using existential types as a common framework for discussion.][本节考虑两种不同的抽象风格——经典的抽象数据类型与对象——并以存在类型作为讨论的共同框架。]

#p224[Unlike the object encodings that we have already encountered in Chapter 18, all the examples in this section are purely functional programs.][与第 18 章已经遇到的对象编码不同，本节的所有例子都是纯函数式程序。]

#bi24[This is purely an expository choice: mechanisms for modularity and abstraction are almost completely orthogonal to the statefulness or statelessness of the abstractions being defined.][这纯粹是讲授上的选择：模块化与抽象机制与被定义抽象的有状态或无状态几乎完全正交。]

#bi24[(Exercises 24.2.2 and 24.2.4 illustrate this point by developing stateful versions of some of the purely functional examples in the text.)][（练习 24.2.2 与 24.2.4 通过为正文中某些纯函数式例子开发有状态版本，说明了这一点。）]

#bi24[The reasons for preferring purely functional examples here are that (1) this choice implies that our examples live in a simpler and more economical formal framework, and (2) working with purely functional programs sometimes makes the typing problems more interesting (and their solutions correspondingly more revealing).][这里偏好纯函数式例子的原因是：（1）这一选择意味着我们的例子处于一个更简单、更经济的框架中；（2）处理纯函数式程序有时会使定型问题更有意思（其解答也相应地更有启发性）。]

#bi24[The reason for this is that, in imperative programming, mutable variables provide a “side-channel” allowing direct communication between distant parts of a program.][原因在于，在命令式程序设计中，可变变量提供了一条「旁路」，允许程序相距很远的部分之间直接通信。]

#bi24[In purely functional programs, all information that passes between different parts of the program must go via the arguments and results of functions, where it is “visible” to the type system.][在纯函数式程序中，程序不同部分之间传递的所有信息都必须经由函数的参数与结果，而在这里它对类型系统是「可见」的。]

#bi24[This is particularly true in the case of objects, and it will force us to postpone treatment of some important features (subtyping and inheritance) until Chapter 32, where we will have some more powerful type-theoretic machinery at our disposal.][在对象的情形尤其如此，这将迫使我们把一些重要特性（子类型化与继承）推迟到第 32 章，届时我们将有更强大的类型论机制可用。]

#subsec("", [Abstract Data Types], [抽象数据类型])

#p224[A conventional abstract data type (or ADT) consists of (1) a type name $A$, (2) a concrete representation type $T$, (3) implementations of some operations for creating, querying, and manipulating values of type $T$, and (4) an abstraction boundary enclosing the representation and operations.][传统的抽象数据类型（或 ADT）由以下部分组成：（1）一个类型名 $A$；（2）一个具体表示类型 $T$；（3）若干操作的实现，用于创建、查询与操作类型 $T$ 的值；（4）一条包围表示与操作的抽象边界。]

#bi24[Inside this boundary, elements of the type are viewed concretely (with type $T$).][在这条边界之内，该类型的元素被具体地看待（具有类型 $T$）。]

#bi24[Outside, they are viewed abstractly, with type $A$.][在边界之外，它们被抽象地看待，具有类型 $A$。]

#bi24[Values of type $A$ may be passed around, stored in data structures, etc., but not directly examined or changed—the only operations allowed on $A$ are those provided by the ADT.][类型 $A$ 的值可以传来传去、存入数据结构等，但不能被直接检查或修改——对 $A$ 允许的唯一操作就是 ADT 所提供的那些。]

#p224[For example, here is a declaration of an abstract data type of purely functional counters, in a pseudocode notation similar to Ada (U.S. Dept. of Defense, 1980) or Clu (Liskov et al., 1981).][例如，下面是一个纯函数式计数器的抽象数据类型的声明，采用类似 Ada（美国国防部，1980）或 Clu（Liskov 等，1981）的伪代码记法。]

#block(breakable: false, above: 0pt, below: 0pt)[#code("ADT counter =\n  type Counter\n  representation Nat\n  signature\n     new : Counter,\n     get : Counter→Nat,\n     inc : Counter→Counter;\n  operations\n     new = 1,\n     get = λi:Nat. i,\n     inc = λi:Nat. succ(i);\n\ncounter.get (counter.inc counter.new);")]

#p224[The abstract type name is $"Counter"$; its concrete representation is $"Nat"$.][抽象类型名是 $"Counter"$，其具体表示是 $"Nat"$。]

#bi24[The implementations of the operations deal with $"Counter"$ objects concretely, as $"Nat"$s: $"new"$ is just the constant $1$; the $"inc"$ operation is the successor function; $"get"$ is the identity.][各操作的实现把 $"Counter"$ 对象具体地当作 $"Nat"$ 处理：$"new"$ 就是常量 $1$；$"inc"$ 操作是后继函数；$"get"$ 是恒等函数。]

#bi24[The signature section specifies how these operations are to be used externally, replacing some instances of $"Nat"$ in their concrete types by $"Counter"$.][签名部分规定了这些操作在外部应如何使用，把其具体类型中的某些 $"Nat"$ 实例替换为 $"Counter"$。]

#bi24[The abstraction boundary extends from the $"ADT"$ keyword to the terminating semicolon; in the remainder of the program (i.e., the last line), the association between $"Counter"$ and $"Nat"$ is broken, so that the only thing that can be done with the constant $"counter.new"$ is to use it as an argument to $"counter.get"$ or $"counter.inc"$.][抽象边界从 $"ADT"$ 关键字一直延伸到结尾的分号；在程序的其余部分（即最后一行），$"Counter"$ 与 $"Nat"$ 之间的关联被切断，因此对于常量 $"counter.new"$，唯一能做的事就是把它用作 $"counter.get"$ 或 $"counter.inc"$ 的参数。]

#p224[We can translate this pseudocode almost symbol for symbol into our calculus with existentials.][我们几乎可以逐符号地把这段伪代码翻译成带存在类型的演算。]

#bi24[We first create an existential package containing the internals of the ADT:][首先创建一个包含该 ADT 内部实现的存在类型包：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("counterADT =\n   {*Nat,\n    {new = 1,\n     get = λi:Nat. i,\n     inc = λi:Nat. succ(i)}}\n as {∃Counter,\n     {new: Counter,\n      get: Counter→Nat,\n      inc: Counter→Counter}};\n▶ counterADT : {∃Counter,\n                   {new:Counter,get:Counter→Nat,inc:Counter→Counter}}")]

#p224[We then open the package, introducing the type variable $"Counter"$ as a placeholder for the hidden representation type of the package and a term variable $"counter"$ providing access to the operations:][然后打开这个包，引入类型变量 $"Counter"$ 作为该包隐藏表示类型的占位符，并引入项变量 $"counter"$ 以访问各操作：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {Counter,counter} = counterADT in\ncounter.get (counter.inc counter.new);\n▶ 2 : Nat")]

#bi24[The version using existential types is slightly harder on the eye, compared to the syntactically sugared pseudocode, but the two are identical in structure.][与语法糖化的伪代码相比，使用存在类型的版本看上去稍难读一些，但两者在结构上是完全相同的。]

#p224[In general, the body of the $"let"$ that opens the existential package contains the whole remainder of the program:][一般而言，打开存在类型包的 $"let"$ 的主体包含整个程序的剩余部分：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {Counter,counter} = <counter package> in\n<rest of program>")]

#bi24[In the remainder, the type name $"Counter"$ can be used just like the base types built into the language.][在剩余部分中，类型名 $"Counter"$ 可以像语言内置的基本类型一样使用。]

#bi24[We can define functions that operate on counters:][我们可以定义作用于计数器的函数：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {Counter,counter}=counterADT in\nlet add3 = λc:Counter. counter.inc (counter.inc (counter.inc c)) in\ncounter.get (add3 counter.new);\n▶ 4 : Nat")]

#p224[We can even define new abstract data types whose representation involves counters.][我们甚至可以定义表示涉及计数器的新抽象数据类型。]

#block(breakable: false, above: 0pt, below: 0pt)[
#bi24[For example, the following program defines an ADT of flip-flops, using a counter as its (not particularly efficient) representation type:][例如，下面的程序定义了一个触发器（flip-flop）的 ADT，用计数器作为其（效率不特别高的）表示类型：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {Counter,counter} = counterADT in\n\nlet {FlipFlop,flipflop} =\n     {*Counter,\n      {new    = counter.new,\n       read   = λc:Counter. iseven (counter.get c),\n       toggle = λc:Counter. counter.inc c,\n       reset  = λc:Counter. counter.new}}\n   as {∃FlipFlop,\n       {new:    FlipFlop, read: FlipFlop→Bool,\n        toggle: FlipFlop→FlipFlop, reset: FlipFlop→FlipFlop}} in\n\nflipflop.read (flipflop.toggle (flipflop.toggle flipflop.new));\n▶ false : Bool")]
]

#p224[In this way, a large program can be broken up into a long sequence of ADT declarations, each using the types and operations provided by its predecessors to implement its own, and packaging these up for its successors as a clean, well-defined abstraction.][这样一来，一个大程序可以分解为一长串 ADT 声明，每个声明都使用其前驱所提供的类型与操作来实现自己的类型与操作，并把这些打包成干净、定义良好的抽象供后继者使用。]

#p224[A key property of the kind of information hiding we are doing here is representation independence.][我们在此进行的信息隐藏，其关键性质是表示独立性。]

#bi24[We can substitute an alternative implementation of the $"Counter"$ ADT—for example, one where the internal representation is a record containing a $"Nat"$ rather than just a single $"Nat"$,][我们可以用 $"Counter"$ ADT 的另一种实现来替换它——例如，其内部表示是一个包含 $"Nat"$ 的记录，而不是单个 $"Nat"$，]

#block(breakable: false, above: 0pt, below: 0pt)[#code("counterADT =\n   {*{x:Nat},\n    {new = {x=1},\n     get = λi:{x:Nat}. i.x,\n     inc = λi:{x:Nat}. {x=succ(i.x)}}}\n as {∃Counter,\n     {new: Counter, get: Counter→Nat, inc: Counter→Counter}};\n▶ counterADT : {∃Counter,\n                   {new:Counter,get:Counter→Nat,inc:Counter→Counter}}")]

#bi24[in complete confidence that the whole program will remain typesafe, since we are guaranteed that the rest of the program cannot access instances of $"Counter"$ except using $"get"$ and $"inc"$.][并且完全可以相信整个程序仍将类型安全，因为我们保证程序其余部分除了通过 $"get"$ 与 $"inc"$ 之外，无法访问 $"Counter"$ 的实例。]

#p224[Experience has shown that a programming style based on abstract data types can yield huge improvements in robustness and maintainability of large systems.][经验表明，基于抽象数据类型的程序设计风格可以极大地提高大型系统的健壮性与可维护性。]

#bi24[There are several reasons for this.][这有几个原因。]

#bi24[First, this style limits the scope of changes to the program.][第一，这种风格限制了程序改动的范围。]

#bi24[As we saw just above, we can replace one implementation of an ADT by another, possibly changing both its concrete representation type and the implementations of its operations, without affecting the rest of the program, because the typing rules for existential packages ensure that the rest of the program cannot depend on the ADT's internal representation.][正如上面所见，我们可以用一种 ADT 实现替换另一种实现，甚至可以同时改变其具体表示类型与各操作的实现，而不影响程序的其余部分，因为存在类型包的定型规则保证程序其余部分不能依赖该 ADT 的内部表示。]

#bi24[Second, it encourages programmers to limit the dependencies between the parts of a program by making the signatures of ADTs as small as possible.][第二，它鼓励程序员通过使 ADT 的签名尽可能小，来限制程序各部分之间的依赖。]

#bi24[Finally, and perhaps most importantly, by making the signatures of the operations explicit, it forces programmers to think about designing abstractions.][最后，也许最重要的是，通过使各操作的签名显式化，它迫使程序员思考如何设计抽象。]

#thm("Exercise", "练习", "24.2.1", [Recommended, « « «], [推荐，« « «])

#bi24[Follow the model of the above example to define an abstract data type of stacks of numbers, with operations $"new"$, $"push"$, $"top"$ (returning the current top element), $"pop"$ (returning a new stack without the top element), and $"isempty"$.][仿照上面的例子，定义一个数值栈的抽象数据类型，包含操作 $"new"$、$"push"$、$"top"$（返回当前栈顶元素）、$"pop"$（返回去掉栈顶元素的新栈）与 $"isempty"$。]

#bi24[Use the $"List"$ type introduced in Exercise 23.4.3 as the underlying representation.][使用练习 23.4.3 引入的 $"List"$ 类型作为底层表示。]

#bi24[Write a simple main program that creates a stack, pushes a couple of numbers onto it, and gets its top element.][写一个简单的主程序：创建一个栈，向其中压入几个数，并取出其栈顶元素。]

#bi24[This exercise is best done on-line.][这道练习最好在线完成。]

#bi24[Use the fullomega checker and copy the contents of the file $"test.f"$ (which contains definitions of the $"List"$ constructor and associated operations) to the top of your own input file. #h(1fr) □][使用 fullomega 检查器，并把文件 $"test.f"$ 的内容（其中包含 $"List"$ 构造子及相关操作的定义）复制到你自己的输入文件开头。#h(1fr) □]

#thm("Exercise", "练习", "24.2.2", [Recommended, « «], [推荐，« «])

#bi24[Build an ADT of mutable counters, using the reference cells defined in Chapter 13.][使用第 13 章定义的引用单元，构造一个可变计数器的 ADT。]

#bi24[Change $"new"$ from a constant to a function taking a $"Unit"$ argument and returning a $"Counter"$, and change the result type of the $"inc"$ operation to $"Unit"$ instead of $"Counter"$.][把 $"new"$ 从常量改为接受一个 $"Unit"$ 参数并返回 $"Counter"$ 的函数，并把 $"inc"$ 操作的结果类型从 $"Counter"$ 改为 $"Unit"$。]

#bi24[(The fullomega checker provides references in addition to existentials.) #h(1fr) □][（fullomega 检查器除存在类型外还提供引用。）#h(1fr) □]

#subsec("", [Existential Objects], [存在对象])

#p224[The “pack and then open” idiom that we saw in the last subsection is the hallmark of ADT-style programming using existential packages.][上一小节看到的「打包再打开」惯用法，是使用存在类型包进行 ADT 风格程序设计的标志。]

#bi24[A package defines an abstract type and its associated operations, and we open each package immediately after it is built, binding a type variable for the abstract type and exposing the ADT's operations abstractly.][一个包定义一个抽象类型及其相关操作，而我们在每个包构造之后立即打开它，为抽象类型绑定一个类型变量，并以抽象方式暴露该 ADT 的操作。]

#bi24[In this section, we show how a simple form of object-style data abstraction can also be viewed as a different programming idiom based on existentials.][本节说明，一种简单形式的对象风格数据抽象也可以看作基于存在类型的另一种程序设计惯用法。]

#bi24[This object model is developed further in Chapter 32.][这一对象模型将在第 32 章进一步发展。]

#p224[We will again use simple counters as our running example, as we did both in the existential ADTs above and in our earlier encounters with objects in Chapters 18 and 19.][我们将再次用简单计数器作为贯穿例子，正如在上面的存在类型 ADT 以及第 18、19 章早先遇到对象时那样。]

#bi24[We again choose a purely functional style, where sending the message $"inc"$ to a counter does not change its internal state in-place, but rather returns a fresh counter object with incremented internal state.][我们同样选择纯函数式风格：向计数器发送消息 $"inc"$ 不会原地改变其内部状态，而是返回一个内部状态已递增的新计数器对象。]

#p224[A counter object comprises two basic components: a number (its internal state), and a pair of methods, $"get"$ and $"inc"$, that can be used to manipulate the state.][一个计数器对象由两个基本成分组成：一个数（其内部状态），以及一对可用于操作该状态的方法 $"get"$ 与 $"inc"$。]

#bi24[We also need to ensure that the only way that the state can be queried or updated is by using one of these two methods.][我们还需要确保，查询或更新该状态的唯一方式就是使用这两个方法之一。]

#bi24[This can be accomplished by wrapping the state and methods in an existential package, abstracting the type of the state.][这可以通过把状态与方法包装进一个存在类型包、并对状态的类型进行抽象来实现。]

#bi24[For example, a counter object holding the value $5$ might be written][例如，一个保存值 $5$ 的计数器对象可以写成]

#block(breakable: false, above: 0pt, below: 0pt)[#code("c = {*Nat,\n     {state = 5,\n      methods = {get = λx:Nat. x,\n                 inc = λx:Nat. succ(x)}}}\n    as Counter;")]

#bi24[where:][其中：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("Counter = {∃X, {state:X, methods: {get:X→Nat, inc:X→X}}};")]

#p224[To use a method of a counter object, we open the existential and apply the appropriate element of its methods to its state field.][要使用计数器对象的方法，我们打开存在类型包，并把其 $"methods"$ 中相应的元素应用到它的 $"state"$ 字段。]

#bi24[For example, to get the current value of $c$ we can write:][例如，要取得 $c$ 的当前值，可以写：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {X,body} = c in body.methods.get(body.state);\n▶ 5 : Nat")]

#bi24[More generally, we can define a little function that “sends the get message” to any counter:][更一般地，我们可以定义一个小函数，向任意计数器「发送 get 消息」：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("sendget = λc:Counter.\n            let {X,body} = c in\n            body.methods.get(body.state);\n▶ sendget : Counter → Nat")]

#p224[Invoking the $"inc"$ method of a counter object is a little more complicated.][调用计数器对象的 $"inc"$ 方法要稍微复杂一些。]

#bi24[If we simply do the same as for $"get"$, the typechecker complains][如果我们只是像处理 $"get"$ 那样照做，类型检查器就会报错]

#block(breakable: false, above: 0pt, below: 0pt)[#code("let {X,body} = c in body.methods.inc(body.state);\n▶ Error: Scoping error!")]

#bi24[because the type variable $X$ appears free in the type of the body of the $"let"$.][因为类型变量 $X$ 自由出现在该 $"let"$ 的主体的类型中。]

#bi24[Indeed, what we've written doesn't make intuitive sense either, since the result of the $"inc"$ method is a bare internal state, not an object.][确实，我们写出的东西在直观上也不合理，因为 $"inc"$ 方法的结果是一个未包装的内部状态，而不是一个对象。]

#bi24[To satisfy both the typechecker and our informal understanding of what invoking $"inc"$ should do, we must take this fresh internal state and repackage it as a counter object, using the same record of methods and the same internal state type as in the original object:][为了同时满足类型检查器与我们对调用 $"inc"$ 应做什么的非形式理解，我们必须取这个新的内部状态，并把它重新打包为计数器对象，所用方法与内部状态类型都与原对象相同：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("c1 = let {X,body} = c in\n       {*X,\n        {state = body.methods.inc(body.state),\n         methods = body.methods}}\n     as Counter;")]

#bi24[More generally, to “send the inc message” to a counter, we can write:][更一般地，要向计数器「发送 inc 消息」，可以写：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("sendinc = λc:Counter.\n            let {X,body} = c in\n              {*X,\n               {state = body.methods.inc(body.state),\n                methods = body.methods}}\n              as Counter;\n▶ sendinc : Counter → Counter")]

#block(breakable: false, above: 0pt, below: 0pt)[
#bi24[More complex operations on counters can be implemented in terms of these two basic operations:][计数器上更复杂的操作可以用这两个基本操作来实现：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("add3 = λc:Counter. sendinc (sendinc (sendinc c));\n▶ add3 : Counter → Counter")]
]

#block(breakable: false, above: 0pt, below: 0pt)[
#thm("Exercise", "练习", "24.2.3", [Recommended, « « «], [推荐，« « «])

#bi24[Implement $"FlipFlop"$ objects with $"Counter"$ objects as their internal representation type, using the $"FlipFlop"$ ADT above as a model. #h(1fr) □][以上面的 $"FlipFlop"$ ADT 为范本，用 $"Counter"$ 对象作为内部表示类型来实现 $"FlipFlop"$ 对象。#h(1fr) □]
]

#thm("Exercise", "练习", "24.2.4", [Recommended, « «], [推荐，« «])

#bi24[Use the fullomega checker to implement a stateful variant of $"Counter"$ objects, following Exercise 24.2.2. #h(1fr) □][按照练习 24.2.2，使用 fullomega 检查器实现 $"Counter"$ 对象的有状态变体。#h(1fr) □]

#subsec("", [Objects vs. ADTs], [对象与 ADT 之比较])

#p224[The examples in the previous section do not constitute a full-blown model of object-oriented programming.][上一节的例子并不构成一个完整的面向对象程序设计模型。]

#bi24[Many of the features that we saw in Chapters 18 and 19, including subtyping, classes, inheritance, and recursion via $"self"$ and $"super"$, are missing here.][第 18、19 章看到的许多特性——包括子类型化、类、继承，以及经由 $"self"$ 与 $"super"$ 的递归——在这里都缺失。]

#bi24[We will come back to modeling these features in Chapter 32, when we have added some necessary refinements to our type system.][我们将在第 32 章回到这些特性的建模，届时我们已经对类型系统作了一些必要的细化。]

#bi24[But there are already several interesting comparisons to be made between these simple objects and the ADTs discussed previously.][但这些简单对象与前面讨论的 ADT 之间，已经可以作若干有意思的比较。]

#p224[At the coarsest level, the two programming idioms fall at opposite ends of a spectrum: when programming with ADTs, packages are opened immediately after they are built; on the other hand, when packages are used to model objects they are kept closed as long as possible—until the moment when they must be opened so that one of the methods can be applied to the internal state.][在最粗略的层面上，这两种程序设计惯用法位于光谱的两端：用 ADT 编程时，包在构造之后立即被打开；反之，用包来建模对象时，包被尽可能久地保持关闭——直到必须打开它、以便把某个方法应用到内部状态的那一刻。]

#p224[A consequence of this difference is that “the abstract type of counters” refers to different things in the two styles.][这一差异的一个后果是：「计数器的抽象类型」在两种风格中指的是不同的东西。]

#bi24[In an ADT-style program, the counter values manipulated by client code such as the $"add3"$ function are elements of the underlying representation type (e.g., simple numbers).][在 ADT 风格的程序中，由 $"add3"$ 这类客户代码操纵的计数器值，是底层表示类型的元素（例如简单数值）。]

#bi24[In an object-style program, each counter is a whole package—including not only a number, but also the implementations of the $"get"$ and $"inc"$ methods.][在对象风格的程序中，每个计数器都是一个完整的包——不仅包含一个数，还包含 $"get"$ 与 $"inc"$ 方法的实现。]

#bi24[This stylistic difference is reflected in the fact that, in the ADT style, the type $"Counter"$ is a bound type variable introduced by the $"let"$ construct, while in the object style $"Counter"$ stands for the whole existential type][这一风格差异反映在：在 ADT 风格中，类型 $"Counter"$ 是由 $"let"$ 构造引入的约束类型变量；而在对象风格中，$"Counter"$ 代表整个存在类型]

#align(center)[$ {exists X, {"state":X, "methods": {"get":X -> "Nat", "inc":X -> X}}}. $]

#p224[Thus, at run time, all the counter values generated from the counter ADT are just bare elements of the same internal representation type, and there is a single implementation of the counter operations that works on this internal representation.][因此，在运行时，由计数器 ADT 生成的所有计数器值都只是同一内部表示类型的未包装元素，而计数器操作只有一份作用于该内部表示的实现。]

#bi24[By contrast, each counter object carries its own representation type together with its own set of methods that work for this representation type.][相比之下，每个计数器对象都携带自己的表示类型，以及自己那套适用于该表示类型的方法。]

#p224[These differences between objects and ADTs lead to contrasting pragmatic advantages.][对象与 ADT 之间的这些差异带来了各有千秋的实用优势。]

#bi24[One obvious one is that, since each object chooses its own representation and carries its own operations, a single program can freely intermix many different implementations of the same object type.][一个明显的优势是：由于每个对象选择自己的表示并携带自己的操作，单个程序可以自由混合同一对象类型的许多不同实现。]

#bi24[This is particularly convenient in the presence of subtyping and inheritance: we can define a single, general class of objects and then produce many different refinements, each with its own slightly (or completely) different representation.][在存在子类型化与继承时，这尤其方便：我们可以定义一个单一的一般对象类，然后产生许多不同的细化，每个细化都有自己略有（或完全）不同的表示。]

#bi24[Since instances of these refined classes all share the same general type, they can be manipulated by the same generic code, stored together in lists, etc.][由于这些细化类的实例都共享同一个一般类型，它们可以由同一段泛型代码操纵、一起存入列表，等等。]

#p224[For example, a user-interface library may define a generic $"Window"$ class, with subclasses like $"TextWindow"$, $"ContainerWindow"$, $"ScrollableWindow"$, $"TitledWindow"$, $"DialogBox"$, etc.][例如，一个用户界面库可以定义一个泛化的 $"Window"$ 类，其子类如 $"TextWindow"$、$"ContainerWindow"$、$"ScrollableWindow"$、$"TitledWindow"$、$"DialogBox"$ 等。]

#bi24[Each of these subclasses will include its own particular instance variables (e.g., a $"TextWindow"$ may use a $"String"$ instance variable to represent its current contents, whereas a $"ContainerWindow"$ might use a list of $"Window"$ objects), and provide specialized implementations of operations like $"repaint"$ and $"handleMouseEvent"$.][这些子类中的每一个都会包含自己特有的实例变量（例如，$"TextWindow"$ 可能用一个 $"String"$ 实例变量表示其当前内容，而 $"ContainerWindow"$ 可能用一个 $"Window"$ 对象列表），并为 $"repaint"$ 与 $"handleMouseEvent"$ 之类的操作提供特化的实现。]

#bi24[Defining $"Window"$ as an ADT, on the other hand, leads to a less flexible structure.][另一方面，把 $"Window"$ 定义为 ADT 会导致一种灵活性较差的结构。]

#bi24[The concrete representation type of $"Window"$ will need to include a variant type (§11.10) with one case for each specific sort of window, carrying the specialized data relevant to that type of window.][$"Window"$ 的具体表示类型将需要包含一个变体类型（§11.10），其中为每种特定种类的窗口各设一个情形，携带与该种窗口相关的特化数据。]

#bi24[Operations like $"repaint"$ will perform a case on the variant and execute the appropriate specialized code.][像 $"repaint"$ 这样的操作将对变体进行分情形分析，并执行相应的特化代码。]

#bi24[If there are many special forms of windows, this monolithic declaration of the $"Window"$ ADT can easily grow to be quite large and unwieldy.][如果窗口有许多特殊形式，这个单一庞大的 $"Window"$ ADT 声明很容易变得相当庞大而笨重。]

#p224[A second major pragmatic difference between objects and ADTs concerns the status of binary operations—operations that accept two or more arguments of the same abstract type.][对象与 ADT 的第二个主要实用差异涉及二元运算的地位——即接受两个或更多同一抽象类型参数的运算。]

#bi24[To discuss this point coherently, we need to distinguish between two kinds of binary operations:][为了连贯地讨论这一点，我们需要区分两类二元运算：]

#bi24[• Some binary operations can be implemented entirely in terms of the publicly available operations on two abstract values.][• 有些二元运算完全可以只用两个抽象值上公开可用的操作来实现。]

#bi24[For example, to implement an equality operation for counters, all we need to do is ask each for its current value (using $"get"$) and compare the two numbers that we get back—i.e., the $"equal"$ operation can just as well live outside the abstraction boundary that protects the concrete representation of counters.][例如，要为计数器实现相等运算，我们只需（用 $"get"$）询问每个计数器的当前值，并比较得到的两个数——也就是说，$"equal"$ 运算完全可以位于保护计数器具体表示的抽象边界之外。]

#bi24[We call such operations weak binary operations.][我们把这类运算称为弱二元运算。]

#bi24[• Other binary operations cannot be implemented without concrete, privileged access to the representations of both abstract values.][• 另一些二元运算则必须具体地、特权地访问两个抽象值的表示才能实现。]

#bi24[For example, suppose we are implementing an abstraction representing sets of numbers.][例如，假设我们正在实现一个表示数值集合的抽象。]

#bi24[After scouring several algorithms textbooks, we choose a concrete representation of sets as labeled trees obeying some particular complex invariant.][在翻遍几本算法教科书之后，我们选择把集合具体表示为服从某种复杂不变式的带标号树。]

#bi24[An efficient implementation of the union operation on two sets will need to view both of them concretely, as trees.][两个集合上并运算的高效实现需要把两者都具体地看作树。]

#bi24[However, we do not want to expose this concrete representation anywhere in the public interface to our set abstraction.][然而，我们不想在集合抽象的公开接口的任何地方暴露这一具体表示。]

#bi24[So we will need to arrange for $"union"$ to have privileged access to both of its arguments that is not available to ordinary client code—i.e., the $"union"$ operation must live inside the abstraction boundary.][因此，我们需要安排并运算对其两个参数拥有普通客户代码所没有的特权访问——也就是说，并运算必须位于抽象边界之内。]

#bi24[We call such operations strong binary operations.][我们把这类运算称为强二元运算。]

#p224[Weak binary operations are an easy case for both of the styles of abstraction we are considering, since it does not make much difference whether we place them inside or outside of the abstraction boundary.][对于我们考虑的两种抽象风格，弱二元运算都是容易处理的情形，因为把它们放在抽象边界之内还是之外没有太大差别。]

#bi24[If we choose to place them outside, then they may simply be defined as free-standing functions (taking either objects or values of an ADT, as appropriate).][如果选择放在外面，它们可以简单地定义为独立的函数（视情况接受对象或 ADT 的值）。]

#bi24[Placing them inside an ADT is exactly the same (they will then have concrete access to the representations of their arguments, even though they don't really need it).][把它们放进 ADT 内也完全一样（此时它们可以具体访问其参数的表示，尽管它们其实并不需要）。]

#bi24[Placing a weak binary operation inside of an object is only slightly more demanding, since the type of the object now becomes recursive:#footnote[This sort of recursion in object types interacts with inheritance in some tricky ways. See Bruce et al. (1996). #text(font: cjk-font)[对象类型中的这种递归会以一些棘手的方式与继承相互作用。参见 Bruce 等（1996）。]]][把弱二元运算放进对象内部只是稍微麻烦一点，因为对象的类型现在变成递归的：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("EqCounter = {∃X, {state:X, methods: {get:X→Nat, inc:X→X,\n                                     eq:X→EqCounter→Bool}}}")]

#p224[Strong binary operations, on the other hand, cannot be expressed as methods of objects in our model.][另一方面，强二元运算在我们的模型中不能表达为对象的方法。]

#bi24[We can express their types just as we did for weak binary methods above:][我们可以像上面为弱二元方法那样表达它们的类型：]

#block(breakable: false, above: 0pt, below: 0pt)[#code("NatSet = {∃X, {state:X, methods: {empty:X, singleton:Nat→X,\n                                  member:X→Nat→Bool,\n                                  union:X→NatSet→X}}}")]

#bi24[But there is no satisfactory way to implement an object of this type: all we know about the second argument of the $"union"$ operation is that it provides the operations of $"NatSet"$, but these do not give us any way to find out what its elements are so that we can compute the union.][但不存在令人满意的方式来实现这种类型的对象：关于并运算的第二个参数，我们只知道它提供了 $"NatSet"$ 的操作，而这些操作并没有给我们任何办法弄清它的元素是什么，从而计算并集。]

#thm("Exercise", "练习", "24.2.5", [«], [«])

#bi24[Why can't we use the type][为什么不能改用类型]

#block(breakable: false, above: 0pt, below: 0pt)[#code("NatSet = {∃X, {state:X, methods: {empty:X, singleton:Nat→X,\n                                  member:X→Nat→Bool,\n                                  union:X→X→X}}}")]

#bi24[instead? #h(1fr) □][呢？#h(1fr) □]

#p224[In summary, the single representations of ADTs directly support binary operations, while the multiple representations of objects give up binary methods in return for useful flexibility.][总之，ADT 的单一表示直接支持二元运算，而对象的多重表示则以放弃二元方法为代价换取有用的灵活性。]

#bi24[These advantages are complementary; neither style dominates the other.][这些优势是互补的；没有哪种风格支配另一种。]

#p224[One caveat should be added to this discussion.][对这一讨论还应补充一点告诫。]

#bi24[These comparisons apply to the simple, “purist” model of objects presented earlier in the chapter.][这些比较适用于本章前面给出的简单「纯粹」对象模型。]

#bi24[The classes in mainstream object-oriented languages like C++ and Java are designed to allow some forms of strong binary methods, and are actually best described as a kind of compromise between the pure objects and pure ADTs that we have seen in this chapter.][C++ 与 Java 等主流面向对象语言中的类被设计成允许某些形式的强二元方法，实际上最好把它们描述为本章所见纯对象与纯 ADT 之间的一种折中。]

#bi24[In these languages, the type of an object is exactly the name of the class from which it was instantiated, and this type is considered distinct from the names of other classes, even if they provide exactly the same operations (cf. §19.3).][在这些语言中，对象的类型正是实例化它的类的名字，并且该类型被认为与其他类的名字不同，即使它们提供完全相同的操作（参见 §19.3）。]

#bi24[That is, a given object type in these languages has a single implementation given by the corresponding class declaration.][也就是说，这些语言中一个给定的对象类型只有一份由相应类声明给出的实现。]

#bi24[Moreover, subclasses in these languages can add instance variables only to those inherited from superclasses.][此外，这些语言中的子类只能在继承自超类的实例变量之外添加实例变量。]

#bi24[These constraints mean that every object belonging to type $C$ is guaranteed to have all the instance variables defined by the (unique) declaration of class $C$ (and possibly some more).][这些约束意味着，属于类型 $C$ 的每个对象都保证拥有类 $C$ 的（唯一）声明所定义的全部实例变量（并且可能还有更多）。]

#bi24[It now makes sense for a method of such an object to take another $C$ as an argument and concretely access its instance variables, as long as it uses only instance variables defined by $C$.][这样一来，这种对象的方法就可以接受另一个 $C$ 作为参数，并具体访问它的实例变量，只要该方法只使用由 $C$ 定义的实例变量。]

#bi24[This permits strong binary operations such as set union to be defined as methods.][这就允许把集合求并之类的强二元运算定义为方法。]

#bi24[“Hybrid” object models of this sort have been formalized by Pierce and Turner (1993) and Katiyar et al. (1994), and elaborated in more detail by Fisher and Mitchell (Fisher and Mitchell, 1996, 1998; Fisher, 1996b,a).][这类「混合」对象模型已由 Pierce 与 Turner（1993）以及 Katiyar 等（1994）形式化，并由 Fisher 与 Mitchell（Fisher 与 Mitchell，1996，1998；Fisher，1996b,a）作了更详细的阐述。]

#sec("24.3", [Encoding Existentials], [编码存在类型])

#p224[The encoding of pairs as a polymorphic type in §23.4 suggests a similar encoding for existential types in terms of universal types, using the intuition that an element of an existential type is a pair of a type and a value:][§23.4 把对编码为多态类型的做法，提示了用全称类型对存在类型作类似编码，其直观是：存在类型的元素是一个类型与一个值的对：]

#align(center)[$ {exists X, T} = forall Y . (forall X . T -> Y) -> Y. $]

#bi24[That is, an existential package is thought of as a data value that, given a result type and a continuation, calls the continuation to yield a final result.][也就是说，一个存在类型包被看作一个数据值：给定一个结果类型与一个延续，它就调用该延续以产生最终结果。]

#bi24[The continuation takes two arguments—a type $X$ and a value of type $T$—and uses them in computing the final result.][延续接受两个参数——一个类型 $X$ 和一个类型为 $T$ 的值——并用它们计算最终结果。]

#p224[Given this encoding of existential types, the encoding of the packaging and unpackaging constructs is essentially forced.][有了存在类型的这一编码，打包与解包构造的编码基本上就是被逼出来的。]

#bi24[To encode a package][要编码包]

#align(center)[$ {*S, t} "as" {exists X, T} $]

#bi24[we must use $S$ and $t$ to build a value of type $forall Y . (forall X . T -> Y) -> Y$.][我们必须用 $S$ 与 $t$ 构造一个类型为 $forall Y . (forall X . T -> Y) -> Y$ 的值。]

#bi24[This type begins with a universal quantifier, the body of which is an arrow type.][该类型以一个全称量词开头，其主体是一个箭头类型。]

#bi24[An element of this type should therefore begin with two abstractions:][因此，这种类型的元素应当以两个抽象开头：]

#align(center)[$ {*S, t} "as" {exists X, T} = lambda Y . lambda f : (forall X . T -> Y) . dots $]

#p224[To complete the job, we need to return a result of type $Y$; clearly, the only way to do this is to apply $f$ to some appropriate arguments.][为了完成这件事，我们需要返回一个类型为 $Y$ 的结果；显然，做到这一点的唯一办法就是把 $f$ 应用到某些合适的参数上。]

#bi24[First, we supply the type $S$ (this is a natural choice, being the only type we have lying around at the moment):][首先，我们提供类型 $S$（这是自然的选择，因为它是此刻手头唯一的类型）：]

#align(center)[$ {*S, t} "as" {exists X, T} = lambda Y . lambda f : (forall X . T -> Y) . f [S] dots $]

#p224[Now, the type application $f [S]$ has type $[X |-> S](T -> Y)$, i.e., $([X |-> S] T) -> Y$.][现在，类型应用 $f [S]$ 具有类型 $[X |-> S](T -> Y)$，即 $([X |-> S] T) -> Y$。]

#bi24[We can thus supply $t$ (which, by rule $"T-Pack"$, has type $[X |-> S] T$) as the next argument:][于是我们可以把 $t$（由规则 $"T-Pack"$，它具有类型 $[X |-> S] T$）作为下一个参数提供：]

#align(center)[$ {*S, t} "as" {exists X, T} = lambda Y . lambda f : (forall X . T -> Y) . f [S] t $]

#bi24[The type of the whole application $f [S] t$ is now $Y$, as required.][整个应用 $f [S] t$ 的类型现在是 $Y$，符合要求。]

#p224[To encode the unpacking construct $"let" {X, x} = t_1 "in" t_2$, we proceed similarly.][要编码解包构造 $"let" {X, x} = t_1 "in" t_2$，我们类似地进行。]

#bi24[First, the typing rule $"T-Unpack"$ tells us that $t_1$ should have some type ${exists X, T_(11)}$, that $t_2$ should have type $T_2$ (under an extended context binding $X$ and $x : T_(11)$), and that $T_2$ is the type we expect for the whole $"let" dots.h "in" dots.h$ expression.#footnote[Strictly speaking, the fact that the translation requires these extra bits of type information not present in the syntax of terms means that what we are translating is actually typing derivations, not terms. We have seen a similar situation in the definition of the coercion semantics for subtyping in §15.6. #text(font: cjk-font)[严格说来，这一翻译需要语法中没有的额外类型信息，这意味着我们实际翻译的是定型推导，而不是项。我们在 §15.6 子类型化强制语义的定义中见过类似情形。]]][首先，定型规则 $"T-Unpack"$ 告诉我们：$t_1$ 应当具有某个类型 ${exists X, T_(11)}$；$t_2$ 应当具有类型 $T_2$（在绑定了 $X$ 与 $x : T_(11)$ 的扩展类型上下文下）；而 $T_2$ 就是我们期望整个 $"let" dots.h "in" dots.h$ 表达式具有的类型。]

#bi24[As in the Church encodings in §23.4, the intuition here is that the introduction form (${*S, t}$) is encoded as an active value that “performs its own elimination.”][正如 §23.4 中的 Church 编码那样，这里的直观是：引入形式（${*S, t}$）被编码为一个「执行自身消去」的主动值。]

#bi24[So the encoding of the elimination form here should simply take the existential package $t_1$ and apply it to enough arguments to yield a result of the desired type $T_2$:][因此，消去形式的编码在这里应当简单地取存在类型包 $t_1$，并把它应用到足够多的参数上，以产生所需类型 $T_2$ 的结果：]

#align(center)[$ "let" {X, x} = t_1 "in" t_2 = t_1 dots $]

#p224[The first argument to $t_1$ should be the desired result type of the whole expression, i.e., $T_2$:][传给 $t_1$ 的第一个参数应当是整个表达式期望的结果类型，即 $T_2$：]

#align(center)[$ "let" {X, x} = t_1 "in" t_2 = t_1 [T_2] dots $]

#bi24[Now, the application $t_1 [T_2]$ has type $(forall X . T_(11) -> T_2) -> T_2$.][现在，应用 $t_1 [T_2]$ 具有类型 $(forall X . T_(11) -> T_2) -> T_2$。]

#bi24[That is, if we can now supply another argument of type $(forall X . T_(11) -> T_2)$, we will be finished.][也就是说，如果我们现在能再提供一个类型为 $(forall X . T_(11) -> T_2)$ 的参数，就大功告成了。]

#bi24[Such an argument can be obtained by abstracting the body $t_2$ on the variables $X$ and $x$:][这样的参数可以通过对变量 $X$ 与 $x$ 抽象主体 $t_2$ 得到：]

#align(center)[$ "let" {X, x} = t_1 "in" t_2 = t_1 [T_2] (lambda X . lambda x : T_(11) . t_2). $]

#bi24[This finishes the encoding.][编码到此完成。]

#thm("Exercise", "练习", "24.3.1", [Recommended, « «], [推荐，« «])

#bi24[Take a blank piece of paper and, without looking at the above encoding, regenerate it from scratch. #h(1fr) □][拿一张白纸，不要看上面的编码，从头重新推导出来。#h(1fr) □]

#thm("Exercise", "练习", "24.3.2", [« « «], [« « «])

#bi24[What must we prove to be confident that this encoding of existentials is correct? #h(1fr) □][要确信这一存在类型编码是正确的，我们必须证明什么？#h(1fr) □]

#thm("Exercise", "练习", "24.3.3", [« « « «], [« « « «])

#bi24[Can we go the other direction, encoding universal types in terms of existential types? #h(1fr) □][我们能否反过来，用存在类型来编码全称类型？#h(1fr) □]

#sec("24.4", [Notes], [注记])

#bi24[The correspondence between ADTs and existential types was first developed by Mitchell and Plotkin (1988), who also noticed the connection with objects.][ADT 与存在类型之间的对应最初由 Mitchell 与 Plotkin（1988）建立，他们还注意到与对象的联系。]

#bi24[Pierce and Turner (1994) elaborated this connection in detail—see Chapter 32 for details and further citations.][Pierce 与 Turner（1994）详细阐述了这一联系——细节与更多引用参见第 32 章。]

#bi24[The tradeoffs between objects and ADTs have been discussed by Reynolds (1975), Cook (1991), Bruce et al. (1996) and many others.][对象与 ADT 之间的权衡已由 Reynolds（1975）、Cook（1991）、Bruce 等（1996）以及许多人讨论过。]

#bi24[In particular, Bruce et al. (1996) is an extended discussion of binary methods.][特别地，Bruce 等（1996）是对二元方法的扩展讨论。]

#p224[We have seen how existential types offer natural type-theoretic foundations for a simple form of abstract data types.][我们已经看到，存在类型如何为一种简单形式的抽象数据类型提供自然的类型论基础。]

#bi24[To account for the (related, but much more powerful) module systems found in languages like ML, a variety of more sophisticated mechanisms have been studied.][为了说明 ML 等语言中（相关但强大得多的）模块系统，人们研究了各种更精细的机制。]

#bi24[Good starting points for reading in this area are Cardelli and Leroy (1990), Leroy (1994), Harper and Lillibridge (1994), Lillibridge (1997), Harper and Stone (2000), and Crary et al. (2002).][该领域较好的入门阅读材料有 Cardelli 与 Leroy（1990）、Leroy（1994）、Harper 与 Lillibridge（1994）、Lillibridge（1997）、Harper 与 Stone（2000）以及 Crary 等（2002）。]

#epigraph[Type structure is a syntactic discipline for enforcing levels of abstraction. —John Reynolds (1983)][类型结构是一种用于强制抽象层级的语法纪律。——John Reynolds（1983）]
