#import "../template.typ": *

#chapter("11", [Simple Extensions], [简单扩展])

// Typst 0.13 把 leading 从 text 移到了 par；模板 #code 仍向 text 传入 leading，
// 这里提供一个版式完全相同的本地替代，保证本章可独立编译（template.typ 未改动）。
#let code(lines) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em),
  text(font: mono-font, size: 8.2pt, {
    set par(leading: 0.5em)
    lines.map(l => l).join(linebreak())
  }),
)

#bi[The simply typed lambda-calculus has enough structure to make its theoretical properties interesting, but it is not yet much of a programming language.][简单类型 lambda 演算的结构已足以使它的理论性质引人入胜，但它还远不是一门真正的程序设计语言。]

#bi[In this chapter, we begin to close the gap with more familiar languages by introducing a number of familiar features that have straightforward treatments at the level of typing.][本章中，我们开始缩小它与更熟悉的语言之间的差距：引入若干常见特性，它们在定型层面都有直截了当的处理方式。]

#bi[An important theme throughout the chapter is the concept of derived forms.][贯穿本章的一个重要主题是派生形式的概念。]

#sec("11.1", [Base Types], [基类型])

#bi[Every programming language provides a variety of base types—sets of simple, unstructured values such as numbers, booleans, or characters—plus appropriate primitive operations for manipulating these values.][每种程序设计语言都提供多种基类型——由数、布尔值或字符之类简单、无结构的值构成的集合——外加用于操作这些值的适当基本运算。]

#bi[We have already examined natural numbers and booleans in detail; as many other base types as the language designer wants can be added in exactly the same way.][我们已经详细考察过自然数与布尔值；语言设计者想要多少种其他基类型，都可以用完全相同的方式加进来。]

#p2[Besides Bool and Nat, we will occasionally use the base types String (with elements like “hello”) and Float (with elements like 3.14159) to spice up the examples in the rest of the book.][除 Bool 与 Nat 之外，我们偶尔还会使用基类型 String（其元素如 “hello”）与 Float（其元素如 3.14159），为本书余下的例子增添一点色彩。]

#p2[For theoretical purposes, it is often useful to abstract away from the details of particular base types and their operations, and instead simply suppose that our language comes equipped with some set A of uninterpreted or unknown base types, with no primitive operations on them at all.][从理论目的出发，常常有用的是：抛开具体基类型及其运算的细节，转而简单地假定我们的语言配备了某个由未解释的或未知的基类型组成的集合 $A$，且其上根本没有任何基本运算。]

#bi[This is accomplished simply by including the elements of A (ranged over by the metavariable A) in the set of types, as shown in Figure 11-1.][做到这一点，只需把 $A$ 的元素（由元变量 $A$ 取遍）纳入类型集合，如图 11-1 所示。]

#bi[We use the letter $A$ for base types, rather than $B$, to avoid confusion with the symbol $bold(B)$, which we have used to indicate the presence of booleans in a given system.][我们用字母 $A$ 而不是 $B$ 来表示基类型，以免与符号 $bold(B)$ 混淆——我们一直用 $bold(B)$ 来表明某个系统中含有布尔值。]

#bi[A can be thought of as standing for atomic types—another name that is often used for base types, because they have no internal structure as far as the type system is concerned.][可以把 $A$ 理解为代表原子类型——这也是基类型常用的另一个名称，因为就类型系统而言，它们没有内部结构。]

#fig("assets/fig/fig_p140_0.png", [Figure 11-1: Uninterpreted base types], [图 11-1：未解释的基类型], 100)

#p2[We will use A, B, C, etc. as the names of base types.][我们将用 $A$、$B$、$C$ 等作为基类型的名字。]

#bi[Note that, as we did before with variables and type variables, we are using A both as a base type and as a metavariable ranging over base types, relying on context to tell us which is intended in a particular instance.][注意，正如我们此前处理变量与类型变量时那样，这里把 $A$ 既用作一个基类型，又用作取遍基类型的元变量，靠上下文来指明某个具体场合下指的是哪一个。]

#p2[Is an uninterpreted type useless? Not at all.][未解释的类型就毫无用处吗？完全不是。]

#bi[Although we have no way of naming its elements directly, we can still bind variables that range over the elements of a base type.][尽管我们无法直接命名它的元素，但仍然可以绑定取值于某个基类型元素的变量。]

#bi[For example, the function][例如，函数]

#code((
  "λx:A. x;",
  "  ▶ <fun> : A → A",
))

#bi[is the identity function on the elements of A, whatever these may be.][就是 $A$ 的元素上的恒等函数，无论这些元素是什么。]

#bi[Likewise,][同样，]

#code((
  "λx:B. x;",
  "  ▶ <fun> : B → B",
))

#bi[is the identity function on B, while][是 $B$ 上的恒等函数，而]

#code((
  "λf:A→A. λx:A. f(f(x));",
  "  ▶ <fun> : (A→A) → A → A",
))

#bi[is a function that repeats two times the behavior of some given function f on an argument x.][是一个把给定函数 $f$ 在参数 $x$ 上的行为重复两遍的函数。]

#sec("11.2", [The Unit Type], [单元类型])

#bi[Another useful base type, found especially in languages in the ML family, is the singleton type Unit described in Figure 11-2.][另一个有用的基类型——尤其见于 ML 家族的语言——是图 11-2 所描述的单元素类型 Unit。]

#bi[In contrast to the uninterpreted base types of the previous section, this type is interpreted in the simplest possible way: we explicitly introduce a single element—the term constant unit (written with a small u)—and a typing rule making unit an element of Unit.][与上一节未解释的基类型不同，这个类型以尽可能简单的方式得到解释：我们显式引入单个元素——项常量 unit（用小写 u 书写）——以及一条把 unit 定为 Unit 的元素的定型规则。]

#bi[We also add unit to the set of possible result values of computations—indeed, unit is the only possible result of evaluating an expression of type Unit.][我们还将 unit 加入计算可能得到的结果值之列——事实上，求值一个类型为 Unit 的表达式，唯一可能的结果就是 unit。]

#fig("assets/fig/fig_p141_0.png", [Figure 11-2: Unit type], [图 11-2：单元类型], 100)

#p2[Even in a purely functional language, the type Unit is not completely without interest, but its main application is in languages with side effects, such as assignments to reference cells—a topic we will return to in Chapter 13.][即使在纯函数式语言中，类型 Unit 也并非完全没有意义；但它的主要应用是在带副作用的语言里，例如对引用单元赋值——这个话题我们将在第 13 章回到。]

#bi[In such languages, it is often the side effect, not the result, of an expression that we care about; Unit is an appropriate result type for such expressions.][在这类语言中，我们关心的常常是表达式的副作用而非其结果；Unit 正是这类表达式合适的结果类型。]

#p2[This use of Unit is similar to the role of the void type in languages like C and Java.][Unit 的这种用法类似于 C 和 Java 等语言中 void 类型所扮演的角色。]

#bi[The name void suggests a connection with the empty type Bot (cf. §15.4), but the usage of void is actually closer to our Unit.][void 这个名字暗示它与空类型 Bot（参见 §15.4）有关，但 void 的实际用法其实更接近我们的 Unit。]

#sec("11.3", [Derived Forms: Sequencing and Wildcards], [派生形式：顺序复合与通配符])

#bi[In languages with side effects, it is often useful to evaluate two or more expressions in sequence.][在带副作用的语言中，按顺序求值两个或多个表达式常常很有用。]

#bi[The sequencing notation $t_1 ; t_2$ has the effect of evaluating $t_1$, throwing away its trivial result, and going on to evaluate $t_2$.][顺序复合记号 $t_1 ; t_2$ 的效果是：先求值 $t_1$，丢弃它那无关紧要的结果，然后继续求值 $t_2$。]

#bi[at most $O(n)$ but requires at least $O(2^n)$ steps of evaluation to reach a normal form? #h(1fr) □][至多 $O(n)$，但至少需要 $O(2^n)$ 步求值才能到达范式？#h(1fr) □]

#p2[There are actually two different ways to formalize sequencing.][把顺序复合形式化，其实有两种不同做法。]

#bi[One is to follow the same pattern we have used for other syntactic forms: add $t_1 ; t_2$ as a new alternative in the syntax of terms, and then add two evaluation rules][一种是沿用我们处理其他语法形式时的同一套模式：把 $t_1 ; t_2$ 作为项的一种新语法选项加入，然后添加两条求值规则]

#rule-box(
  label: "E-Seq",
  premises: (([$t_1 -> t'_1$],),),
  conclusion: (([$t_1 ; t_2 -> t'_1 ; t_2$],),),
)

#rule-box(
  label: "E-SeqNext",
  premises: (),
  conclusion: (([$"unit" ; t_2 -> t_2$],),),
)

#bi[and a typing rule][以及一条定型规则]

#rule-box(
  label: "T-Seq",
  premises: (([$Gamma tack t_1 : "Unit"$], [$Gamma tack t_2 : T_2$]),),
  conclusion: (([$Gamma tack t_1 ; t_2 : T_2$],),),
)

#bi[capturing the intended behavior of ;.][以刻画「;」的预期行为。]

#p2[An alternative way of formalizing sequencing is simply to regard $t_1 ; t_2$ as an abbreviation for the term $(lambda x : "Unit" . t_2) space t_1$, where the variable x is chosen fresh—i.e., different from all the free variables of $t_2$.][另一种形式化顺序复合的做法，是把 $t_1 ; t_2$ 直接看作项 $(lambda x : "Unit" . t_2) space t_1$ 的缩写，其中变量 $x$ 取新鲜的——即不同于 $t_2$ 的所有自由变量。]

#p2[It is intuitively fairly clear that these two presentations of sequencing add up to the same thing as far as the programmer is concerned: the high-level typing and evaluation rules for sequencing can be derived from the abbreviation of $t_1 ; t_2$ as $(lambda x : "Unit" . t_2) space t_1$.][直观上相当清楚：就程序员而言，这两种顺序复合的表述是一回事——顺序复合的高层定型规则与求值规则，都可以从「$t_1 ; t_2$ 缩写为 $(lambda x : "Unit" . t_2) space t_1$」这一点推导出来。]

#bi[This intuitive correspondence is captured more formally by arguing that typing and evaluation both “commute” with the expansion of the abbreviation.][这一直观对应可以更形式地表述为：定型与求值都与该缩写的展开「可交换」。]

#thm("Theorem", "定理", "11.3.1", [Sequencing is a derived form], [顺序复合是一种派生形式])

#bi[Write λE (“E” for external language) for the simply typed lambda-calculus with the Unit type, the sequencing construct, and the rules E-Seq, E-SeqNext, and T-Seq, and λI (“I” for internal language) for the simply typed lambda-calculus with Unit only.][把带有 Unit 类型、顺序复合构造以及规则 E-Seq、E-SeqNext 与 T-Seq 的简单类型 lambda 演算记作 $lambda_E$（「E」表示外部语言），把只带 Unit 的简单类型 lambda 演算记作 $lambda_I$（「I」表示内部语言）。]

#bi[Let e ∈ λE → λI be the elaboration function that translates from the external to the internal language by replacing every occurrence of $t_1 ; t_2$ with $(lambda x : "Unit" . t_2) space t_1$, where x is chosen fresh in each case.][设 $e in lambda_E -> lambda_I$ 是把外部语言翻译到内部语言的精化函数：它把每一处 $t_1 ; t_2$ 都替换为 $(lambda x : "Unit" . t_2) space t_1$，其中 $x$ 在每一处都取新鲜变量。]

#bi[Now, for each term t of λE, we have][于是，对 $lambda_E$ 的每个项 $t$，都有]

#p2[• $t ->_E t'$ iff $e(t) ->_I e(t')$][• $t ->_E t'$ 当且仅当 $e(t) ->_I e(t')$]

#p2[• $Gamma tack_E t : T$ iff $Gamma tack_I e(t) : T$][• $Gamma tack_E t : T$ 当且仅当 $Gamma tack_I e(t) : T$]

#bi[where the evaluation and typing relations of λE and λI are annotated with E and I, respectively, to show which is which. #h(1fr) □][其中 $lambda_E$ 与 $lambda_I$ 的求值关系与定型关系分别标注 E 与 I，以表明各属哪一个。#h(1fr) □]

#bi[*Proof:* Each direction of each “iff” proceeds by straightforward induction on the structure of t. #h(1fr) □][*证明：*每个「当且仅当」的每个方向，都对 $t$ 的结构作直接归纳。#h(1fr) □]

#p2[Theorem 11.3.1 justifies our use of the term derived form, since it shows that the typing and evaluation behavior of the sequencing construct can be derived from those of the more fundamental operations of abstraction and application.][定理 11.3.1 证成了我们使用「派生形式」一词：它表明，顺序复合构造的定型行为与求值行为，可以从抽象与应用这两个更基本的运算的行为推导出来。]

#bi[The advantage of introducing features like sequencing as derived forms rather than as full-fledged language constructs is that we can extend the surface syntax (i.e., the language that the programmer actually uses to write programs) without adding any complexity to the internal language about which theorems such as type safety must be proved.][把顺序复合之类的特性作为派生形式而非完整的语言构造引入，好处在于：我们可以扩充表层语法（即程序员实际用来写程序的语言），而不必给那个必须为之证明类型安全之类定理的内部语言增加任何复杂性。]

#bi[This method of factoring the descriptions of language features can already be found in the Algol 60 report (Naur et al., 1963), and it is heavily used in many more recent language definitions, notably the Definition of Standard ML (Milner, Tofte, and Harper, 1990; Milner, Tofte, Harper, and MacQueen, 1997).][这种把语言特性的描述分解开来的方法，在 Algol 60 报告（Naur 等，1963）中已可见到，并在许多较新的语言定义中被大量使用，尤其是《Standard ML 定义》（Milner、Tofte 与 Harper，1990；Milner、Tofte、Harper 与 MacQueen，1997）。]

#p2[Derived forms are often called syntactic sugar, following Landin.][沿袭 Landin 的说法，派生形式常被称为语法糖。]

#bi[Replacing a derived form with its lower-level definition is called desugaring.][用其较低层的定义替换派生形式，称为脱糖。]

#p2[Another derived form that will be useful in examples later on is the “wildcard” convention for variable binders.][后面例子中还会用到另一种派生形式：变量绑定器的「通配符」约定。]

#bi[It often happens (for example, in terms created by desugaring sequencing) that we want to write a “dummy” lambda-abstraction in which the parameter variable is not actually used in the body of the abstraction.][常常会出现这样的情况（例如在脱糖顺序复合所得的项中）：我们想写一个「占位」的 lambda 抽象，其参数变量在抽象体中其实并未使用。]

#bi[In such cases, it is annoying to have to explicitly choose a name for the bound variable; instead, we would like to replace it by a wildcard binder, written $"_"$.][这种情况下，还得显式给约束变量挑个名字，实在烦人；我们更愿意把它换成一个通配符绑定器，写作 $"_"$。]

#bi[That is, we will write $lambda "_" : S . t$ to abbreviate $lambda x : S . t$, where x is some variable not occurring in t.][也就是说，我们将用 $lambda "_" : S . t$ 来缩写 $lambda x : S . t$，其中 $x$ 是某个不出现在 $t$ 中的变量。]

#bi[#text(weight: "bold")[Exercise 11.3.2 [«]]: Give typing and evaluation rules for wildcard abstractions, and prove that they can be derived from the abbreviation stated above. #h(1fr) □][#text(weight: "bold")[练习 11.3.2 [«]]：给出通配符抽象的定型规则与求值规则，并证明它们可由上面所述的缩写推导出来。#h(1fr) □]

#sec("11.4", [Ascription], [类型归属])

#bi[Another simple feature that will frequently come in handy later is the ability to explicitly ascribe a particular type to a given term (i.e., to record in the text of the program an assertion that this term has this type).][另一个以后会经常派上用场的简单特性，是能够把一个特定类型显式地归属给给定的项（也就是在程序文本中记录一个断言：该项具有这个类型）。]

#bi[We write “t as T” for “the term t, to which we ascribe the type T.”][我们把「$t$ as $T$」读作「项 $t$，我们将其归属为类型 $T$」。]

#bi[The typing rule T-Ascribe for this construct (cf. Figure 11-3) simply verifies that the ascribed type T is, indeed, the type of t.][该构造的定型规则 T-Ascribe（参见图 11-3）只是验证所归属的类型 $T$ 确实是 $t$ 的类型。]

#bi[The evaluation rule E-Ascribe is equally straightforward: it just throws away the ascription, leaving t free to evaluate as usual.][求值规则 E-Ascribe 同样直截了当：它直接丢弃归属，让 $t$ 照常自由求值。]

#fig("assets/fig/fig_p144_0.png", [Figure 11-3: Ascription], [图 11-3：类型归属], 100)

#p2[There are a number of situations where ascription can be useful in programming.][在程序设计中，类型归属在不少场合都有用。]

#bi[One common one is documentation.][一个常见的场合是文档化。]

#bi[It can sometimes become difficult for a reader to keep track of the types of the subexpressions of a large compound expression.][对于大型复合表达式的各个子表达式，读者有时会难以跟踪它们的类型。]

#bi[Judicious use of ascription can make such programs much easier to follow.][审慎地使用归属，能让这类程序易读得多。]

#p2[Similarly, in a particularly complex expression, it may not even be clear to the writer what the types of all the subexpressions are.][同样，在特别复杂的表达式中，甚至连作者自己也未必清楚所有子表达式的类型。]

#bi[Sprinkling in a few ascriptions is a good way of clarifying the programmer’s thinking.][撒上几处归属，是理清程序员思路的好办法。]

#bi[Indeed, ascription is sometimes a valuable aid in pinpointing the source of puzzling type errors.][事实上，归属有时还是定位那些令人困惑的类型错误来源的宝贵助力。]

#p2[Another use of ascription is for controlling the printing of complex types.][类型归属的另一种用途是控制复杂类型的打印。]

#bi[The typecheckers used to check the examples shown in this book—and the accompanying OCaml implementations whose names begin with the prefix full—provide a simple mechanism for introducing abbreviations for long or complex type expressions.][用于检查本书示例的类型检查器——以及随书提供、名字以 full 为前缀的 OCaml 实现——提供了一种简单机制，用来为冗长或复杂的类型表达式引入缩写。]

#bi[(The abbreviation mechanism is omitted from the other implementations to make them easier to read and modify.)][（其他实现省略了缩写机制，以便更易阅读与修改。）]

#bi[For example, the declaration][例如，声明]

#code((
  "UU = Unit→Unit;",
))

#bi[makes UU an abbreviation for Unit→Unit in what follows.][使 UU 在后续内容中成为 Unit→Unit 的缩写。]

#bi[Wherever UU is seen, Unit→Unit is understood.][凡见到 UU 之处，都理解为 Unit→Unit。]

#bi[We can write, for example:][例如，我们可以写：]

#code((
  "(λf:UU. f unit) (λx:Unit. x);",
))

#p2[During type-checking, these abbreviations are expanded automatically as necessary.][在类型检查过程中，这些缩写会按需自动展开。]

#bi[Conversely, the typecheckers attempt to collapse abbreviations whenever possible.][反过来，类型检查器也尽可能尝试把类型折叠成缩写。]

#bi[(Specifically, each time they calculate the type of a subterm, they check whether this type exactly matches any of the currently defined abbreviations, and if so replace the type by the abbreviation.)][（具体来说，每当算出某个子项的类型，它都会检查该类型是否与当前已定义的某个缩写精确匹配，若匹配就把该类型替换成缩写。）]

#bi[This normally gives reasonable results, but occasionally we may want a type to print differently, either because the simple matching strategy causes the typechecker to miss an opportunity to collapse an abbreviation (for example, in systems where the fields of record types can be permuted, it will not recognize that {a:Bool,b:Nat} is interchangeable with {b:Nat,a:Bool}), or because we want the type to print differently for some other reason.][这通常给出合理的结果，但偶尔我们也希望某个类型以不同方式打印：或者是因为这种简单的匹配策略使类型检查器错过了折叠某个缩写的机会（例如在记录类型的字段可置换的系统中，它不会认识到 ${a : "Bool", b : "Nat"}$ 与 ${b : "Nat", a : "Bool"}$ 可以互换），或者是因为出于别的理由我们希望该类型按不同方式打印。]

#bi[For example, in][例如，在]

#code((
  "λf:Unit→Unit. f;",
  "  ▶ <fun> : (Unit→Unit) → UU",
))

#bi[the abbreviation UU is collapsed in the result of the function, but not in its argument.][缩写 UU 在函数的结果中被折叠，但在其参数中没有。]

#bi[If we want the type to print as UU→UU, we can either change the type annotation on the abstraction][若希望类型打印为 UU→UU，我们可以改变抽象上的类型标注]

#code((
  "λf:UU. f;",
  "  ▶ <fun> : UU → UU",
))

#bi[or else add an ascription to the whole abstraction:][或者给整个抽象加上归属：]

#code((
  "(λf:Unit→Unit. f) as UU→UU;",
  "  ▶ <fun> : UU → UU",
))

#p2[When the typechecker processes an ascription t as T, it expands any abbreviations in T while checking that t has type T, but then yields T itself, exactly as written, as the type of the ascription.][类型检查器处理归属 $t$ as $T$ 时，会在检查 $t$ 具有类型 $T$ 的同时展开 $T$ 中的任何缩写，但随后返回 $T$ 本身——完全按书写的样子——作为该归属的类型。]

#bi[This use of ascription to control the printing of types is somewhat particular to the way the implementations in this book have been engineered.][这种用归属控制类型打印的用法，多少是本书实现的具体工程方式所特有的。]

#bi[In a full-blown programming language, mechanisms for abbreviation and type printing will either be unnecessary (as in Java, for example, where by construction all types are represented by short names—cf. Chapter 19) or else much more tightly integrated into the language (as in OCaml—cf. Rémy and Vouillon, 1998; Vouillon, 2000).][在完整的程序设计语言中，缩写与类型打印的机制要么是不必要的（例如在 Java 中，按构造所有类型都用短名字表示——参见第 19 章），要么被更紧密地集成进语言（如 OCaml——参见 Rémy 与 Vouillon，1998；Vouillon，2000）。]

#p2[A final use of ascription that will be discussed in more detail in §15.5 is as a mechanism for abstraction.][归属的最后一种用途将在 §15.5 中更详细地讨论：作为抽象的一种机制。]

#bi[In systems where a given term t may have many different types (for example, systems with subtyping), ascription can be used to “hide” some of these types by telling the typechecker to treat t as if it had only a smaller set of types.][在给定项 $t$ 可以具有许多不同类型的系统中（例如带子类型化的系统），归属可以通过让类型检查器把 $t$ 当作只具有一个较小的类型集合，来「隐藏」其中某些类型。]

#bi[The relation between ascription and casting is also discussed in §15.5.][归属与强制转换（casting）之间的关系也在 §15.5 中讨论。]

#bi[#text(weight: "bold")[Exercise 11.4.1 [Recommended, ««]]: (1) Show how to formulate ascription as a derived form. Prove that the “official” typing and evaluation rules given here correspond to your definition in a suitable sense.][#text(weight: "bold")[练习 11.4.1［推荐，««］]：（1）说明如何把类型归属表述为一种派生形式。证明这里给出的「正式」定型规则与求值规则在适当意义上对应于你的定义。]

#bi[(2) Suppose that, instead of the pair of evaluation rules E-Ascribe and E-Ascribe1, we had given an “eager” rule][（2）假设我们给出的不是 E-Ascribe 与 E-Ascribe1 这一对求值规则，而是一条「急切」规则]

#rule-box(
  conclusion: (([$t_1 space "as" space T -> t_1$],),),
)

#bi[that throws away an ascription as soon as it is reached. Can ascription still be considered as a derived form? #h(1fr) □][它在归属一出现时就将其丢弃。这样还能把类型归属看作派生形式吗？#h(1fr) □]

#sec("11.5", [Let Bindings], [Let 绑定])

#bi[When writing a complex expression, it is often useful—both for avoiding repetition and for increasing readability—to give names to some of its subexpressions.][编写复杂表达式时，为其中某些子表达式命名常常很有用——既能避免重复，又能提高可读性。]

#bi[Most languages provide one or more ways of doing this.][大多数语言都提供一种或多种做法。]

#bi[In ML, for example, we write $"let" x = t_1 "in" t_2$ to mean “evaluate the expression $t_1$ and bind the name x to the resulting value while evaluating $t_2$.”][例如在 ML 中，我们写 $"let" x = t_1 "in" t_2$，意思是「求值表达式 $t_1$，并把名字 $x$ 绑定到所得的值上，同时求值 $t_2$」。]

#p2[Our let-binder (summarized in Figure 11-4) follows ML’s in choosing a call-by-value evaluation order, where the let-bound term must be fully evaluated before evaluation of the let-body can begin.][我们的 let 绑定器（汇总于图 11-4）沿用 ML 的做法，选择按值调用的求值顺序：let 所绑定的项必须完全求值之后，才能开始求值 let 的主体。]

#bi[The typing rule T-Let tells us that the type of a let can be calculated by calculating the type of the let-bound term, extending the context with a binding with this type, and in this enriched context calculating the type of the body, which is then the type of the whole let expression.][定型规则 T-Let 告诉我们：计算 let 的类型，可以先算出 let 所绑定项的类型，用该类型的一个绑定扩充类型上下文，再在这个更丰富的上下文中计算主体的类型，这个类型也就是整个 let 表达式的类型。]

#fig("assets/fig/fig_p146_0.png", [Figure 11-4: Let binding], [图 11-4：Let 绑定], 100)

#bi[#text(weight: "bold")[Exercise 11.5.1 [Recommended, «««]]: The letexercise typechecker (available at the book’s web site) is an incomplete implementation of let expressions: basic parsing and printing functions are provided, but the clauses for TmLet are missing from the eval1 and typeof functions (in their place, you’ll find dummy clauses that match everything and crash the program with an assertion failure). Finish it. #h(1fr) □][#text(weight: "bold")[练习 11.5.1［推荐，«««］]：letexercise 类型检查器（可在本书网站获取）是 let 表达式的一个不完整实现：基本的语法分析与打印函数已经提供，但 eval1 与 typeof 函数中缺少处理 TmLet 的子句（原处只有一些哑子句，它们匹配一切并以断言失败让程序崩溃）。请完成它。#h(1fr) □]

#p2[Can let also be defined as a derived form?][let 也能定义为派生形式吗？]

#bi[Yes, as Landin showed; but the details are slightly more subtle than what we did for sequencing and ascription.][可以，如 Landin 所示；但细节比我们处理顺序复合与类型归属时略微微妙。]

#bi[Naively, it is clear that we can use a combination of abstraction and application to achieve the effect of a let-binding:][直观上很清楚，我们可以用抽象与应用的组合来达到 let 绑定的效果：]

#rule-box(
  conclusion: (([$"let" x = t_1 "in" t_2 quad = quad (lambda x : T_1 . t_2) space t_1$],),),
)

#p2[But notice that the right-hand side of this abbreviation includes the type annotation $T_1$, which does not appear on the left-hand side.][但请注意，这个缩写的右端含有类型标注 $T_1$，而左端并没有出现它。]

#bi[That is, if we imagine derived forms as being desugared during the parsing phase of some compiler, then we need to ask how the parser is supposed to know that it should generate $T_1$ as the type annotation on the λ in the desugared internal-language term.][也就是说，若把派生形式想象成在某个编译器的语法分析阶段被脱糖，那么我们就要问：语法分析器凭什么知道应当生成 $T_1$，作为脱糖后内部语言项中 $lambda$ 上的类型标注呢？]

#p2[The answer, of course, is that this information comes from the typechecker!][答案当然是：这一信息来自类型检查器！]

#bi[We discover the needed type annotation simply by calculating the type of $t_1$.][我们只要计算 $t_1$ 的类型，就能发现所需的类型标注。]

#bi[More formally, what this tells us is that the let constructor is a slightly different sort of derived form than the ones we have seen up till now: we should regard it not as a desugaring transformation on terms, but as a transformation on typing derivations (or, if you prefer, on terms decorated by the typechecker with the results of its analysis) that maps a derivation involving let][更形式地说，这说明 let 构造是一种与迄今所见略有不同的派生形式：不应把它看作项上的脱糖变换，而应看作定型推导上的变换（或者，如果你愿意，看作类型检查器用其分析结果装饰过的项上的变换），它把含有 let 的推导]

#rule-box(
  label: "T-Let",
  premises: (([$Gamma tack t_1 : T_1$], [$Gamma, x : T_1 tack t_2 : T_2$]),),
  conclusion: (([$Gamma tack "let" x = t_1 "in" t_2 : T_2$],),),
)

#bi[to one using abstraction and application:][映射为使用抽象与应用的推导：]

#rule-box(
  label: "T-App",
  premises: (
    ([$Gamma, x : T_1 tack t_2 : T_2$], [$"T-Abs"$]),
    ([$Gamma tack lambda x : T_1 . t_2 : T_1 -> T_2$], [$Gamma tack t_1 : T_1$]),
  ),
  conclusion: (([$Gamma tack (lambda x : T_1 . t_2) space t_1 : T_2$],),),
)

#p2[Thus, let is “a little less derived” than the other derived forms we have seen: we can derive its evaluation behavior by desugaring it, but its typing behavior must be built into the internal language.][因此，let 比我们见过的其他派生形式「稍微不那么派生」：我们可以通过脱糖得到它的求值行为，但它的定型行为必须内建到内部语言中。]

#p2[In Chapter 22 we will see another reason not to treat let as a derived form: in languages with Hindley–Milner (i.e., unification-based) polymorphism, the let construct is treated specially by the typechecker, which uses it for generalizing polymorphic definitions to obtain typings that cannot be emulated using ordinary λ-abstraction and application.][第 22 章我们还会看到另一个不把 let 当作派生形式的理由：在具有 Hindley–Milner（即基于合一）多态的语言中，类型检查器对 let 构造作特殊处理，用它把多态定义一般化，从而得到用普通 $lambda$ 抽象与应用无法模拟的定型。]

#bi[#text(weight: "bold")[Exercise 11.5.2 [««]]: Another way of defining let as a derived form might be to desugar it by “executing” it immediately—i.e., to regard $"let" x = t_1 "in" t_2$ as an abbreviation for the substituted body $[x |-> t_1] t_2$. Is this a good idea? #h(1fr) □][#text(weight: "bold")[练习 11.5.2 [««]]：把 let 定义为派生形式的另一种做法，也许是立即「执行」它来完成脱糖——即把 $"let" x = t_1 "in" t_2$ 看作替换后的主体 $[x |-> t_1] t_2$ 的缩写。这是个好主意吗？#h(1fr) □]

#sec("11.6", [Pairs], [序对])

#bi[Most programming languages provide a variety of ways of building compound data structures.][大多数程序设计语言都提供多种构造复合数据结构的方式。]

#bi[The simplest of these is pairs, or more generally tuples, of values.][其中最简单的是值的序对，更一般地说是元组。]

#bi[We treat pairs in this section, then do the more general cases of tuples and labeled records in §11.7 and §11.8.][本节处理序对，§11.7 与 §11.8 再处理更一般的元组与带标签的记录。]

#p2[The formalization of pairs is almost too simple to be worth discussing—by this point in the book, it should be about as easy to read the rules in Figure 11-5 as to wade through a description in English conveying the same information.][序对的形式化几乎简单到不值得讨论——读到本书这里，看图 11-5 中的规则，应该和啃一段传达同样信息的英文描述差不多容易。]

#bi[However, let’s look briefly at the various parts of the definition to emphasize the common pattern.][不过，我们还是简略看看这个定义的各个部分，以强调其中共同的模式。]

#fig("assets/fig/fig_p148_0.png", [Figure 11-5: Pairs], [图 11-5：序对], 100)

#p2[Adding pairs to the simply typed lambda-calculus involves adding two new forms of term—pairing, written ${t_1, t_2}$, and projection, written $t.1$ for the first projection from $t$ and $t.2$ for the second projection—plus one new type constructor, $T_1 times T_2$, called the product (or sometimes the cartesian product) of $T_1$ and $T_2$.][把序对加入简单类型 lambda 演算，需要增加两种新的项形式——配对，写作 ${t_1, t_2}$；以及投影，从 $t$ 取第一投影写作 $t.1$，取第二投影写作 $t.2$——再加一个类型构造器 $T_1 times T_2$，称为 $T_1$ 与 $T_2$ 的积（有时也叫笛卡儿积）。]

#bi[Pairs are written with curly braces to emphasize the connection to records in the §11.8.][序对用花括号书写，以强调它与 §11.8 中记录的联系。]

#p2[For evaluation, we need several new rules specifying how pairs and projection behave.][求值方面，我们需要几条新规则来说明序对与投影的行为。]

#bi[E-PairBeta1 and E-PairBeta2 specify that, when a fully evaluated pair meets a first or second projection, the result is the appropriate component.][E-PairBeta1 与 E-PairBeta2 规定：当一个已完全求值的序对遇到第一或第二投影时，结果就是相应的分量。]

#bi[E-Proj1 and E-Proj2 allow reduction to proceed under projections, when the term being projected from has not yet been fully evaluated.][E-Proj1 与 E-Proj2 允许在被投影的项尚未完全求值时，在投影之下继续归约。]

#bi[E-Pair1 and E-Pair2 evaluate the parts of pairs: first the left part, and then—when a value appears on the left—the right part.][E-Pair1 与 E-Pair2 求值序对的各部分：先求左边部分，然后——当左边成为值时——再求右边部分。]

#p2[The ordering arising from the use of the metavariables v and t in these rules enforces a left-to-right evaluation strategy for pairs.][这些规则中元变量 $v$ 与 $t$ 的使用所带来的次序，强制了序对的从左到右求值策略。]

#bi[For example, the compound term][例如，复合项]

#code((
  "{pred 4, if true then false else false}.1",
))

#bi[evaluates (only) as follows:][（只能）按如下方式求值：]

#code((
  "{pred 4, if true then false else false}.1",
  "  → {3, if true then false else false}.1",
  "  → {3, false}.1",
  "  → 3",
))

#bi[We also need to add a new clause to the definition of values, specifying that {v1,v2} is a value.][我们还需要在值的定义中增加一条：${v_1, v_2}$ 是值。]

#bi[The fact that the components of a pair value must themselves be values ensures that a pair passed as an argument to a function will be fully evaluated before the function body starts executing.][序对值的各分量本身也必须是值，这保证了作为参数传给函数的序对，会在函数体开始执行之前被完全求值。]

#bi[For example:][例如：]

#code((
  "(λx:Nat × Nat. x.2) {pred 4, pred 5}",
  "  → (λx:Nat × Nat. x.2) {3, pred 5}",
  "  → (λx:Nat × Nat. x.2) {3, 4}",
  "  → {3, 4}.2",
  "  → 4",
))

#p2[The typing rules for pairs and projections are straightforward.][序对与投影的定型规则直截了当。]

#bi[The introduction rule, T-Pair, says that ${t_1, t_2}$ has type $T_1 times T_2$ if $t_1$ has type $T_1$ and $t_2$ has type $T_2$.][引入规则 T-Pair 说明：若 $t_1$ 具有类型 $T_1$ 且 $t_2$ 具有类型 $T_2$，则 ${t_1, t_2}$ 具有类型 $T_1 times T_2$。]

#bi[Conversely, the elimination rules T-Proj1 and T-Proj2 tell us that, if $t_1$ has a product type $T_(11) times T_(12)$ (i.e., if it will evaluate to a pair), then the types of the projections from this pair are $T_(11)$ and $T_(12)$.][反之，消去规则 T-Proj1 与 T-Proj2 告诉我们：若 $t_1$ 具有积类型 $T_(11) times T_(12)$（即它将会求值成一个序对），则该序对的两个投影的类型分别是 $T_(11)$ 与 $T_(12)$。]

#sec("11.7", [Tuples], [元组])

#bi[It is easy to generalize the binary products of the previous section to n-ary products, often called tuples.][把上一节的二元积推广到 $n$ 元积很容易，后者通常称为元组。]

#bi[For example, {1,2,true} is a 3-tuple containing two numbers and a boolean.][例如，${1, 2, "true"}$ 是一个 3 元组，含两个数和一个布尔值。]

#bi[Its type is written {Nat,Nat,Bool}.][它的类型写作 ${"Nat", "Nat", "Bool"}$。]

#fig("assets/fig/fig_p150_0.png", [Figure 11-6: Tuples], [图 11-6：元组], 100)

#p2[The only cost of this generalization is that, to formalize the system, we need to invent notations for uniformly describing structures of arbitrary arity; such notations are always a bit problematic, as there is some inevitable tension between rigor and readability.][这一推广唯一的代价是：要把系统形式化，就得发明一套记号来统一描述任意元数的结构；这类记号总有点麻烦，因为严谨与可读之间总存在某种不可避免的张力。]

#bi[We write $t_i^(i in 1..n)$ for a tuple of $n$ terms, $t_1$ through $t_n$, and $T_i^(i in 1..n)$ for its type.][我们用 ${t_i^(i in 1..n)}$ 表示由 $n$ 个项 $t_1$ 到 $t_n$ 构成的元组，用 ${T_i^(i in 1..n)}$ 表示它的类型。]

#bi[Note that $n$ here is allowed to be $0$; in this case, the range $1..n$ is empty and $t_i^(i in 1..n)$ is ${}$, the empty tuple.][注意这里允许 $n$ 为 $0$；此时范围 $1..n$ 为空，${t_i^(i in 1..n)}$ 就是 ${}$，即空元组。]

#bi[Also, note the difference between a bare value like 5 and a one-element tuple like {5}: the only operation we may legally perform on the latter is projecting its first component.][另外，注意像 $5$ 这样的裸值与像 ${5}$ 这样的单元组之间的区别：对后者唯一可以合法执行的操作，就是投影出它的第一个分量。]

#p2[Figure 11-6 formalizes tuples.][图 11-6 把元组形式化。]

#bi[The definition is similar to the definition of products (Figure 11-5), except that each rule for pairing has been generalized to the n-ary case, and each pair of rules for first and second projections has become a single rule for an arbitrary projection from a tuple.][该定义与积的定义（图 11-5）类似，只是每条配对规则都推广到了 $n$ 元情形，而每一对关于第一、第二投影的规则，则合并成一条关于元组任意投影的规则。]

#bi[The only rule that deserves special comment is E-Tuple, which combines and generalizes the rules E-Pair1 and E-Pair2 from Figure 11-5.][唯一值得特别说明的规则是 E-Tuple，它合并并推广了图 11-5 中的规则 E-Pair1 与 E-Pair2。]

#bi[In English, it says that, if we have a tuple in which all the fields to the left of field j have already been reduced to values, then that field can be evaluated one step, from $t_j$ to $t'_j$.][用英文说就是：若一个元组中第 $j$ 个字段左边的所有字段都已归约成值，那么该字段可以走一步求值，从 $t_j$ 变为 $t'_j$。]

#bi[Again, the use of metavariables enforces a left-to-right evaluation strategy.][同样，元变量的使用强制了从左到右的求值策略。]

#sec("11.8", [Records], [记录])

#bi[The generalization from n-ary tuples to labeled records is equally straightforward.][从 $n$ 元组到带标签记录的推广同样直截了当。]

#bi[We simply annotate each field ti with a label li drawn from some predetermined set L.][我们只需给每个字段 $t_i$ 标注一个取自某个预定集合 $L$ 的标签 $l_i$。]

#bi[For example, {x=5} and {partno=5524,cost=30.27} are both record values; their types are {x:Nat} and {partno:Nat,cost:Float}.][例如，${x = 5}$ 与 ${"partno" = 5524, "cost" = 30.27}$ 都是记录值，它们的类型分别是 ${x : "Nat"}$ 与 ${"partno" : "Nat", "cost" : "Float"}$。]

#bi[We require that all the labels in a given record term or type be distinct.][我们要求：给定的记录项或记录类型中的所有标签互不相同。]

#p2[The rules for records are given in Figure 11-7.][记录的规则见图 11-7。]

#fig("assets/fig/fig_p151_0.png", [Figure 11-7: Records], [图 11-7：记录], 100)

#bi[The only one worth noting is E-ProjRcd, where we rely on a slightly informal convention.][唯一值得注意的是 E-ProjRcd，这里我们依赖一个略欠形式的约定。]

#bi[The rule is meant to be understood as follows: If {li=vi i∈1..n} is a record and lj is the label of its jth field, then {li=vi i∈1..n}.lj evaluates in one step to the jth value, vj.][该规则应这样理解：若 ${l_i = v_i^(i in 1..n)}$ 是一个记录，而 $l_j$ 是其第 $j$ 个字段的标签，则 ${l_i = v_i^(i in 1..n)}.l_j$ 一步求值为第 $j$ 个值 $v_j$。]

#bi[This convention (and the similar one that we used in E-ProjTuple) could be eliminated by rephrasing the rule in a more explicit form; however, the cost in terms of readability would be fairly high.][这个约定（以及我们在 E-ProjTuple 中用过的类似约定）可以通过把规则改写成更显式的形式来消除；不过，在可读性上的代价会相当高。]

#bi[#text(weight: "bold")[Exercise 11.8.1 [« 3]]: Write E-ProjRcd more explicitly, for comparison. #h(1fr) □][#text(weight: "bold")[练习 11.8.1 [« 3]]：把 E-ProjRcd 写得更显式一些，以便比较。#h(1fr) □]

#p2[Note that the same “feature symbol,” {}, appears in the list of features on the upper-left corner of the definitions of both tuples and products.][注意，同一个「特性符号」${}$ 既出现在元组定义的左上角特性列表中，也出现在积定义的同一位置。]

#bi[Indeed, we can obtain tuples as a special case of records, simply by allowing the set of labels to include both alphabetic identifiers and natural numbers.][事实上，只要允许标签集合同时包含字母标识符与自然数，我们就能把元组作为记录的特例得到。]

#bi[Then when the ith field of a record has the label i, we omit the label.][此时，若记录的某个字段的标签就是数 $i$，我们就省略该标签。]

#bi[For example, we regard {Bool,Nat,Bool} as an abbreviation for {1:Bool,2:Nat,3:Bool}.][例如，我们把 ${"Bool", "Nat", "Bool"}$ 看作 ${1 : "Bool", 2 : "Nat", 3 : "Bool"}$ 的缩写。]

#bi[(This convention actually allows us to mix named and positional fields, writing {a:Bool,Nat,c:Bool} as an abbreviation for {a:Bool,2:Nat,c:Bool}, though this is probably not very useful in practice.)][（这一约定其实允许我们把具名字段与按位置字段混用：把 ${a : "Bool", "Nat", c : "Bool"}$ 写成 ${a : "Bool", 2 : "Nat", c : "Bool"}$ 的缩写，尽管这在实践中大概没多大用。）]

#bi[In fact, many languages keep tuples and records notationally distinct for a more pragmatic reason: they are implemented differently by the compiler.][事实上，许多语言出于更实际的理由，在记法上把元组与记录区分开：编译器对它们的实现方式不同。]

#p2[Programming languages differ in their treatment of the order of record fields.][各程序设计语言对记录字段次序的处理方式各不相同。]

#bi[In many languages, the order of fields in both record values and record types has no affect on meaning—i.e., the terms {partno=5524,cost=30.27} and {cost=30.27,partno=5524} have the same meaning and the same type, which may be written either {partno:Nat,cost:Float} or {cost:Float, partno:Nat}.][在许多语言中，记录值与记录类型中字段的次序都不影响含义——也就是说，项 ${"partno" = 5524, "cost" = 30.27}$ 与 ${"cost" = 30.27, "partno" = 5524}$ 具有相同的含义和相同的类型，该类型可以写作 ${"partno" : "Nat", "cost" : "Float"}$，也可以写作 ${"cost" : "Float", "partno" : "Nat"}$。]

#bi[Our presentation chooses the other alternative: {partno=5524, cost=30.27} and {cost=30.27,partno=5524} are different record values, with types {partno:Nat,cost:Float} and {cost:Float, partno:Nat}, respectively.][我们的表述选择另一种做法：${"partno" = 5524, "cost" = 30.27}$ 与 ${"cost" = 30.27, "partno" = 5524}$ 是不同的记录值，其类型分别是 ${"partno" : "Nat", "cost" : "Float"}$ 与 ${"cost" : "Float", "partno" : "Nat"}$。]

#bi[In Chapter 15, we will adopt a more liberal view of ordering, introducing a subtype relation in which the types {partno:Nat,cost:Float} and {cost:Float,partno:Nat} are equivalent—each is a subtype of the other—so that terms of one type can be used in any context where the other type is expected.][第 15 章我们将对次序采取更开明的看法，引入一种子类型关系，其中类型 ${"partno" : "Nat", "cost" : "Float"}$ 与 ${"cost" : "Float", "partno" : "Nat"}$ 等价——互为对方的子类型——于是具有其中一个类型的项，可以用在任何期望另一个类型的上下文中。]

#bi[(In the presence of subtyping, the choice between ordered and unordered records has important effects on performance; these are discussed further in §15.6.][（在存在子类型化时，有序记录与无序记录之间的选择对性能有重要影响；§15.6 将进一步讨论。）]

#bi[Once we have decided on unordered records, though, the choice of whether to consider records as unordered from the beginning or to take the fields primitively as ordered and then give rules that allow the ordering to be ignored is purely a question of taste.][不过，一旦决定采用无序记录，那么是打一开始就把记录视为无序的，还是把字段原始地看作有序的、再给出允许忽略次序的规则，就纯粹是口味问题了。]

#bi[We adopt the latter approach here because it allows us to discuss both variants.)][我们这里采用后一种做法，因为它让我们能同时讨论两种变体。）]

#bi[#text(weight: "bold")[Exercise 11.8.2 [«««]]: In our presentation of records, the projection operation is used to extract the fields of a record one at a time.][#text(weight: "bold")[练习 11.8.2 [«««]]：在我们的记录表述中，投影操作用来一次取出记录的一个字段。]

#bi[Many high-level programming languages provide an alternative pattern matching syntax that extracts all the fields at the same time, allowing some programs to be expressed much more concisely.][许多高级程序设计语言提供了另一种模式匹配语法，可以一次取出所有字段，使某些程序能被表达得简洁得多。]

#bi[Patterns can also typically be nested, allowing parts to be extracted easily from complex nested data structures.][模式通常还可以嵌套，从而能方便地从复杂的嵌套数据结构中取出各部分。]

#p2[We can add a simple form of pattern matching to an untyped lambda calculus with records by adding a new syntactic category of patterns, plus one new case (for the pattern matching construct itself) to the syntax of terms. (See Figure 11-8.)][我们只需为模式增加一个新的语法范畴，并在项的语法中增加一个新情形（即模式匹配构造本身），就能给带记录的无类型 lambda 演算加上一种简单的模式匹配形式。（见图 11-8。）]

#fig("assets/fig/fig_p153_0.png", [Figure 11-8: (Untyped) record patterns], [图 11-8：（无类型的）记录模式], 100)

#p2[The computation rule for pattern matching generalizes the let-binding rule from Figure 11-4.][模式匹配的计算规则推广了图 11-4 中的 let 绑定规则。]

#bi[It relies on an auxiliary “matching” function that, given a pattern p and a value v, either fails (indicating that v does not match p) or else yields a substitution that maps variables appearing in p to the corresponding parts of v.][它依赖一个辅助的「匹配」函数：给定模式 $p$ 与值 $v$，它要么失败（表明 $v$ 与 $p$ 不匹配），要么给出一个替换，把 $p$ 中出现的变量映射到 $v$ 的相应部分。]

#bi[For example, match({x,y}, {5,true}) yields the substitution [x ↦ 5, y ↦ true] and match(x, {5,true}) yields [x ↦ {5,true}], while match({x}, {5,true}) fails.][例如，$"match"({x, y}, {5, "true"})$ 得到替换 $[x |-> 5, y |-> "true"]$，$"match"(x, {5, "true"})$ 得到 $[x |-> {5, "true"}]$，而 $"match"({x}, {5, "true"})$ 失败。]

#bi[E-LetV uses match to calculate an appropriate substitution for the variables in p.][E-LetV 用 match 为 $p$ 中的变量计算合适的替换。]

#p2[The match function itself is defined by a separate set of inference rules.][match 函数本身由一组单独的推理规则定义。]

#bi[The rule M-Var says that a variable pattern always succeeds, returning a substitution mapping the variable to the whole value being matched against.][规则 M-Var 说明：变量模式总是成功，返回一个把该变量映射到被匹配的整个值的替换。]

#bi[The M-Rcd rule says that, to match a record pattern {li=pi i∈1..n} against a record value {li=vi i∈1..n} (of the same length, with the same labels), we individually match each sub-pattern pi against the corresponding value vi to obtain a substitution σi, and build the final result substitution by composing all these substitutions.][规则 M-Rcd 说明：要把记录模式 ${l_i = p_i^(i in 1..n)}$ 与记录值 ${l_i = v_i^(i in 1..n)}$（长度相同、标签相同）匹配，我们逐个把每个子模式 $p_i$ 与相应的值 $v_i$ 匹配，得到替换 $sigma_i$，再把这些替换复合起来，构成最终的结果替换。]

#bi[(We require that no variable should appear more than once in a pattern, so this composition of substitutions is just their union.)][（我们要求模式中任何变量都不出现一次以上，因此这种替换的复合就是它们的并。）]

#p2[Show how to add types to this system.][说明如何给这个系统加上类型。]

#p2[#text(weight: "bold")[1.] Give typing rules for the new constructs (making any changes to the syntax you feel are necessary in the process).][#text(weight: "bold")[1.] 给出这些新构造的定型规则（过程中你认为必要的话，可以对语法作任何改动）。]

#p2[#text(weight: "bold")[2.] Sketch a proof of type preservation and progress for the whole calculus.][#text(weight: "bold")[2.] 勾勒整个演算的维型性与可进性证明。]

#bi[(You do not need to show full proofs—just the statements of the required lemmas in the correct order.) #h(1fr) □][（不必给出完整证明——只需按正确顺序陈述所需的引理。）#h(1fr) □]

#sec("11.9", [Sums], [和类型])

#bi[Many programs need to deal with heterogeneous collections of values.][许多程序需要处理异构的值集合。]

#bi[For example, a node in a binary tree can be either a leaf or an interior node with two children; similarly, a list cell can be either nil or a cons cell carrying a head and a tail, a node of an abstract syntax tree in a compiler can represent a variable, an abstraction, an application, etc.][例如，二叉树的结点要么是叶，要么是带两个子结点的内部结点；类似地，链表的单元要么是 nil，要么是携带头与尾的 cons 单元；编译器中抽象语法树的结点可以表示变量、抽象、应用等。]

#bi[The type-theoretic mechanism that supports this kind of programming is variant types.][支持这类程序设计的类型论机制是变体类型。]

#p2[Before introducing variants in full generality (in §11.10), let us consider the simpler case of binary sum types.][在（§11.10 中）完全一般地引入变体之前，我们先考虑较简单的二元和类型。]

#bi[A sum type describes a set of values drawn from exactly two given types.][和类型描述的是恰好取自两个给定类型的值所构成的集合。]

#bi[For example, suppose we are using the types][例如，假设我们用类型]

#code((
  "PhysicalAddr = {firstlast:String, addr:String};",
  "VirtualAddr  = {name:String, email:String};",
))

#bi[to represent different sorts of address-book records.][来表示不同种类的通讯录记录。]

#bi[If we want to manipulate both sorts of records uniformly (e.g., if we want to make a list containing records of both kinds), we can introduce the sum type][若想统一处理这两种记录（例如，想构造一个同时含有两类记录的链表），我们可以引入和类型]

#code((
  "Addr = PhysicalAddr + VirtualAddr;",
))

#bi[each of whose elements is either a PhysicalAddr or a VirtualAddr.][它的每个元素要么是 PhysicalAddr，要么是 VirtualAddr。]

#p2[We create elements of this type by tagging elements of the component types PhysicalAddr and VirtualAddr.][我们通过给分量类型 PhysicalAddr 与 VirtualAddr 的元素打标签，来创建这种类型的元素。]

#bi[For example, if pa is a PhysicalAddr, then inl pa is an Addr.][例如，若 $italic("pa")$ 是一个 PhysicalAddr，则 $"inl" space italic("pa")$ 是一个 Addr。]

#bi[(The names of the tags inl and inr arise from thinking of them as functions][（标签名 inl 与 inr 源于把它们看作函数]

#code((
  "inl  :  PhysicalAddr → PhysicalAddr+VirtualAddr",
  "inr  :  VirtualAddr → PhysicalAddr+VirtualAddr",
))

#bi[that “inject” elements of PhysicalAddr or VirtualAddr into the left and right components of the sum type Addr.][它们把 PhysicalAddr 或 VirtualAddr 的元素「注入」和类型 Addr 的左分量与右分量。]

#bi[Note, though, that they are not treated as functions in our presentation.)][不过请注意，在我们的表述中它们并不被当作函数。）]

#p2[In general, the elements of a type $T_1 + T_2$ consist of the elements of $T_1$, tagged with the token inl, plus the elements of $T_2$, tagged with inr.][一般而言，类型 $T_1 + T_2$ 的元素由两部分组成：带 inl 标记的 $T_1$ 的元素，以及带 inr 标记的 $T_2$ 的元素。]

#p2[To use elements of sum types, we introduce a case construct that allows us to distinguish whether a given value comes from the left or right branch of a sum.][为了使用和类型的元素，我们引入 case 构造，用来区分给定的值来自和的左分支还是右分支。]

#bi[For example, we can extract a name from an Addr like this:][例如，我们可以这样从 Addr 中提取名字：]

#code((
  "getName = λa:Addr.",
  "  case a of",
  "    inl x ⇒ x.firstlast",
  "  | inr y ⇒ y.name;",
))

#bi[When the parameter a is a PhysicalAddr tagged with inl, the case expression will take the first branch, binding the variable x to the PhysicalAddr; the body of the first branch then extracts the firstlast field from x and returns it.][当参数 $a$ 是带 inl 标签的 PhysicalAddr 时，case 表达式会走第一个分支，把变量 $x$ 绑定到该 PhysicalAddr；第一个分支的主体随即从 $x$ 中取出 firstlast 字段并返回。]

#bi[Similarly, if a is a VirtualAddr value tagged with inr, the second branch will be chosen and the name field of the VirtualAddr returned.][类似地，若 $a$ 是带 inr 标签的 VirtualAddr 值，就会选择第二个分支，返回该 VirtualAddr 的 name 字段。]

#bi[Thus, the type of the whole getName function is Addr→String.][于是，整个 getName 函数的类型是 Addr→String。]

#p2[The foregoing intuitions are formalized in Figure 11-9.][上述直观在图 11-9 中形式化。]

#fig("assets/fig/fig_p154_0.png", [Figure 11-9: Sums], [图 11-9：和类型], 100)

#bi[To the syntax of terms, we add the left and right injections and the case construct; to types, we add the sum constructor.][在项的语法中，我们加入左注入、右注入与 case 构造；在类型中，我们加入和构造器。]

#bi[For evaluation, we add two “beta-reduction” rules for the case construct—one for the case where its first subterm has been reduced to a value v0 tagged with inl, the other for a value v0 tagged with inr; in each case, we select the appropriate body and substitute v0 for the bound variable.][求值方面，我们为 case 构造增加两条「beta 归约」规则——一条针对其第一个子项已归约为带 inl 标签的值 $v_0$ 的情形，另一条针对带 inr 标签的值 $v_0$；两种情形下都选取相应的分支体，并用 $v_0$ 替换被约束的变量。]

#bi[The other evaluation rules perform evaluation in the first subterm of case and under the inl and inr tags.][其余求值规则在 case 的第一个子项中、以及在 inl 与 inr 标签之下进行求值。]

#p2[The typing rules for tagging are straightforward: to show that inl $t_1$ has a sum type $T_1 + T_2$, it suffices to show that $t_1$ belongs to the left summand, $T_1$, and similarly for inr.][打标签的定型规则直截了当：要证明 $"inl" t_1$ 具有和类型 $T_1 + T_2$，只需证明 $t_1$ 属于左边的和项 $T_1$；inr 类似。]

#bi[For the case construct, we first check that the first subterm has a sum type $T_1 + T_2$, then check that the bodies $t_1$ and $t_2$ of the two branches have the same result type T, assuming that their bound variables $x_1$ and $x_2$ have types $T_1$ and $T_2$, respectively; the result of the whole case is then T.][对 case 构造，我们先检查第一个子项具有和类型 $T_1 + T_2$，再在假定两个分支的约束变量 $x_1$ 与 $x_2$ 分别具有类型 $T_1$ 与 $T_2$ 的前提下，检查两分支的主体 $t_1$ 与 $t_2$ 具有相同的结果类型 $T$；整个 case 的结果类型就是 $T$。]

#bi[Following our conventions from previous definitions, Figure 11-9 does not state explicitly that the scopes of the variables $x_1$ and $x_2$ are the bodies $t_1$ and $t_2$ of the branches, but this fact can be read off from the way the contexts are extended in the typing rule T-Case.][按照此前定义的惯例，图 11-9 没有显式说明变量 $x_1$ 与 $x_2$ 的作用域分别是分支的主体 $t_1$ 与 $t_2$，但从定型规则 T-Case 中上下文被扩充的方式可以读出这一点。]

#bi[#text(weight: "bold")[Exercise 11.9.1 [««]]: Note the similarity between the typing rule for case and the rule for if in Figure 8-1: if can be regarded as a sort of degenerate form of case where no information is passed to the branches. Formalize this intuition by defining true, false, and if as derived forms using sums and Unit. #h(1fr) □][#text(weight: "bold")[练习 11.9.1 [««]]：注意 case 的定型规则与图 8-1 中 if 的规则之间的相似性：if 可以看作 case 的一种退化形式，其中不向分支传递任何信息。请用和类型与 Unit 把 true、false 与 if 定义为派生形式，以形式化这一直观。#h(1fr) □]

#thm("", "", "", [Sums and Uniqueness of Types], [和类型与类型的唯一性])

#bi[Most of the properties of the typing relation of pure λ→ (cf. §9.3) extend to the system with sums, but one important one fails: the Uniqueness of Types theorem (9.3.3).][纯 $lambda_arrow.r$ 的定型关系的大部分性质（参见 §9.3）都推广到了带和类型的系统，但有一条重要性质不成立：类型的唯一性定理（9.3.3）。]

#bi[The difficulty arises from the tagging constructs inl and inr.][困难来自打标签构造 inl 与 inr。]

#bi[The typing rule T-Inl, for example, says that, once we have shown that $t_1$ is an element of $T_1$, we can derive that inl $t_1$ is an element of $T_1 + T_2$ for any type $T_2$.][例如，定型规则 T-Inl 说明：一旦证明了 $t_1$ 是 $T_1$ 的元素，我们就能对任意类型 $T_2$ 推出 $"inl" t_1$ 是 $T_1 + T_2$ 的元素。]

#bi[For example, we can derive both inl 5 : Nat+Nat and inl 5 : Nat+Bool (and infinitely many other types).][例如，我们既能推出 $"inl" 5 : "Nat" + "Nat"$，也能推出 $"inl" 5 : "Nat" + "Bool"$（以及无穷多个其他类型）。]

#bi[The failure of uniqueness of types means that we cannot build a typechecking algorithm simply by “reading the rules from bottom to top,” as we have done for all the features we have seen so far.][类型唯一性的失效意味着，我们不能像此前处理所有特性那样，仅仅靠「从下往上读规则」来构造类型检查算法。]

#bi[At this point, we have various options:][此时我们有若干选择：]

#p2[#text(weight: "bold")[1.] We can complicate the typechecking algorithm so that it somehow “guesses” a value for $T_2$. Concretely, we hold $T_2$ indeterminate at this point and try to discover later what its value should have been. Such techniques will be explored in detail when we consider type reconstruction (Chapter 22).][#text(weight: "bold")[1.] 可以把类型检查算法复杂化，让它以某种方式「猜出」$T_2$ 的值。具体来说，我们在这一步先让 $T_2$ 待定，稍后再设法发现它本应是什么。这类技术将在讨论类型重构时详细探讨（第 22 章）。]

#p2[#text(weight: "bold")[2.] We can refine the language of types to allow all possible values for $T_2$ to somehow be represented uniformly. This option will be explored when we discuss subtyping (Chapter 15).][#text(weight: "bold")[2.] 可以改进类型的语言，使 $T_2$ 的所有可能取值都能以某种方式统一表示。这一选择将在讨论子类型化时探讨（第 15 章）。]

#p2[#text(weight: "bold")[3.] We can demand that the programmer provide an explicit annotation to indicate which type $T_2$ is intended.][#text(weight: "bold")[3.] 可以要求程序员提供一个显式标注，指明想要的是哪个类型 $T_2$。]

#fig("assets/fig/fig_p157_0.png", [Figure 11-10: Sums (with unique typing)], [图 11-10：和类型（具有唯一类型）], 100)

#bi[This alternative is the simplest—and it is not actually as impractical as it might at first appear, since, in full-scale language designs, these explicit annotations can often be “piggybacked” on other language constructs and so made essentially invisible (we’ll come back to this point in the following section).][这一选择最简单——而且它其实并不像初看那么不实用：在完整规模的语言设计中，这些显式标注常常可以「搭」在其他语言构造的便车上，因而变得实质上不可见（我们将在下一节回到这一点）。]

#bi[We take this option for now.][我们暂时采用这一选择。]

#p2[Figure 11-10 shows the needed extensions, relative to Figure 11-9.][图 11-10 给出了相对于图 11-9 所需的扩展。]

#bi[Instead of writing just inl t or inr t, we write inl t as T or inr t as T, where T specifies the whole sum type to which we want the injected element to belong.][我们不再只写 $"inl" t$ 或 $"inr" t$，而写 $"inl" t "as" T$ 或 $"inr" t "as" T$，其中 $T$ 指明我们希望被注入的元素所属的整个和类型。]

#bi[The typing rules T-Inl and T-Inr use the declared sum type as the type of the injection, after checking that the injected term really belongs to the appropriate branch of the sum.][定型规则 T-Inl 与 T-Inr 在检查了被注入的项确实属于和的相应分支之后，就把所声明的和类型用作注入的类型。]

#bi[(To avoid writing $T_1 + T_2$ repeatedly in the rules, the syntax rules allow any type T to appear as an annotation on an injection. The typing rules ensure that the annotation will always be a sum type, if the injection is well typed.)][（为避免在规则中反复写 $T_1 + T_2$，语法规则允许任何类型 $T$ 作为注入上的标注出现。定型规则保证：只要注入是良类型的，该标注就总会是一个和类型。）]

#bi[The syntax for type annotations is meant to suggest the ascription construct from §11.4: in effect these annotations can be viewed as syntactically required ascriptions.][类型标注的语法意在呼应 §11.4 的类型归属构造：实际上，这些标注可以看作语法上必需的归属。]

#sec("11.10", [Variants], [变体])

#p2[Binary sums generalize to labeled variants just as products generalize to labeled records.][二元和推广为带标签的变体，正如积推广为带标签的记录。]

#bi[Instead of $T_1 + T_2$, we write $⟨ l_1 : T_1, l_2 : T_2 ⟩$, where $l_1$ and $l_2$ are field labels.][我们不再写 $T_1 + T_2$，而写 $⟨ l_1 : T_1, l_2 : T_2 ⟩$，其中 $l_1$ 与 $l_2$ 是字段标签。]

#bi[Instead of $"inl" t "as" T_1 + T_2$, we write $⟨ l_1 = t ⟩$ as $⟨ l_1 : T_1, l_2 : T_2 ⟩$.][我们不再写 $"inl" t "as" T_1 + T_2$，而写 $⟨ l_1 = t ⟩ space "as" space ⟨ l_1 : T_1, l_2 : T_2 ⟩$。]

#bi[And instead of labeling the branches of the case with inl and inr, we use the same labels as the corresponding sum type.][并且，case 的各分支不再用 inl 与 inr 标记，而改用与相应和类型相同的标签。]

#bi[With these generalizations, the getAddr example from the previous section becomes:][经过这些推广，上一节的 getAddr 例子变成：]

#code((
  "Addr = <physical:PhysicalAddr, virtual:VirtualAddr>;",
  "a = <physical=pa> as Addr;",
  "  ▶ a : Addr",
  "getName = λa:Addr.",
  "  case a of",
  "    <physical=x> ⇒ x.firstlast",
  "  | <virtual=y> ⇒ y.name;",
  "  ▶ getName : Addr → String",
))

#bi[The formal definition of variants is given in Figure 11-11.][变体的形式定义见图 11-11。]

#bi[Note that, as with records in §11.8, the order of labels in a variant type is significant here.][注意，与 §11.8 中的记录一样，这里变体类型中标签的次序是有意义的。]

#fig("assets/fig/fig_p158_0.png", [Figure 11-11: Variants], [图 11-11：变体], 100)

#thm("", "", "", [Options], [选项])

#bi[One very useful idiom involving variants is optional values.][涉及变体的一个非常有用的惯用法是可选值。]

#bi[For example, an element of the type][例如，类型]

#code((
  "OptionalNat = <none:Unit, some:Nat>;",
))

#bi[is either the trivial unit value with the tag none or else a number with the tag some—in other words, the type OptionalNat is isomorphic to Nat extended with an additional distinguished value none.][的元素要么是带 none 标签的平凡值 unit，要么是带 some 标签的数——换言之，类型 OptionalNat 与「在 Nat 上再加一个特殊值 none」同构。]

#bi[For example, the type][例如，类型]

#code((
  "Table = Nat→OptionalNat;",
))

#bi[represents finite mappings from numbers to numbers: the domain of such a mapping is the set of inputs for which the result is $⟨ "some" = n ⟩$ for some $n$.][表示从数到数的有限映射：这种映射的定义域，就是那些使结果为 $⟨ "some" = n ⟩$（对某个 $n$）的输入所构成的集合。]

#bi[The empty table][空表]

#code((
  "emptyTable = λn:Nat. <none=unit> as OptionalNat;",
  "  ▶ emptyTable : Table",
))

#bi[is a constant function that returns none for every input.][是一个对每个输入都返回 none 的常函数。]

#bi[The constructor][构造器]

#code((
  "extendTable =",
  "  λt:Table. λm:Nat. λv:Nat.",
  "    λn:Nat.",
  "      if equal n m then <some=v> as OptionalNat",
  "      else t n;",
  "  ▶ extendTable : Table → Nat → Nat → Table",
))

#bi[takes a table and adds (or overwrites) an entry mapping the input m to the output $⟨ "some" = v ⟩$.][接收一个表，并添加（或覆盖）一条把输入 $m$ 映射到输出 $⟨ "some" = v ⟩$ 的条目。]

#bi[(The equal function is defined in the solution to Exercise 11.11.1 on page 510.)][（equal 函数定义在练习 11.11.1 的解答中，见第 510 页。）]

#p2[We can use the result that we get back from a Table lookup by wrapping a case around it.][我们可以通过在 Table 查找的结果外面套一个 case，来使用这个结果。]

#bi[For example, if t is our table and we want to look up its entry for 5, we might write][例如，若 $t$ 是我们的表，而我们想查找它对 $5$ 的条目，可以写]

#code((
  "x = case t(5) of",
  "      <none=u> ⇒ 999",
  "    | <some=v> ⇒ v;",
))

#bi[providing 999 as the default value of x in case t is undefined on 5.][在 $t$ 对 $5$ 无定义时，把 999 作为 $x$ 的默认值。]

#p2[Many languages provide built-in support for options.][许多语言都内建对可选值的支持。]

#bi[OCaml, for example, predefines a type constructor option, and many functions in typical OCaml programs yield options.][例如，OCaml 预定义了一个类型构造器 option，典型的 OCaml 程序中有许多函数都返回 option。]

#bi[Also, the null value in languages like C, C++, and Java is actually an option in disguise.][此外，C、C++ 与 Java 等语言中的 null 值，其实是一种伪装的 option。]

#bi[A variable of type $T$ in these languages (where $T$ is a “reference type”—i.e., something allocated in the heap) can actually contain either the special value null or else a pointer to a $T$ value.][在这些语言中，类型为 $T$ 的变量（其中 $T$ 是「引用类型」——即在堆中分配的东西）实际可以含有特殊值 null，或者含有一个指向 $T$ 值的指针。]

#bi[That is, the type of such a variable is really $"Ref"("Option"(T))$, where $"Option"(T) = ⟨ "none" : "Unit", "some" : T ⟩$.][也就是说，这种变量的类型其实是 $"Ref"("Option"(T))$，其中 $"Option"(T) = ⟨ "none" : "Unit", "some" : T ⟩$。]

#bi[Chapter 13 discusses the Ref constructor in detail.][第 13 章将详细讨论 Ref 构造器。]

#thm("", "", "", [Enumerations], [枚举类型])

#bi[Two “degenerate cases” of variant types are useful enough to deserve special mention: enumerated types and single-field variants.][变体类型有两种「退化情形」相当有用，值得特别一提：枚举类型与单字段变体。]

#bi[An enumerated type (or enumeration) is a variant type in which the field type associated with each label is Unit.][枚举类型（或称枚举）是每个标签所关联的字段类型都是 Unit 的变体类型。]

#bi[For example, a type representing the days of the working week might be defined as:][例如，表示工作周各天的一个类型可以定义为：]

#code((
  "Weekday = <monday:Unit, tuesday:Unit, wednesday:Unit,",
  "             thursday:Unit, friday:Unit>;",
))

#bi[The elements of this type are terms like $⟨ "monday" = "unit" ⟩$ as Weekday.][该类型的元素是 $⟨ "monday" = "unit" ⟩ space "as" space "Weekday"$ 这样的项。]

#bi[Indeed, since the type Unit has only unit as a member, the type Weekday is inhabited by precisely five values, corresponding one-for-one with the days of the week.][确实，由于类型 Unit 只有 unit 一个成员，类型 Weekday 恰好被五个值所居留，与一周的五个工作日一一对应。]

#bi[The case construct can be used to define computations on enumerations.][case 构造可用来在枚举上定义计算。]

#code((
  "nextBusinessDay = λw:Weekday.",
  "  case w of <monday=x>    ⇒ <tuesday=unit> as Weekday",
  "          | <tuesday=x>   ⇒ <wednesday=unit> as Weekday",
  "          | <wednesday=x> ⇒ <thursday=unit> as Weekday",
  "          | <thursday=x>  ⇒ <friday=unit> as Weekday",
  "          | <friday=x>    ⇒ <monday=unit> as Weekday;",
))

#bi[Obviously, the concrete syntax we are using here is not well tuned for making such programs easy to write or read.][显然，我们这里使用的具体语法，并不适合让这类程序易于编写或阅读。]

#bi[Some languages (beginning with Pascal) provide special syntax for declaring and using enumerations.][有些语言（从 Pascal 开始）为声明与使用枚举提供了专门语法。]

#bi[Others—such as ML, cf. page 141—make enumerations a special case of the variants.][另一些语言——例如 ML，参见第 141 页——则把枚举作为变体的特例。]

#thm("", "", "", [Single-Field Variants], [单字段变体])

#bi[The other interesting special case is variant types with just a single label l:][另一种有意思的特殊情形是只有一个标签 $l$ 的变体类型：]

#code((
  "V = <l:T>;",
))

#bi[Such a type might not seem very useful at first glance: after all, the elements of $V$ will be in one-to-one correspondence with the elements of the field type $T$, since every member of $V$ has precisely the form $⟨ l = t ⟩$ for some $t : T$.][乍看之下，这样的类型似乎没多大用：毕竟 $V$ 的元素与字段类型 $T$ 的元素一一对应，因为 $V$ 的每个成员都恰好形如 $⟨ l = t ⟩$，其中 $t : T$。]

#bi[What’s important, though, is that the usual operations on $T$ cannot be applied to elements of $V$ without first unpackaging them: a $V$ cannot be accidentally mistaken for a $T$.][然而重要的是：不先解包，就不能把 $T$ 上的通常运算用于 $V$ 的元素——$V$ 不会被误当作 $T$。]

#p2[For example, suppose we are writing a program to do financial calculations in multiple currencies.][例如，假设我们在写一个做多币种金融计算的程序。]

#bi[Such a program might include functions for converting between dollars and euros.][这样的程序可能包含在美元与欧元之间换算的函数。]

#bi[If both are represented as Floats, then these functions might look like this:][若两者都用 Float 表示，这些函数可能形如：]

#code((
  "dollars2euros = λd:Float. timesfloat d 1.1325;",
  "  ▶ dollars2euros : Float → Float",
  "euros2dollars = λe:Float. timesfloat e 0.883;",
  "  ▶ euros2dollars : Float → Float",
))

#bi[(where $"timesfloat" : "Float" -> "Float" -> "Float"$ multiplies floating-point numbers).][（其中 $"timesfloat" : "Float" -> "Float" -> "Float"$ 做浮点数乘法）。]

#bi[If we then start with a dollar amount][若我们以某个美元金额开始]

#code((
  "mybankbalance = 39.50;",
))

#bi[we can convert it to euros and then back to dollars like this:][就可以这样先换成欧元、再换回美元：]

#code((
  "euros2dollars (dollars2euros mybankbalance);",
  "  ▶ 39.49990125 : Float",
))

#bi[All this makes perfect sense.][这一切完全说得通。]

#bi[But we can just as easily perform manipulations that make no sense at all.][但我们同样可以轻易做出毫无意义的操作。]

#bi[For example, we can convert my bank balance to euros twice:][例如，我们可以把「我的银行余额」换成欧元两次：]

#code((
  "dollars2euros (dollars2euros mybankbalance);",
  "  ▶ 50.660971875 : Float",
))

#bi[Since all our amounts are represented simply as floats, there is no way that the type system can help prevent this sort of nonsense.][既然所有金额都只表示为浮点数，类型系统就无法帮助阻止这类荒唐事。]

#bi[However, if we define dollars and euros as different variant types (whose underlying representations are floats)][然而，若我们把美元与欧元定义为不同的变体类型（其底层表示都是浮点数）]

#code((
  "DollarAmount = <dollars:Float>;",
  "EuroAmount = <euros:Float>;",
))

#bi[then we can define safe versions of the conversion functions that will only accept amounts in the correct currency:][就可以定义这些换算函数的安全版本，它们只接受币种正确的金额：]

#code((
  "dollars2euros =",
  "  λd:DollarAmount.",
  "    case d of <dollars=x> ⇒",
  "      <euros = timesfloat x 1.1325> as EuroAmount;",
  "  ▶ dollars2euros : DollarAmount → EuroAmount",
  "euros2dollars =",
  "  λe:EuroAmount.",
  "    case e of <euros=x> ⇒",
  "      <dollars = timesfloat x 0.883> as DollarAmount;",
  "  ▶ euros2dollars : EuroAmount → DollarAmount",
))

#bi[Now the typechecker can track the currencies used in our calculations and remind us how to interpret the final results:][现在类型检查器可以跟踪我们计算中使用的币种，并提醒我们如何解释最终结果：]

#code((
  "mybankbalance = <dollars=39.50> as DollarAmount;",
  "euros2dollars (dollars2euros mybankbalance);",
  "  ▶ <dollars=39.49990125> as DollarAmount : DollarAmount",
))

#bi[Moreover, if we write a nonsensical double-conversion, the types will fail to match and our program will (correctly) be rejected:][此外，若我们写出荒唐的双重换算，类型将无法匹配，程序会（正确地）被拒绝：]

#code((
  "dollars2euros (dollars2euros mybankbalance);",
  "  ▶ Error: parameter type mismatch",
))

#thm("", "", "", [Variants vs. Datatypes], [变体与数据类型])

#bi[A variant type $T$ of the form $⟨ l_i : T_i^(i in 1..n) ⟩$ is roughly analogous to the ML datatype defined by:][形如 $⟨ l_i : T_i^(i in 1..n) ⟩$ 的变体类型 $T$，大致相当于由下面定义的 ML 数据类型：]

#code((
  "type T = l1 of T1",
  "       | l2 of T2",
  "       | ...",
  "       | ln of Tn",
))

#bi[But there are several differences worth noticing.][但有几处差异值得注意。]

#p2[#text(weight: "bold")[1.] One trivial but potentially confusing point is that the capitalization conventions for identifiers that we are assuming here are different from those of OCaml. In OCaml, types must begin with lowercase letters and datatype constructors (labels, in our terminology) with capital letters, so, strictly speaking, the datatype declaration above should be written like this:][#text(weight: "bold")[1.] 一个微不足道但可能造成混淆的地方是：我们这里假定的标识符大小写约定与 OCaml 不同。在 OCaml 中，类型必须以小写字母开头，而数据类型的构造器（用我们的术语说，标签）必须以大写字母开头，所以严格说来，上面的数据类型声明应当写成这样：]

#code((
  "type t = L1 of t1 | ... | Ln of tn",
))

#bi[To avoid confusion between terms t and types T, we’ll ignore OCaml’s conventions for the rest of this discussion and use ours instead.][为避免项 $t$ 与类型 $T$ 混淆，在余下的讨论中我们忽略 OCaml 的约定，改用我们自己的约定。]

#p2[#text(weight: "bold")[2.] The most interesting difference is that OCaml does not require a type annotation when a constructor $l_i$ is used to inject an element of $T_i$ into the datatype $T$: we simply write $l_i (t)$.][#text(weight: "bold")[2.] 最有趣的差异是：在 OCaml 中，用构造器 $l_i$ 把 $T_i$ 的元素注入数据类型 $T$ 时不需要类型标注——我们只写 $l_i (t)$。]

#bi[The way OCaml gets away with this (and retains unique typing) is that the datatype T must be declared before it can be used.][OCaml 之所以能这么做（同时保持类型唯一），是因为数据类型 $T$ 必须先声明才能使用。]

#bi[Moreover, the labels in T cannot be used by any other datatype declared in the same scope.][此外，$T$ 中的标签不能被同一作用域中声明的任何其他数据类型使用。]

#bi[So, when the typechecker sees $l_i (t)$, it knows that the annotation can only be $T$.][因此，当类型检查器看到 $l_i (t)$ 时，它知道标注只能是 $T$。]

#bi[In effect, the annotation is “hidden” in the label itself.][实际上，标注「藏」在标签本身之中。]

#bi[This trick eliminates a lot of silly annotations, but it does lead to a certain amount of grumbling among users, since it means that labels cannot be shared between different datatypes—at least, not within the same module.][这个技巧省掉了大量愚蠢的标注，但确实招致用户的一些抱怨，因为这意味着标签不能在不同数据类型之间共享——至少在同一模块内不行。]

#bi[In Chapter 15 we will see another way of omitting annotations that avoids this drawback.][第 15 章我们将看到另一种省略标注的方式，可避开这个缺点。]

#p2[#text(weight: "bold")[3.] Another convenient trick used by OCaml is that, when the type associated with a label in a datatype definition is just Unit, it can be omitted altogether.][#text(weight: "bold")[3.] OCaml 使用的另一个便利技巧是：当数据类型定义中某个标签关联的类型就是 Unit 时，可以干脆省略它。]

#bi[This permits enumerations to be defined by writing][这使得枚举可以这样定义]

#code((
  "type Weekday = monday | tuesday | wednesday | thursday | friday",
))

#bi[for example, rather than:][例如，而不必写成：]

#code((
  "type Weekday = monday of Unit",
  "             | tuesday of Unit",
  "             | wednesday of Unit",
  "             | thursday of Unit",
  "             | friday of Unit",
))

#bi[Similarly, the label monday all by itself (rather than monday applied to the trivial value unit) is considered to be a value of type Weekday.][同样，标签 monday 本身（而不是把 monday 应用于平凡值 unit）就被视为类型 Weekday 的一个值。]

#p2[#text(weight: "bold")[4.] Finally, OCaml datatypes actually bundle variant types together with several additional features that we will be examining, individually, in later chapters.][#text(weight: "bold")[4.] 最后，OCaml 的数据类型实际上把变体类型与另一些特性捆绑在一起，我们将在后面各章逐一考察这些特性。]

#p2[• A datatype definition may be recursive—i.e., the type being defined is allowed to appear in the body of the definition.][• 数据类型定义可以是递归的——即所定义的类型允许出现在定义体中。]

#bi[For example, in the standard definition of lists of Nats, the value tagged with cons is a pair whose second element is a NatList.][例如，在自然数表的标准定义中，带 cons 标签的值是一个序对，其第二个元素是一个 NatList。]

#code((
  "type NatList = nil",
  "              | cons of Nat * NatList",
))

#p2[• An OCaml datatype can be parameterized on a type variable, as in the general definition of the List datatype:][• OCaml 的数据类型可以在一个类型变量上参数化，如 List 数据类型的一般定义所示：]

#code((
  "type 'a List = nil",
  "             | cons of 'a * 'a List",
))

#bi[Type-theoretically, List can be viewed as a kind of function—called a type operator—that maps each choice of $'a$ to a concrete datatype … Nat to NatList, etc.][从类型论角度看，List 可以看作一种函数——称为类型算子——它把 $'a$ 的每种选择映射为一个具体的数据类型…… 把 Nat 映射为 NatList，等等。]

#bi[Type operators are the subject of Chapter 29.][类型算子是第 29 章的主题。]

#thm("", "", "", [Variants as Disjoint Unions], [变体作为不交并])

#bi[Sum and variant types are sometimes called disjoint unions.][和类型与变体类型有时称为不交并。]

#bi[The type $T_1 + T_2$ is a “union” of $T_1$ and $T_2$ in the sense that its elements include all the elements from $T_1$ and $T_2$.][类型 $T_1 + T_2$ 是 $T_1$ 与 $T_2$ 的「并」，因为它的元素包含来自 $T_1$ 与 $T_2$ 的全部元素。]

#bi[This union is disjoint because the sets of elements of $T_1$ or $T_2$ are tagged with inl or inr, respectively, before they are combined, so that it is always clear whether a given element of the union comes from $T_1$ or $T_2$.][这个并是不交的：来自 $T_1$ 或 $T_2$ 的元素集合在合并之前，分别被贴上 inl 或 inr 标签，因此总能看清并中的某个元素来自 $T_1$ 还是 $T_2$。]

#bi[The phrase union type is also used to refer to untagged (non-disjoint) union types, described in §15.7.][「联合类型」一词也用来指 §15.7 中描述的无标签（非不交）联合类型。]

#thm("", "", "", [Type Dynamic], [动态类型])

#bi[Even in statically typed languages, there is often the need to deal with data whose type cannot be determined at compile time.][即使在静态类型语言中，也常常需要处理类型无法在编译时确定的数据。]

#bi[This occurs in particular when the lifetime of the data spans multiple machines or many runs of the compiler—when, for example, the data is stored in an external file system or database, or communicated across a network.][这种情形尤其出现在数据的生存期跨越多台机器或多次编译器运行时——例如数据存放在外部文件系统或数据库中，或通过网络传输。]

#bi[To handle such situations safely, many languages offer facilities for inspecting the types of values at run time.][为了安全地处理这类情形，许多语言提供了在运行时检查值类型的设施。]

#p2[One attractive way of accomplishing this is to add a type Dynamic whose values are pairs of a value v and a type tag T where v has type T.][一种有吸引力的做法是增加一个类型 Dynamic，其值是值 $v$ 与类型标签 $T$ 构成的序对，其中 $v$ 具有类型 $T$。]

#bi[Instances of Dynamic are built with an explicit tagging construct and inspected with a type safe typecase construct.][Dynamic 的实例用显式的打标签构造建立，并用类型安全的 typecase 构造来检查。]

#bi[In effect, Dynamic can be thought of as an infinite disjoint union, whose labels are types.][实际上，Dynamic 可以看作一个无限的不交并，其标签就是类型。]

#bi[See Gordon (circa 1980), Mycroft (1983), Abadi, Cardelli, Pierce, and Plotkin (1991b), Leroy and Mauny (1991), Abadi, Cardelli, Pierce, and Rémy (1995), and Henglein (1994).][参见 Gordon（约 1980）、Mycroft（1983）、Abadi、Cardelli、Pierce 与 Plotkin（1991b）、Leroy 与 Mauny（1991）、Abadi、Cardelli、Pierce 与 Rémy（1995）以及 Henglein（1994）。]

#sec("11.11", [General Recursion], [一般递归])

#bi[Another facility found in most programming languages is the ability to define recursive functions.][大多数程序设计语言还提供另一项设施：定义递归函数的能力。]

#bi[We have seen (Chapter 5, p. 65) that, in the untyped lambda-calculus, such functions can be defined with the aid of the fix combinator.][我们已看到（第 5 章，第 65 页），在无类型 lambda 演算中，这类函数可以借助 fix 组合子来定义。]

#p2[Recursive functions can be defined in a typed setting in a similar way.][在有类型的框架中，也可以用类似方式定义递归函数。]

#bi[For example, here is a function iseven that returns true when called with an even argument and false otherwise:][例如，下面是一个函数 iseven：以偶数参数调用时返回 true，否则返回 false：]

#code((
  "ff = λie:Nat→Bool.",
  "       λx:Nat.",
  "         if iszero x then true",
  "         else if iszero (pred x) then false",
  "         else ie (pred (pred x));",
  "  ▶ ff : (Nat→Bool) → Nat → Bool",
  "iseven = fix ff;",
  "  ▶ iseven : Nat → Bool",
  "iseven 7;",
  "  ▶ false : Bool",
))

#p2[The intuition is that the higher-order function ff passed to fix is a generator for the iseven function:][直观上，传给 fix 的高阶函数 ff 是 iseven 函数的一个生成器：]

#bi[if ff is applied to a function ie that approximates the desired behavior of iseven up to some number n (that is, a function that returns correct results on inputs less than or equal to n), then it returns a better approximation to iseven—a function that returns correct results for inputs up to n + 2.][若把 ff 应用于某个函数 ie——它在某个数 $n$ 以内近似 iseven 的期望行为（即对小于等于 $n$ 的输入返回正确结果）——那么它返回 iseven 的一个更好的近似：一个对直到 $n + 2$ 的输入都返回正确结果的函数。]

#bi[Applying fix to this generator returns its fixed point—a function that gives the desired behavior for all inputs n.][把这个生成器应用于 fix，就得到它的不动点——一个对所有输入 $n$ 都给出期望行为的函数。]

#p2[However, there is one important difference from the untyped setting: fix itself cannot be defined in the simply typed lambda-calculus.][然而，与无类型情形有一个重要差别：fix 本身无法在简单类型 lambda 演算中定义。]

#bi[Indeed, we will see in Chapter 12 that no expression that can lead to non-terminating computations can be typed using only simple types.][事实上，我们将在第 12 章看到，任何可能导致不停机计算的表达式，都无法只用简单类型来定型。]

#bi[So, instead of defining fix as a term in the language, we simply add it as a new primitive, with evaluation rules mimicking the behavior of the untyped fix combinator and a typing rule that captures its intended uses.][因此，我们干脆把 fix 作为一个新的基本构造加入语言，而不把它定义为语言中的项；其求值规则模仿无类型 fix 组合子的行为，另有一条定型规则刻画它的预期用途。]

#bi[These rules are written out in Figure 11-12. (The letrec abbreviation will be discussed below.)][这些规则写于图 11-12。（letrec 缩写将在下面讨论。）]

#fig("assets/fig/fig_p166_0.png", [Figure 11-12: General recursion], [图 11-12：一般递归], 100)

#p2[The simply typed lambda-calculus with numbers and fix has long been a favorite experimental subject for programming language researchers, since it is the simplest language in which a range of subtle semantic phenomena such as full abstraction (Plotkin, 1977, Hyland and Ong, 2000, Abramsky, Jagadeesan, and Malacaria, 2000) arise.][带数值与 fix 的简单类型 lambda 演算，长期以来是程序设计语言研究者钟爱的实验对象，因为它是最简单的、能出现完全抽象（full abstraction，Plotkin，1977；Hyland 与 Ong，2000；Abramsky、Jagadeesan 与 Malacaria，2000）等一系列微妙语义现象的语言。]

#bi[It is often called PCF.][它常被称为 PCF。]

#bi[#text(weight: "bold")[Exercise 11.11.1 [««]]: Define equal, plus, times, and factorial using fix. #h(1fr) □][#text(weight: "bold")[练习 11.11.1 [««]]：用 fix 定义 equal、plus、times 与 factorial。#h(1fr) □]

#p2[The fix construct is typically used to build functions (as fixed points of functions from functions to functions), but it is worth noticing that the type $T$ in rule T-Fix is not restricted to function types.][fix 构造通常用于构造函数（作为从函数到函数的函数的不动点），但值得注意的是，规则 T-Fix 中的类型 $T$ 并不限于函数类型。]

#bi[This extra power is sometimes handy.][这种额外的能力有时很方便。]

#bi[For example, it allows us to define a record of mutually recursive functions as the fixed point of a function on records (of functions).][例如，它允许我们把一组互递归的函数构成的记录，定义为（函数）记录上的函数的不动点。]

#bi[The following implementation of iseven uses an auxiliary function isodd; the two functions are defined as fields of a record, where the definition of this record is abstracted on a record ieio whose components are used to make recursive calls from the bodies of the iseven and isodd fields.][下面这个 iseven 的实现使用辅助函数 isodd；这两个函数被定义为某个记录的两个字段，而该记录的定义又以一个记录 ieio 为抽象参数，其分量用于在 iseven 与 isodd 字段的主体中进行递归调用。]

#code((
  "ff = λieio:{iseven:Nat→Bool, isodd:Nat→Bool}.",
  "       {iseven = λx:Nat.",
  "                  if iszero x then true",
  "                  else ieio.isodd (pred x),",
  "        isodd  = λx:Nat.",
  "                  if iszero x then false",
  "                  else ieio.iseven (pred x)};",
  "  ▶ ff : {iseven:Nat→Bool, isodd:Nat→Bool} →",
  "         {iseven:Nat→Bool, isodd:Nat→Bool}",
))

#bi[Forming the fixed point of the function ff gives us a record of two functions][对函数 ff 取不动点，就得到一个由两个函数构成的记录]

#code((
  "r = fix ff;",
  "  ▶ r : {iseven:Nat→Bool, isodd:Nat→Bool}",
))

#bi[and projecting the first of these gives us the iseven function itself:][投影出其中第一个，就得到 iseven 函数本身：]

#code((
  "iseven = r.iseven;",
  "  ▶ iseven : Nat → Bool",
  "iseven 7;",
  "  ▶ false : Bool",
))

#p2[The ability to form the fixed point of a function of type $T -> T$ for any $T$ has some surprising consequences.][对任意 $T$，都能构造类型 $T -> T$ 的函数的不动点，这带来一些出人意料的后果。]

#bi[In particular, it implies that every type is inhabited by some term.][特别地，它意味着每个类型都被某个项所居留。]

#bi[To see this, observe that, for every type $T$, we can define a function $"diverge"_T$ as follows:][要看清这一点，注意对每个类型 $T$，我们都可以如下定义一个函数 $"diverge"_T$：]

#code((
  "divergeT = λ_:Unit. fix (λx:T.x);",
  "  ▶ divergeT : Unit → T",
))

#bi[Whenever divergeT is applied to a unit argument, we get a non-terminating evaluation sequence in which E-FixBeta is applied over and over, always yielding the same term.][每当把 $"diverge"_T$ 应用于 unit 参数，我们就得到一个不停机的求值序列，其中 E-FixBeta 被反复应用，每次都得到同一个项。]

#bi[That is, for every type $T$, the term $"diverge"_T space "unit"$ is an undefined element of $T$.][也就是说，对每个类型 $T$，项 $"diverge"_T space "unit"$ 都是 $T$ 的一个未定义元素。]

#p2[One final refinement that we may consider is introducing more convenient concrete syntax for the common case where what we want to do is to bind a variable to the result of a recursive definition.][我们可以考虑的最后一个改进，是为一种常见情形引入更方便的具体语法：把变量绑定到递归定义的结果上。]

#bi[In most high-level languages, the first definition of iseven above would be written something like this:][在大多数高级语言中，上面第一个 iseven 定义会写成类似这样：]

#code((
  "letrec iseven : Nat→Bool =",
  "  λx:Nat.",
  "    if iszero x then true",
  "    else if iszero (pred x) then false",
  "    else iseven (pred (pred x))",
  "in",
  "iseven 7;",
  "  ▶ false : Bool",
))

#bi[The recursive binding construct letrec is easily defined as a derived form:][递归绑定构造 letrec 很容易定义为派生形式：]

#rule-box(
  conclusion: (([$"letrec" x : T_1 = t_1 "in" t_2 quad = quad "let" x = "fix" (lambda x : T_1 . t_1) "in" t_2$],),),
)

#bi[#text(weight: "bold")[Exercise 11.11.2 [«]]: Rewrite your definitions of plus, times, and factorial from Exercise 11.11.1 using letrec instead of fix. #h(1fr) □][#text(weight: "bold")[练习 11.11.2 [«]]：把练习 11.11.1 中 plus、times 与 factorial 的定义改用 letrec 而非 fix 重写。#h(1fr) □]

#p2[Further information on fixed point operators can be found in Klop (1980) and Winskel (1993).][关于不动点算子的进一步资料，可参见 Klop（1980）与 Winskel（1993）。]

#sec("11.12", [Lists], [表])

#bi[The typing features we have seen can be classified into base types like Bool and Unit, and type constructors like $arrow$ and $times$ that build new types from old ones.][我们见过的定型特性可以分为两类：像 Bool 与 Unit 这样的基类型，以及像 $arrow$ 与 $times$ 这样由旧类型构造新类型的类型构造器。]

#bi[Another useful type constructor is List.][另一个有用的类型构造器是 List。]

#bi[For every type $T$, the type $"List" T$ describes finite-length lists whose elements are drawn from $T$.][对每个类型 $T$，类型 $"List" T$ 描述元素取自 $T$ 的有限长表。]

#p2[Figure 11-13 summarizes the syntax, semantics, and typing rules for lists.][图 11-13 汇总了表的语法、语义与定型规则。]

#bi[Except for syntactic differences ($"List" T$ instead of $T$ list, etc.) and the explicit type annotations on all the syntactic forms in our presentation, these lists are essentially identical to those found in ML and other functional languages.][除了语法上的差异（用 $"List" T$ 而非 $T$ list 等），以及我们表述中所有语法形式上的显式类型标注之外，这些表与 ML 及其他函数式语言中的表本质上相同。]

#bi[The empty list (with elements of type $T$) is written $"nil"[T]$.][空表（元素类型为 $T$）写作 $"nil"[T]$。]

#bi[The list formed by adding a new element $t_1$ (of type $T$) to the front of a list $t_2$ is written $"cons"[T] space t_1 space t_2$.][把新元素 $t_1$（类型为 $T$）加到表 $t_2$ 的前面所形成的表，写作 $"cons"[T] space t_1 space t_2$。]

#bi[The head and tail of a list $t$ are written $"head"[T] space t$ and $"tail"[T] space t$.][表 $t$ 的头与尾分别写作 $"head"[T] space t$ 与 $"tail"[T] space t$。]

#bi[The boolean predicate $"isnil"[T] space t$ yields true iff $t$ is empty.][布尔谓词 $"isnil"[T] space t$ 当且仅当 $t$ 为空时得到 true。]

#fig("assets/fig/fig_p169_0.png", [Figure 11-13: Lists], [图 11-13：表], 100)

#bi[#text(weight: "bold")[Exercise 11.12.1 [«««]]: Verify that the progress and preservation theorems hold for the simply typed lambda-calculus with booleans and lists. #h(1fr) □][#text(weight: "bold")[练习 11.12.1 [«««]]：验证带布尔值与表的简单类型 lambda 演算满足可进性定理与维型性定理。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 11.12.2 [««]]: The presentation of lists here includes many type annotations that are not really needed, in the sense that the typing rules can easily derive the annotations from context. Can all the type annotations be deleted? #h(1fr) □][#text(weight: "bold")[练习 11.12.2 [««]]：这里的表的表述包含许多其实并不需要的类型标注，因为定型规则很容易从上下文推出这些标注。可以把所有类型标注都删去吗？#h(1fr) □]
