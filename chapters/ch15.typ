#import "../template.typ": *

#chapter("15", [Subtyping], [子类型化])

#bi[We have spent the last several chapters studying the typing behavior of a variety of language features within the framework of the simply typed lambda-calculus.][过去几章里，我们在简单类型 lambda 演算的框架内，研究了一系列语言特性的定型行为。]

#bi[This chapter addresses a more fundamental extension: subtyping (sometimes called subtype polymorphism).][本章讨论一项更根本的扩展：子类型化（有时称为子类型多态）。]

#bi[Unlike the features we have studied up to now, which could be formulated more or less orthogonally to each other, subtyping is a cross-cutting extension, interacting with most other language features in non-trivial ways.][与迄今研究过的那些大体上可以彼此正交地表述的特性不同，子类型化是一种横切性的扩展，会以非平凡的方式与大多数其他语言特性交互。]

#p2[Subtyping is characteristically found in object-oriented languages and is often considered an essential feature of the object-oriented style.][子类型化典型地出现在面向对象语言中，常被视为面向对象风格的本质特征。]

#bi[We will explore this connection in detail in Chapter 18; for now, though, we present subtyping in a more economical setting with just functions and records, where most of the interesting issues already appear.][第 18 章将详细探讨这一联系；不过眼下我们先把子类型化放在只含函数与记录的更精简的环境中介绍，其中大部分有意思的问题已经出现。]

#bi[§15.5 discusses the combination of subtyping with some of the other features we have seen in previous chapters.][§15.5 讨论子类型化与前几章见过的某些其他特性的组合。]

#bi[In the final section (15.6) we consider a more refined semantics for subtyping, in which the use of subtyping corresponds to the insertion of run-time coercions.][最后一节（15.6）考虑一种更精细的子类型化语义，其中子类型化的使用对应于插入运行时的强制转换。]

#sec("15.1", [Subsumption], [包含规则])

#p2[Without subtyping, the rules of the simply typed lambda-calculus can be annoyingly rigid.][没有子类型化时，简单类型 lambda 演算的规则会僵硬得令人恼火。]

#bi[The type system’s insistence that argument types exactly match the domain types of functions will lead the typechecker to reject many programs that, to the programmer, seem obviously well-behaved.][类型系统坚持实参类型必须与函数的定义域类型完全一致，这会让类型检查器拒绝许多在程序员看来显然行为良好的程序。]

#bi[For example, recall the typing rule for function application:][例如，回忆函数应用的定型规则：]

#rule-box(
  label: "T-App",
  premises: (([$Gamma tack t_1 : T_(11) -> T_(12)$], [$Gamma tack t_2 : T_(11)$]),),
  conclusion: ([$Gamma tack t_1 space t_2 : T_(12)$],),
)

#bi[According to this rule, the well-behaved term][按照这条规则，行为良好的项]

#rule-box(
  conclusion: ([$(lambda r : {x:"Nat"} . r.x) space {x = 0, y = 1}$],),
)

#bi[is not typable, since the type of the argument is ${x:"Nat", y:"Nat"}$, whereas the function accepts ${x:"Nat"}$.][是不可定型的，因为实参的类型是 ${x:"Nat", y:"Nat"}$，而函数接受的却是 ${x:"Nat"}$。]

#bi[But, clearly, the function just requires that its argument is a record with a field $x$; it doesn’t care what other fields the argument may or may not have.][但很明显，这个函数只要求实参是一个含有字段 $x$ 的记录；至于实参是否还有其他字段，它并不关心。]

#bi[Moreover, we can see this from the type of the function—we don’t need to look at its body to verify that it doesn’t use any fields besides $x$.][而且，从函数的类型就能看出这一点——我们不必查看函数体来验证它除了 $x$ 之外没有使用别的字段。]

#bi[It is always safe to pass an argument of type ${x:"Nat", y:"Nat"}$ to a function that expects type ${x:"Nat"}$.][把一个类型为 ${x:"Nat", y:"Nat"}$ 的实参传给期望 ${x:"Nat"}$ 的函数，总是安全的。]

#p2[The goal of subtyping is to refine the typing rules so that they can accept terms like the one above.][子类型化的目标就是细化定型规则，使它们能够接受像上面那样的项。]

#bi[We accomplish this by formalizing the intuition that some types are more informative than others: we say that $S$ is a subtype of $T$, written $S <: T$, to mean that any term of type $S$ can safely be used in a context where a term of type $T$ is expected.][我们通过形式化「某些类型比其他类型提供更多信息」这一直觉来做到这一点：称 $S$ 是 $T$ 的子类型，写作 $S <: T$，意思是任何类型为 $S$ 的项都可以安全地用在期望类型为 $T$ 的项的上下文中。]

#bi[This view of subtyping is often called the principle of safe substitution.][这种子类型化观点常被称为安全替换原则。]

#p2[A simpler intuition is to read $S <: T$ as “every value described by $S$ is also described by $T$,” that is, “the elements of $S$ are a subset of the elements of $T$.”][一个更简单的直觉是把 $S <: T$ 读作「$S$ 所描述的每个值也由 $T$ 描述」，也就是说，「$S$ 的元素是 $T$ 的元素的子集」。]

#bi[We shall see in §15.6 that other, more refined, interpretations of subtyping are sometimes useful, but this subset semantics suffices for most purposes.][§15.6 会看到，有时其他更精细的子类型化解释也有用，但对大多数目的而言，这种子集语义已经足够。]

#p2[The bridge between the typing relation and this subtype relation is provided by adding a new typing rule—the so-called rule of subsumption:][定型关系与这个子类型关系之间的桥梁，由新增的一条定型规则提供——即所谓的包含规则：]

#rule-box(
  label: "T-Sub",
  premises: (([$Gamma tack t : S$], [$S <: T$]),),
  conclusion: ([$Gamma tack t : T$],),
)

#bi[This rule tells us that, if $S <: T$, then every element $t$ of $S$ is also an element of $T$.][这条规则告诉我们：若 $S <: T$，则 $S$ 的每个元素 $t$ 也是 $T$ 的元素。]

#bi[For example, if we define the subtype relation so that ${x:"Nat", y:"Nat"} <: {x:"Nat"}$, then we can use rule T-Sub to derive $tack {x = 0, y = 1} : {x:"Nat"}$, which is what we need to make our motivating example typecheck.][例如，若我们把子类型关系定义为 ${x:"Nat", y:"Nat"} <: {x:"Nat"}$，就可以用规则 T-Sub 导出 $tack {x = 0, y = 1} : {x:"Nat"}$，这正是让开头的例子通过类型检查所需要的东西。]

#sec("15.2", [The Subtype Relation], [子类型关系])

#p2[The subtype relation is formalized as a collection of inference rules for deriving statements of the form $S <: T$, pronounced “$S$ is a subtype of $T$” (or “$T$ is a supertype of $S$”).][子类型关系被形式化为一组推理规则，用来导出形如 $S <: T$ 的陈述，读作「$S$ 是 $T$ 的子类型」（或「$T$ 是 $S$ 的超类型」）。]

#bi[We consider each form of type (function types, record types, etc.) separately; for each one, we introduce one or more rules formalizing situations when it is safe to allow elements of one type of this form to be used where another is expected.][我们分别考虑每一种类型形式（函数类型、记录类型等）；对每一种形式，引入一条或多条规则，把「允许该形式的某个类型的元素用在他处期望的另一个类型的位置上」这类情形形式化。]

#p2[Before we get to the rules for particular type constructors, we make two general stipulations: first, that subtyping should be reflexive,][在给出具体类型构造器的规则之前，先作两条一般性规定：第一，子类型化应当是自反的，]

#rule-box(
  conclusion: ([$S <: S$],),
)

#bi[and second, that it should be transitive:][第二，它应当是传递的：]

#rule-box(
  label: "S-Trans",
  premises: (([$S <: U$], [$U <: T$]),),
  conclusion: ([$S <: T$],),
)

#bi[These rules follow directly from the intuition of safe substitution.][这两条规则直接来自安全替换的直觉。]

#p2[Now, for record types, we have already seen that we want to consider the type $S = {k_1 : S_1 ..., k_m : S_m}$ to be a subtype of $T = {l_1 : T_1 ..., l_n : T_n}$ if $T$ has fewer fields than $S$.][现在看记录类型。前面已经看到，若 $T$ 的字段比 $S$ 少，我们希望把类型 $S = {k_1 : S_1 ..., k_m : S_m}$ 看作 $T = {l_1 : T_1 ..., l_n : T_n}$ 的子类型。]

#bi[In particular, it is safe to “forget” some fields at the end of a record type.][特别是，可以安全地「遗忘」记录类型末尾的一些字段。]

#bi[The so-called width subtyping rule captures this intuition:][所谓的宽度子类型化规则捕捉了这一直觉：]

#rule-box(
  conclusion: ([${l_i : T_i}^(i in 1..n+k) <: {l_i : T_i}^(i in 1..n)$ #h(2em) $"S-RcdWidth"$],),
)

#p2[It may seem surprising that the “smaller” type—the subtype—is the one with more fields.][「更小」的类型——子类型——反而是字段更多的那个，这也许显得令人意外。]

#bi[The easiest way to understand this is to adopt a more liberal view of record types than we did in §11.8, regarding a record type ${x:"Nat"}$ as describing “the set of all records with at least a field $x$ of type $"Nat"$.”][理解这一点最容易的办法，是对记录类型采取比 §11.8 更宽松的看法：把记录类型 ${x:"Nat"}$ 理解为描述「所有至少含有一个类型为 $"Nat"$ 的字段 $x$ 的记录的集合」。]

#bi[Values like ${x = 3}$ and ${x = 5}$ are elements of this type, and so are values like ${x = 3, y = 100}$ and ${x = 3, a = "true", b = "true"}$.][像 ${x = 3}$ 与 ${x = 5}$ 这样的值是该类型的元素，像 ${x = 3, y = 100}$ 与 ${x = 3, a = "true", b = "true"}$ 这样的值也是。]

#bi[Similarly, the record type ${x:"Nat", y:"Nat"}$ describes records with at least the fields $x$ and $y$, both of type $"Nat"$.][同样，记录类型 ${x:"Nat", y:"Nat"}$ 描述至少含有字段 $x$ 与 $y$、且二者类型均为 $"Nat"$ 的记录。]

#bi[Values like ${x = 3, y = 100}$ and ${x = 3, y = 100, z = "true"}$ are members of this type, but ${x = 3}$ is not, and neither is ${x = 3, a = "true", b = "true"}$.][像 ${x = 3, y = 100}$ 与 ${x = 3, y = 100, z = "true"}$ 这样的值属于该类型，但 ${x = 3}$ 不属于，${x = 3, a = "true", b = "true"}$ 也不属于。]

#bi[Thus, the set of values belonging to the second type is a proper subset of the set belonging to the first type.][因此，属于第二个类型的值集合是第一个类型的值集合的真子集。]

#bi[A longer record constitutes a more demanding—i.e., more informative—specification, and so describes a smaller set of values.][更长的记录构成更苛刻——也就是提供更多信息——的规格说明，因而描述的值集合更小。]

#p2[The width subtyping rule applies only to record types where the common fields are identical.][宽度子类型化规则只适用于公共字段完全相同的记录类型。]

#bi[It is also safe to allow the types of individual fields to vary, as long as the types of each corresponding field in the two records are in the subtype relation.][允许各个字段的类型变化也是安全的，只要两个记录中每一对对应字段的类型都处于子类型关系中。]

#bi[The depth subtyping rule expresses this intuition:][深度子类型化规则表达了这一直觉：]

#rule-box(
  premises: (([$"for each" i quad S_i <: T_i$],),),
  conclusion: ([${l_i : S_i}^(i in 1..n) <: {l_i : T_i}^(i in 1..n)$ #h(2em) $"S-RcdDepth"$],),
)

#p2[The following subtyping derivation uses S-RcdWidth and S-RcdDepth together to show that the nested record type ${x:{a:"Nat", b:"Nat"}, y:{m:"Nat"}}$ is a subtype of ${x:{a:"Nat"}, y:{}}$:][下面的子类型化推导同时使用 S-RcdWidth 与 S-RcdDepth，说明嵌套记录类型 ${x:{a:"Nat", b:"Nat"}, y:{m:"Nat"}}$ 是 ${x:{a:"Nat"}, y:{}}$ 的子类型：]

#rule-box(
  premises: (
    ([${a:"Nat", b:"Nat"} <: {a:"Nat"}$ #h(2pt) $"S-RcdWidth"$], [${m:"Nat"} <: {}$ #h(2pt) $"S-RcdWidth"$]),
  ),
  conclusion: ([${x:{a:"Nat", b:"Nat"}, y:{m:"Nat"}} <: {x:{a:"Nat"}, y:{}}$ #h(2em) $"S-RcdDepth"$],),
)

#bi[If we want to use S-RcdDepth to refine the type of just a single record field (instead of refining every field, as we did in the example above), we can use S-Refl to obtain trivial subtyping derivations for the other fields.][如果我们只想用 S-RcdDepth 细化单个记录字段的类型（而不是像上面的例子那样细化每个字段），可以用 S-Refl 为其余字段得到平凡的子类型化推导。]

#rule-box(
  premises: (
    ([${a:"Nat", b:"Nat"} <: {a:"Nat"}$ #h(2pt) $"S-RcdWidth"$], [${m:"Nat"} <: {m:"Nat"}$ #h(2pt) $"S-Refl"$]),
  ),
  conclusion: ([${x:{a:"Nat", b:"Nat"}, y:{m:"Nat"}} <: {x:{a:"Nat"}, y:{m:"Nat"}}$ #h(2em) $"S-RcdDepth"$],),
)

#bi[We can also use the transitivity rule, S-Trans, to combine width and depth subtyping.][我们还可以用传递性规则 S-Trans 把宽度子类型化与深度子类型化结合起来。]

#bi[For example, we can obtain a supertype by promoting the type of one field while dropping another:][例如，可以通过提升一个字段的类型、同时丢弃另一个字段来得到一个超类型：]

#rule-box(
  label: "S-Trans",
  premises: (
    ([${a:"Nat", b:"Nat"} <: {a:"Nat"}$ #h(2pt) $"S-RcdWidth"$],),
    ([${x:{a:"Nat", b:"Nat"}} <: {x:{a:"Nat"}}$ #h(2pt) $"S-RcdDepth"$],),
    ([${x:{a:"Nat", b:"Nat"}, y:{m:"Nat"}} <: {x:{a:"Nat", b:"Nat"}}$ #h(2pt) $"S-RcdWidth"$],),
  ),
  conclusion: ([${x:{a:"Nat", b:"Nat"}, y:{m:"Nat"}} <: {x:{a:"Nat"}}$],),
)

#p2[Our final record subtyping rule arises from the observation that the order of fields in a record does not make any difference to how we can safely use it, since the only thing that we can do with records once we’ve built them—i.e., projecting their fields—is insensitive to the order of fields.][最后一条记录子类型化规则来自这样的观察：记录中字段的次序对我们能如何安全地使用它毫无影响，因为记录一旦构造出来，我们唯一能对它做的事——投影其字段——对字段次序并不敏感。]

#rule-box(
  label: "S-RcdPerm",
  premises: (([${k_j : S_j}^(j in 1..n)$ is a permutation of ${l_i : T_i}^(i in 1..n)$],),),
  conclusion: ([${k_j : S_j}^(j in 1..n) <: {l_i : T_i}^(i in 1..n)$],),
)

#bi[For example, S-RcdPerm tells us that ${c:"Top", b:"Bool", a:"Nat"}$ is a subtype of ${a:"Nat", b:"Bool", c:"Top"}$, and vice versa.][例如，S-RcdPerm 告诉我们 ${c:"Top", b:"Bool", a:"Nat"}$ 是 ${a:"Nat", b:"Bool", c:"Top"}$ 的子类型，反之亦然。]

#bi[(This implies that the subtype relation will not be anti-symmetric.)][（这意味着子类型关系不是反对称的。）]

#p2[S-RcdPerm can be used in combination with S-RcdWidth and S-Trans to drop fields from anywhere in a record type, not just at the end.][S-RcdPerm 可以与 S-RcdWidth、S-Trans 组合使用，从记录类型的任意位置（而不只是末尾）丢弃字段。]

#bi[#text(weight: "bold")[Exercise 15.2.1 [«]]: Draw a derivation showing that ${x:"Nat", y:"Nat", z:"Nat"}$ is a subtype of ${y:"Nat"}$. #h(1fr) □][#text(weight: "bold")[练习 15.2.1 [«]]：画出推导，说明 ${x:"Nat", y:"Nat", z:"Nat"}$ 是 ${y:"Nat"}$ 的子类型。#h(1fr) □]

#p2[S-RcdWidth, S-RcdDepth, and S-RcdPerm each embody a different sort of flexibility in the use of records.][S-RcdWidth、S-RcdDepth 与 S-RcdPerm 各自体现了使用记录时的一种不同灵活性。]

#bi[For purposes of discussion, it is useful to present them as three separate rules.][为了讨论方便，把它们作为三条独立的规则给出是有益的。]

#bi[In particular, there are languages that allow some of them but not others; for example, most variants of Abadi and Cardelli’s object calculus (1996) omit width subtyping.][特别是，有些语言只允许其中某些而不允许另一些；例如，Abadi 与 Cardelli 的对象演算（1996）的大多数变体都省略了宽度子类型化。]

#bi[However, for purposes of implementation it is more convenient to combine them into a single macrorule that does all three things at once.][不过，就实现而言，把它们合并成一条同时完成这三件事的宏规则会更方便。]

#bi[This rule is discussed in the next chapter (cf. page 211).][这条规则将在下一章讨论（参见第 211 页）。]

#p2[Since we are working in a higher-order language, where not only numbers and records but also functions can be passed as arguments to other functions, we must also give a subtyping rule for function types—i.e., we must specify under what circumstances it is safe to use a function of one type in a context where a different function type is expected.][由于我们工作的语言是高阶的——不仅数值与记录，连函数也可以作为实参传给其他函数——我们还必须为函数类型给出子类型化规则，即必须规定：在什么情况下，把一个具有某种类型的函数用在期望另一种函数类型的上下文中是安全的。]

#rule-box(
  label: "S-Arrow",
  premises: (([$T_1 <: S_1$], [$S_2 <: T_2$]),),
  conclusion: ([$S_1 -> S_2 <: T_1 -> T_2$],),
)

#bi[Notice that the sense of the subtype relation is reversed (contravariant) for the argument types in the left-hand premise, while it runs in the same direction (covariant) for the result types as for the function types themselves.][注意：左边前提中参数类型的子类型关系方向是反的（逆变），而结果类型的方向与函数类型本身的方向一致（协变）。]

#bi[The intuition is that, if we have a function $f$ of type $S_1 -> S_2$, then we know that $f$ accepts elements of type $S_1$; clearly, $f$ will also accept elements of any subtype $T_1$ of $S_1$.][直觉是：若有一个类型为 $S_1 -> S_2$ 的函数 $f$，则我们知道 $f$ 接受类型 $S_1$ 的元素；显然，$f$ 也会接受 $S_1$ 的任何子类型 $T_1$ 的元素。]

#bi[The type of $f$ also tells us that it returns elements of type $S_2$; we can also view these results belonging to any supertype $T_2$ of $S_2$.][$f$ 的类型还告诉我们它返回类型 $S_2$ 的元素；我们也可以把这些结果看作属于 $S_2$ 的任何超类型 $T_2$。]

#bi[That is, any function $f$ of type $S_1 -> S_2$ can also be viewed as having type $T_1 -> T_2$.][也就是说，任何类型为 $S_1 -> S_2$ 的函数 $f$ 都可以看作具有类型 $T_1 -> T_2$。]

#p2[An alternative view is that it is safe to allow a function of one type $S_1 -> S_2$ to be used in a context where another type $T_1 -> T_2$ is expected as long as none of the arguments that may be passed to the function in this context will surprise it ($T_1 <: S_1$) and none of the results that it returns will surprise the context ($S_2 <: T_2$).][另一种看法是：允许把类型为 $S_1 -> S_2$ 的函数用在期望 $T_1 -> T_2$ 的上下文中是安全的，只要该上下文中可能传给这个函数的实参都不会让它意外（$T_1 <: S_1$），并且它返回的结果也都不会让上下文意外（$S_2 <: T_2$）。]

#p2[Finally, it is convenient to have a type that is a supertype of every type.][最后，有一个作为所有类型之超类型的类型会比较方便。]

#bi[We introduce a new type constant $"Top"$, plus a rule that makes $"Top"$ a maximum element of the subtype relation.][我们引入新的类型常量 $"Top"$，再加一条使 $"Top"$ 成为子类型关系最大元的规则。]

#rule-box(
  conclusion: ([$S <: "Top"$],),
)

#bi[§15.4 discusses the $"Top"$ type further.][§15.4 将进一步讨论 $"Top"$ 类型。]

#p2[Formally, the subtype relation is the least relation closed under the rules we have given.][形式地说，子类型关系是在已给规则下封闭的最小关系。]

#bi[For easy reference, Figures 15-1, 15-2, and 15-3 recapitulate the full definition of the simply typed lambda-calculus with records and subtyping, highlighting the syntactic forms and rules we have added in this chapter.][为便于查阅，图 15-1、15-2、15-3 复述了带记录与子类型化的简单类型 lambda 演算的完整定义，并突出显示了本章新增的语法形式与规则。]

#bi[Note that the presence of the reflexivity and transitivity rules means that the subtype relation is clearly a preorder; however, because of the record permutation rule, it is not a partial order: there are many pairs of distinct types where each is a subtype of the other.][注意：自反与传递规则的存在意味着子类型关系显然是一个预序；然而，由于有记录置换规则，它不是偏序：存在许多彼此互为其子类型的不同类型对。]

#p2[To finish the discussion of the subtype relation, let us verify that the example at the beginning of the chapter now typechecks.][为结束关于子类型关系的讨论，我们来验证本章开头的例子现在能通过类型检查。]

#bi[Using the following abbreviations to avoid running off the edge of the page,][为避免超出页面宽度，采用下面的缩写：]

#rule-box(
  conclusion: (
    ([$f = lambda r : {x:"Nat"} . r.x$], [$R_x = {x:"Nat"}$]),
    ([$x y = {x = 0, y = 1}$], [$R_(x y) = {x:"Nat", y:"Nat"}$]),
  ),
)

#bi[and assuming the usual typing rules for numeric constants, we can construct a derivation for the typing statement $tack f space x y : "Nat"$ as follows:][并假定数值常量的常规定型规则，我们可以为定型陈述 $tack f space x y : "Nat"$ 构造如下推导：]

#rule-box(
  label: "T-App",
  premises: (
    ([$tack 0 : "Nat"$ #h(2pt) $"T-Zero"$], [$tack 1 : "Nat"$ #h(2pt) $"T-Zero"$]),
    ([$tack x y : R_(x y)$ #h(2pt) $"T-Rcd"$], [$R_(x y) <: R_x$ #h(2pt) $"S-RcdWidth"$]),
    ([$tack x y : R_x$ #h(2pt) $"T-Sub"$], [$tack f : R_x -> "Nat"$ #h(2pt) $"T-Abs"$]),
  ),
  conclusion: ([$tack f space x y : "Nat"$],),
)

#fig("assets/fig/fig_p208_0.png", [Figure 15-1: Simply typed lambda-calculus with subtyping #h(2pt) $lambda_(<:)$], [图 15-1：带子类型化的简单类型 lambda 演算 $lambda_(<:)$], 100)

#bi[#text(weight: "bold")[Exercise 15.2.2 [«]]: Is this the only derivation of the statement $tack f space x y : "Nat"$? #h(1fr) □][#text(weight: "bold")[练习 15.2.2 [«]]：这是定型陈述 $tack f space x y : "Nat"$ 的唯一推导吗？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 15.2.3 [«]]: (1) How many different supertypes does ${a:"Top", b:"Top"}$ have? (2) Can you find an infinite descending chain in the subtype relation—that is, an infinite sequence of types $S_0$, $S_1$, etc. such that each $S_(i+1)$ is a subtype of $S_i$? (3) What about an infinite ascending chain? #h(1fr) □][#text(weight: "bold")[练习 15.2.3 [«]]：（1）${a:"Top", b:"Top"}$ 有多少个不同的超类型？（2）你能在子类型关系中找到一个无穷下降链吗——即一个无穷的类型序列 $S_0$、$S_1$ 等，使得每个 $S_(i+1)$ 都是 $S_i$ 的子类型？（3）无穷上升链呢？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 15.2.4 [«]]: Is there a type that is a subtype of every other type? Is there an arrow type that is a supertype of every other arrow type? #h(1fr) □][#text(weight: "bold")[练习 15.2.4 [«]]：是否存在一个类型，它是其他所有类型的子类型？是否存在一个箭头类型，它是其他所有箭头类型的超类型？#h(1fr) □]

#fig("assets/fig/fig_p209_0.png", [Figure 15-2: Records (same as Figure 11-7)], [图 15-2：记录（同图 11-7）], 100)

#fig("assets/fig/fig_p209_1.png", [Figure 15-3: Records and subtyping], [图 15-3：记录与子类型化], 100)

#bi[#text(weight: "bold")[Exercise 15.2.5 [« «]]: Suppose we extend the calculus with the product type constructor $T_1 times T_2$ described in §11.6.][#text(weight: "bold")[练习 15.2.5 [« «]]：假设我们用 §11.6 描述的积类型构造器 $T_1 times T_2$ 扩充该演算。]

#bi[It is natural to add a subtyping rule][自然地会加入子类型化规则]

#rule-box(
  premises: (([$S_1 <: T_1$], [$S_2 <: T_2$]),),
  conclusion: ([$S_1 times S_2 <: T_1 times T_2$ #h(2em) $"S-ProdDepth"$],),
)

#bi[corresponding to S-RcdDepth for records.][与记录的 S-RcdDepth 相对应。]

#bi[Would it be a good idea to add a width subtyping rule for products][那么，为积加入一条宽度子类型化规则]

#rule-box(
  conclusion: ([$T_1 times T_2 <: T_1$],),
)

#bi[as well? #h(1fr) □][是否也是个好主意？#h(1fr) □]
#sec("15.3", [Properties of Subtyping and Typing], [子类型化与定型的性质])

#p2[Having decided on the definition of the lambda-calculus with subtyping, we now have some work to do to verify that it makes sense—in particular, that the preservation and progress theorems of the simply typed lambda-calculus continue to hold in the presence of subtyping.][确定了带子类型化的 lambda 演算的定义之后，我们还有一些工作要做：验证它是合理的——特别是验证简单类型 lambda 演算的维型性与可进性定理在加入子类型化之后仍然成立。]

#bi[#text(weight: "bold")[Exercise 15.3.1 [Recommended, « «]]: Before reading on, try to predict where difficulties might arise.][#text(weight: "bold")[练习 15.3.1［推荐，« «］]：在往下读之前，先试着预测困难会出现在哪里。]

#bi[In particular, suppose we had made a mistake in defining the subtype relation and included a bogus subtyping rule in addition to those above.][特别是，假设我们在定义子类型关系时犯了错，在上面那些规则之外又加了一条错误的子类型化规则。]

#bi[Which properties of the system can fail?][系统的哪些性质会失效？]

#bi[On the other hand, suppose we omit one of the subtyping rules—can any properties then break? #h(1fr) □][另一方面，假设我们省略了其中一条子类型化规则——会有什么性质被破坏吗？#h(1fr) □]

#p2[We begin by recording one key property of the subtype relation—an analog of the inversion lemma for the typing relation in the simply typed lambda-calculus (Lemma 9.3.1).][我们先记录子类型关系的一条关键性质——它相当于简单类型 lambda 演算中定型关系的反演引理（引理 9.3.1）。]

#bi[If we know that some type $S$ is a subtype of an arrow type, then the subtyping inversion lemma tells us that $S$ itself must be an arrow type; moreover, it tells us that the left-hand sides of the arrows must be (contravariantly) related, and so (covariantly) must the right-hand sides.][若已知某个类型 $S$ 是箭头类型的子类型，则子类型反演引理告诉我们 $S$ 本身必是箭头类型；此外它还告诉我们，两个箭头的左端必须（逆向地）相关，右端也必须（同向地）相关。]

#bi[Similar considerations apply when $S$ is known to be a subtype of a record type: we know that $S$ has more fields (S-RcdWidth) in some order (S-RcdPerm), and that the types of common fields are in the subtype relation (S-RcdDepth).][当已知 $S$ 是记录类型的子类型时，情况类似：我们知道 $S$ 含有更多字段（S-RcdWidth），且这些字段以某种次序排列（S-RcdPerm），而公共字段的类型处于子类型关系中（S-RcdDepth）。]

#thm("Lemma", "引理", "15.3.2", [Inversion of the subtype relation], [子类型关系的反演])

#bi[1. If $S <: T_1 -> T_2$, then $S$ has the form $S_1 -> S_2$, with $T_1 <: S_1$ and $S_2 <: T_2$.][1. 若 $S <: T_1 -> T_2$，则 $S$ 形如 $S_1 -> S_2$，且 $T_1 <: S_1$、$S_2 <: T_2$。]

#bi[2. If $S <: {l_i : T_i}^(i in 1..n)$, then $S$ has the form ${k_j : S_j}^(j in 1..m)$, with at least the labels ${l_i}^(i in 1..n)$—i.e., ${l_i}^(i in 1..n) subset.eq {k_j}^(j in 1..m)$—and with $S_j <: T_i$ for each common label $l_i = k_j$. #h(1fr) □][2. 若 $S <: {l_i : T_i}^(i in 1..n)$，则 $S$ 形如 ${k_j : S_j}^(j in 1..m)$，它至少含有标签 ${l_i}^(i in 1..n)$——即 ${l_i}^(i in 1..n) subset.eq {k_j}^(j in 1..m)$——并且对每个公共标签 $l_i = k_j$ 都有 $S_j <: T_i$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « «]. #h(1fr) □][*证明：*见练习［推荐，« «］。#h(1fr) □]

#p2[To prove that types are preserved during evaluation, we begin with an inversion lemma for the typing relation (cf. Lemma 9.3.1 for the simply typed lambda-calculus).][为证明类型在求值过程中保持不变，我们先给出定型关系的反演引理（参见简单类型 lambda 演算的引理 9.3.1）。]

#bi[Rather than stating the lemma in its most general form, we give here just the cases that are actually needed in the proof of the preservation theorem below.][这里不给出该引理的最一般形式，而只给出下面维型性定理的证明中真正需要的几种情形。]

#bi[(The general form can be read off from the algorithmic subtype relation in the next chapter, Definition 16.2.2.)][（一般形式可以从下一章算法化的子类型关系（定义 16.2.2）中读出。）]

#thm("Lemma", "引理", "15.3.3", "", "")

#bi[1. If $Gamma tack lambda x : S_1 . s_2 : T_1 -> T_2$, then $T_1 <: S_1$ and $Gamma, x : S_1 tack s_2 : T_2$.][1. 若 $Gamma tack lambda x : S_1 . s_2 : T_1 -> T_2$，则 $T_1 <: S_1$ 且 $Gamma, x : S_1 tack s_2 : T_2$。]

#bi[2. If $Gamma tack {k_a = s_a}^(a in 1..m) : {l_i : T_i}^(i in 1..n)$, then ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$ and $Gamma tack s_a : T_i$ for each common label $k_a = l_i$. #h(1fr) □][2. 若 $Gamma tack {k_a = s_a}^(a in 1..m) : {l_i : T_i}^(i in 1..n)$，则 ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$，并且对每个公共标签 $k_a = l_i$ 都有 $Gamma tack s_a : T_i$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations, using Lemma 15.3.2 for the T-Sub case. #h(1fr) □][*证明：*对定型推导作直接归纳，T-Sub 情形使用引理 15.3.2。#h(1fr) □]

#p2[Next, we need a substitution lemma for the typing relation.][接下来，我们需要定型关系的替换引理。]

#bi[The statement of this lemma is unchanged from the simply typed lambda-calculus (Lemma 9.3.8), and its proof is nearly identical.][该引理的陈述与简单类型 lambda 演算（引理 9.3.8）完全一样，证明也几乎相同。]

#thm("Lemma", "引理", "15.3.4", [Substitution], [替换])

#bi[If $Gamma, x : S tack t : T$ and $Gamma tack s : S$, then $Gamma tack [x |-> s] t : T$. #h(1fr) □][若 $Gamma, x : S tack t : T$ 且 $Gamma tack s : S$，则 $Gamma tack [x |-> s] t : T$。#h(1fr) □]

#bi[*Proof:* By induction on typing derivations.][*证明：*对定型推导作归纳。]

#bi[We need new cases for T-Sub and for the record typing rules T-Rcd and T-Proj, making straightforward use of the induction hypothesis.][需要为 T-Sub 以及记录定型规则 T-Rcd 与 T-Proj 增加新的情形，其中直接使用归纳假设即可。]

#bi[The rest is just like the proof of 9.3.8. #h(1fr) □][其余部分与 9.3.8 的证明相同。#h(1fr) □]

#p2[Now, the preservation theorem has the same statement as before.][现在，维型性定理的陈述与以前相同。]

#bi[Its proof, though, is somewhat complicated by subtyping at several points.][不过它的证明在若干处因引入子类型化而变得多少复杂了一些。]

#thm("Theorem", "定理", "15.3.5", [Preservation], [维型性])

#bi[If $Gamma tack t : T$ and $t -> t'$, then $Gamma tack t' : T$. #h(1fr) □][若 $Gamma tack t : T$ 且 $t -> t'$，则 $Gamma tack t' : T$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations.][*证明：*对定型推导作直接归纳。]

#bi[Most of the cases are similar to the proof of preservation for the simply typed lambda-calculus (9.3.9).][大多数情形与简单类型 lambda 演算维型性（9.3.9）的证明相似。]

#bi[We need new cases for the record typing rules and for subsumption.][我们需要为记录定型规则与包含规则增加新的情形。]

#bi[*Case* T-Var: $t = x$. Can’t happen (there are no evaluation rules for variables).][*情形* T-Var：$t = x$。不可能发生（变量没有求值规则）。]

#bi[*Case* T-Abs: $t = lambda x : T_1 . t_2$. Can’t happen ($t$ is already a value).][*情形* T-Abs：$t = lambda x : T_1 . t_2$。不可能发生（$t$ 已经是值）。]

#bi[*Case* T-App:][*情形* T-App：]

#rule-box(
  conclusion: (
    ([$t = t_1 space t_2$], [$Gamma tack t_1 : T_(11) -> T_(12)$]),
    ([$Gamma tack t_2 : T_(11)$], [$T = T_(12)$]),
  ),
)

#bi[From the evaluation rules in Figures 15-1 and 15-2, we see that there are three rules by which $t -> t'$ can be derived: E-App1, E-App2, and E-AppAbs.][由图 15-1 与 15-2 的求值规则可知，$t -> t'$ 可由三条规则导出：E-App1、E-App2 与 E-AppAbs。]

#bi[Proceed by cases.][分情形讨论。]

#bi[*Subcase* E-App1: $t_1 -> t'_1$ and $t' = t'_1 space t_2$.][*子情形* E-App1：$t_1 -> t'_1$，$t' = t'_1 space t_2$。]

#bi[The result follows from the induction hypothesis and T-App.][结论由归纳假设与 T-App 得到。]

#bi[*Subcase* E-App2: $t_1 = v_1$, $t_2 -> t'_2$, and $t' = v_1 space t'_2$.][*子情形* E-App2：$t_1 = v_1$，$t_2 -> t'_2$，$t' = v_1 space t'_2$。]

#bi[Similar.][类似。]

#bi[*Subcase* E-AppAbs: $t_1 = lambda x : S_(11) . t_(12)$, $t_2 = v_2$, and $t' = [x |-> v_2] t_(12)$.][*子情形* E-AppAbs：$t_1 = lambda x : S_(11) . t_(12)$，$t_2 = v_2$，$t' = [x |-> v_2] t_(12)$。]

#bi[By Lemma 15.3.3(1), $T_(11) <: S_(11)$ and $Gamma, x : S_(11) tack t_(12) : T_(12)$.][由引理 15.3.3(1) 得 $T_(11) <: S_(11)$ 且 $Gamma, x : S_(11) tack t_(12) : T_(12)$。]

#bi[By T-Sub, $Gamma tack t_2 : S_(11)$.][由 T-Sub 得 $Gamma tack t_2 : S_(11)$。]

#bi[From this and the substitution lemma (15.3.4), we obtain $Gamma tack t' : T_(12)$. #h(1fr) □][由此与替换引理（15.3.4）得到 $Gamma tack t' : T_(12)$。#h(1fr) □]

#bi[*Case* T-Rcd: $t = {l_i = t_i}^(i in 1..n)$, with $Gamma tack t_i : T_i$ for each $i$, and $T = {l_i : T_i}^(i in 1..n)$.][*情形* T-Rcd：$t = {l_i = t_i}^(i in 1..n)$，对每个 $i$ 有 $Gamma tack t_i : T_i$，且 $T = {l_i : T_i}^(i in 1..n)$。]

#bi[The only evaluation rule whose left-hand side is a record is E-Rcd.][左端为记录的求值规则只有 E-Rcd。]

#bi[From the premise of this rule, we see that $t_j -> t'_j$ for some field $t_j$.][由该规则的前提可见，某个字段 $t_j -> t'_j$。]

#bi[The result follows from the induction hypothesis (applied to the corresponding assumption $Gamma tack t_j : T_j$) and T-Rcd.][结论由归纳假设（施于相应的假设 $Gamma tack t_j : T_j$）与 T-Rcd 得到。]

#bi[*Case* T-Proj: $t = t_1 . l_j$, with $Gamma tack t_1 : {l_i : T_i}^(i in 1..n)$ and $T = T_j$.][*情形* T-Proj：$t = t_1 . l_j$，且 $Gamma tack t_1 : {l_i : T_i}^(i in 1..n)$、$T = T_j$。]

#bi[From the evaluation rules in Figures 15-1 and 15-2, we see that there are two rules by which $t -> t'$ can be derived: E-Proj, E-ProjRcd.][由图 15-1 与 15-2 的求值规则可知，$t -> t'$ 可由两条规则导出：E-Proj、E-ProjRcd。]

#bi[*Subcase* E-Proj: $t_1 -> t'_1$ and $t' = t'_1 . l_j$.][*子情形* E-Proj：$t_1 -> t'_1$，$t' = t'_1 . l_j$。]

#bi[The result follows from the induction hypothesis and T-Proj.][结论由归纳假设与 T-Proj 得到。]

#bi[*Subcase* E-ProjRcd: $t_1 = {k_a = v_a}^(a in 1..m)$, $l_j = k_b$, and $t' = v_b$.][*子情形* E-ProjRcd：$t_1 = {k_a = v_a}^(a in 1..m)$，$l_j = k_b$，$t' = v_b$。]

#bi[By Lemma 15.3.3(2), we have ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$ and $Gamma tack v_a : T_i$ for each $k_a = l_i$.][由引理 15.3.3(2) 得 ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$，并且对每个 $k_a = l_i$ 有 $Gamma tack v_a : T_i$。]

#bi[In particular, $Gamma tack v_b : T_j$, as desired.][特别地，$Gamma tack v_b : T_j$，这正是所需的。]

#bi[*Case* T-Sub: $t : S$ and $S <: T$.][*情形* T-Sub：$t : S$ 且 $S <: T$。]

#bi[By the induction hypothesis, $Gamma tack t' : S$.][由归纳假设得 $Gamma tack t' : S$。]

#bi[By T-Sub, $Gamma tack t' : T$. #h(1fr) □][由 T-Sub 得 $Gamma tack t' : T$。#h(1fr) □]

#p2[To prove that well-typed terms cannot get stuck, we begin (as in Chapter 9) with a canonical forms lemma, which tells us the possible shapes of values belonging to arrow and record types.][为证明良类型的项不会停滞，我们（如第 9 章那样）先给出典范形式引理，它告诉我们属于箭头类型与记录类型的值可能具有的形状。]

#thm("Lemma", "引理", "15.3.6", [Canonical Forms], [典范形式])

#bi[1. If $v$ is a closed value of type $T_1 -> T_2$, then $v$ has the form $lambda x : S_1 . t_2$.][1. 若 $v$ 是类型为 $T_1 -> T_2$ 的封闭值，则 $v$ 形如 $lambda x : S_1 . t_2$。]

#bi[2. If $v$ is a closed value of type ${l_i : T_i}^(i in 1..n)$, then $v$ has the form ${k_a = v_a}^(a in 1..m)$, with ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$. #h(1fr) □][2. 若 $v$ 是类型为 ${l_i : T_i}^(i in 1..n)$ 的封闭值，则 $v$ 形如 ${k_a = v_a}^(a in 1..m)$，且 ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « « «]. #h(1fr) □][*证明：*见练习［推荐，« « «］。#h(1fr) □]

#p2[The progress theorem and its proof are now quite close to what we saw in the simply typed lambda-calculus.][可进性定理及其证明现在与我们在简单类型 lambda 演算中见过的相当接近了。]

#bi[Most of the burden of dealing with subtyping has been pushed into the canonical forms lemma, and only a few small changes are needed here.][处理子类型化的主要负担已被推入典范形式引理，这里只需要少数小改动。]

#thm("Theorem", "定理", "15.3.7", [Progress], [可进性])

#bi[If $t$ is a closed, well-typed term, then either $t$ is a value or else there is some $t'$ with $t -> t'$. #h(1fr) □][若 $t$ 是封闭的良类型项，则 $t$ 要么是值，要么存在某个 $t'$ 使得 $t -> t'$。#h(1fr) □]

#bi[*Proof:* By straightforward induction on typing derivations.][*证明：*对定型推导作直接归纳。]

#bi[The variable case cannot occur (because $t$ is closed).][变量情形不可能出现（因为 $t$ 是封闭的）。]

#bi[The case for lambda-abstractions is immediate, since abstractions are values.][lambda 抽象的情形是直接的，因为抽象是值。]

#bi[The remaining cases are more interesting.][其余情形更有意思。]

#bi[*Case* T-App:][*情形* T-App：]

#rule-box(
  conclusion: (
    ([$t = t_1 space t_2$], [$tack t_1 : T_(11) -> T_(12)$]),
    ([$tack t_2 : T_(11)$], [$T = T_(12)$]),
  ),
)

#bi[By the induction hypothesis, either $t_1$ is a value or else it can make a step of evaluation; likewise $t_2$.][由归纳假设，$t_1$ 要么是值，要么可以走一步求值；$t_2$ 也一样。]

#bi[If $t_1$ can take a step, then rule E-App1 applies to $t$.][若 $t_1$ 能走一步，则规则 E-App1 适用于 $t$。]

#bi[If $t_1$ is a value and $t_2$ can take a step, then rule E-App2 applies.][若 $t_1$ 是值而 $t_2$ 能走一步，则规则 E-App2 适用。]

#bi[Finally, if both $t_1$ and $t_2$ are values, then the canonical forms lemma (15.3.6) tells us that $t_1$ has the form $lambda x : S_(11) . t_(12)$, so rule E-AppAbs applies to $t$.][最后，若 $t_1$ 与 $t_2$ 都是值，则由典范形式引理（15.3.6）可知 $t_1$ 形如 $lambda x : S_(11) . t_(12)$，于是规则 E-AppAbs 适用于 $t$。]

#bi[*Case* T-Rcd: $t = {l_i = t_i}^(i in 1..n)$ and, for each $i in 1..n$, $t_i : T_i$; $T = {l_i : T_i}^(i in 1..n)$.][*情形* T-Rcd：$t = {l_i = t_i}^(i in 1..n)$，且对每个 $i in 1..n$ 有 $t_i : T_i$；$T = {l_i : T_i}^(i in 1..n)$。]

#bi[By the induction hypothesis, each $t_i$ either is already a value or can make a step of evaluation.][由归纳假设，每个 $t_i$ 要么已经是值，要么可以走一步求值。]

#bi[If all of them are values, then $t$ is a value.][若它们全是值，则 $t$ 是值。]

#bi[On the other hand, if at least one can make a step, then rule E-Rcd applies to $t$.][另一方面，若至少有一个能走一步，则规则 E-Rcd 适用于 $t$。]

#bi[*Case* T-Proj: $t = t_1 . l_j$, with $Gamma tack t_1 : {l_i : T_i}^(i in 1..n)$ and $T = T_j$.][*情形* T-Proj：$t = t_1 . l_j$，且 $Gamma tack t_1 : {l_i : T_i}^(i in 1..n)$、$T = T_j$。]

#bi[By the induction hypothesis, either $t_1$ is a value or it can make an evaluation step.][由归纳假设，$t_1$ 要么是值，要么可以走一步求值。]

#bi[If $t_1$ can make a step, then (by E-Proj) so can $t$.][若 $t_1$ 能走一步，则（由 E-Proj）$t$ 也能。]

#bi[If $t_1$ is a value, then by the canonical forms lemma (15.3.6) $t_1$ has the form ${k_a = v_a}^(a in 1..m)$, with ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$ and with $v_a : T_i$ for each $l_i = k_a$.][若 $t_1$ 是值，则由典范形式引理（15.3.6）可知 $t_1$ 形如 ${k_a = v_a}^(a in 1..m)$，其中 ${l_i}^(i in 1..n) subset.eq {k_a}^(a in 1..m)$，且对每个 $l_i = k_a$ 有 $v_a : T_i$。]

#bi[In particular, $l_j$ is among the labels ${k_a}^(a in 1..m)$ of $t_1$, from which rule E-ProjRcd tells us that $t$ itself can take an evaluation step.][特别地，$l_j$ 就在 $t_1$ 的标签 ${k_a}^(a in 1..m)$ 之中，由此规则 E-ProjRcd 告诉我们 $t$ 本身可以走一步求值。]

#bi[*Case* T-Sub: $Gamma tack t : S$ and $S <: T$.][*情形* T-Sub：$Gamma tack t : S$ 且 $S <: T$。]

#bi[The result follows directly from the induction hypothesis. #h(1fr) □][结论直接由归纳假设得到。#h(1fr) □]
#sec("15.4", [The Top and Bottom Types], [Top 与 Bot 类型])

#p2[The maximal type $"Top"$ is not a necessary part of the simply typed lambda-calculus with subtyping; it can be removed without damaging the properties of the system.][最大类型 $"Top"$ 并不是带子类型化的简单类型 lambda 演算的必要组成部分；把它去掉也不会损害系统的性质。]

#bi[However, it is included in most presentations, for several reasons.][不过，大多数表述都会把它包括进来，理由有几点。]

#bi[First, it corresponds to the type $"Object"$ found in most object-oriented languages.][第一，它对应于大多数面向对象语言中的类型 $"Object"$。]

#bi[Second, $"Top"$ is a convenient technical device in more sophisticated systems combining subtyping and parametric polymorphism.][第二，在把子类型化与参数多态结合起来的更复杂的系统中，$"Top"$ 是一种方便的技术手段。]

#bi[For example, in System $F_(<:)$ (Chapters 26 and 28), the presence of $"Top"$ allows us to recover ordinary unbounded quantification from bounded quantification, streamlining the system.][例如，在系统 $F_(<:)$（第 26 与 28 章）中，$"Top"$ 的存在使我们能从有界量化恢复出普通的无界量化，从而精简该系统。]

#bi[Indeed, even records can be encoded in $F_(<:)$, further streamlining the presentation (at least for purposes of formal study); this encoding critically depends on $"Top"$.][事实上，连记录都可以在 $F_(<:)$ 中编码，从而进一步精简表述（至少就形式研究而言）；这一编码关键地依赖于 $"Top"$。]

#bi[Finally, since $"Top"$’s behavior is straightforward and it is often useful in examples, there is little reason not to keep it.][最后，既然 $"Top"$ 的行为直截了当，而且在例子中常常有用，就没有什么理由不保留它。]

#p2[It is natural to ask whether we can also complete the subtype relation with a minimal element—a type $"Bot"$ that is a subtype of every type.][自然会问：我们能否也用一个最小元来补全子类型关系——即一个作为所有类型之子类型的类型 $"Bot"$？]

#bi[The answer is that we can: this extension is formalized in Figure 15-4.][答案是肯定的：这一扩充形式化于图 15-4。]

#fig("assets/fig/fig_p214_0.png", [Figure 15-4: Bottom type], [图 15-4：Bot 类型], 100)

#p2[The first thing to notice is that $"Bot"$ is empty—there are no closed values of type $"Bot"$.][首先要注意到的是：$"Bot"$ 是空的——不存在类型为 $"Bot"$ 的封闭值。]

#bi[If there were one, say $v$, then the subsumption rule plus S-Bot would allow us to derive $tack v : "Top" -> "Top"$, from which the canonical forms lemma (15.3.6, which still holds under the extension) tells us that $v$ must have the form $lambda x : S_1 . t_2$ for some $S_1$ and $t_2$.][若存在这样一个值，记作 $v$，则包含规则加上 S-Bot 将使我们能导出 $tack v : "Top" -> "Top"$，再由典范形式引理（15.3.6，在该扩充下仍然成立）可知 $v$ 必形如 $lambda x : S_1 . t_2$，其中 $S_1$ 与 $t_2$ 为某物。]

#bi[On the other hand, by subsumption, we also have $tack v : {}$, from which the canonical forms lemma tells us that $v$ must be a record.][另一方面，由包含规则我们还有 $tack v : {}$，由此典范形式引理告诉我们 $v$ 必是一个记录。]

#bi[The syntax makes it clear that $v$ cannot be both a function and a record, and so assuming that $tack v : "Bot"$ has led us to a contradiction.][语法清楚地表明 $v$ 不可能同时既是函数又是记录，因此假定 $tack v : "Bot"$ 把我们引向了矛盾。]

#p2[The emptiness of $"Bot"$ does not make it useless.][$"Bot"$ 为空并不意味着它无用。]

#bi[On the contrary: $"Bot"$ provides a very convenient way of expressing the fact that some operations (in particular, throwing an exception or invoking a continuation) are not intended to return.][恰恰相反：$"Bot"$ 提供了一种非常方便的方式，用来表达某些操作（特别是抛出异常或调用续延）不打算返回这一事实。]

#bi[Giving such expressions the type $"Bot"$ has two good effects: first, it signals to the programmer that no result is expected (since if the expression did return a result, it would be a value of type $"Bot"$); second, it signals to the typechecker that such an expression can safely be used in a context expecting any type of value.][把这类表达式赋予类型 $"Bot"$ 有两个好处：第一，它向程序员表明不期望有结果（因为若该表达式真的返回结果，那它就会是类型 $"Bot"$ 的值）；第二，它向类型检查器表明，这样的表达式可以安全地用在期望任意类型值的上下文中。]

#bi[For example, if the exception-raising term $"error"$ from Chapter 14 is given type $"Bot"$, then a term like][例如，若把第 14 章中抛出异常的项 $"error"$ 赋予类型 $"Bot"$，那么像下面这样的项]

#rule-box(
  conclusion: (
    ([$lambda x : T .$],),
    ([$"if" ⟨ "check that" x "is reasonable" ⟩ space "then"$],),
    ([$⟨ "compute result" ⟩$],),
    ([$"else"$],),
    ([$"error"$],),
  ),
)

#bi[will be well typed because, no matter what the type of the normal result is, the term $"error"$ can always be given the same type by subsumption, so the two branches of the $"if"$ are compatible, as required by T-If.][将是良类型的，因为无论正常结果的类型是什么，项 $"error"$ 总能通过包含规则被赋予同一类型，于是 $"if"$ 的两个分支是相容的，符合 T-If 的要求。]

#p2[Unfortunately, the presence of $"Bot"$ significantly complicates the problem of building a typechecker for the system.][不幸的是，$"Bot"$ 的存在会显著加剧为该系统构造类型检查器这一问题的难度。]

#bi[A simple typechecking algorithm for a language with subtyping needs to rely on inferences like “if an application $t_1 space t_2$ is well typed, then $t_1$ must have an arrow type.”][为带子类型化的语言设计的简单类型检查算法，需要依赖诸如「若应用 $t_1 space t_2$ 是良类型的，则 $t_1$ 必具有箭头类型」这样的推断。]

#bi[In the presence of $"Bot"$, we must refine this to “if $t_1 space t_2$ is well typed, then $t_1$ must have either an arrow type or type $"Bot"$”; this point is expanded in §16.4.][在 $"Bot"$ 存在时，必须把它细化为「若 $t_1 space t_2$ 是良类型的，则 $t_1$ 要么具有箭头类型，要么具有类型 $"Bot"$」；这一点将在 §16.4 展开。]

#bi[The complications are magnified further in systems with bounded quantification; see §28.8.][在有界量化的系统中，这些麻烦会进一步放大；参见 §28.8。]

#p2[These complications show that adding $"Bot"$ is a more serious step than adding $"Top"$.][这些麻烦表明，加入 $"Bot"$ 是比加入 $"Top"$ 更重大的一步。]

#bi[We shall omit it from the systems we consider in the remainder of the book.][在本书余下部分所考虑的各系统中，我们将省略它。]

#sec("15.5", [Subtyping and Other Features], [子类型化与其他特性])

#p2[As we extend our simple calculus with subtyping toward a full-blown programming language, each new feature must be examined carefully to see how it interacts with subtyping.][当我们把带子类型化的简单演算扩展为完整的程序设计语言时，每加入一个新特性都必须仔细考察它与子类型化如何交互。]

#bi[In this section we consider some of the features we have seen at this point.][本节考虑我们到目前已经见过的某些特性。]

#bi[Later chapters will take up the (significantly more complex) interactions between subtyping and features such as parametric polymorphism (Chapters 26 and 28), recursive types (Chapters 20 and 21), and type operators (Chapter 31).][后面的章节将处理子类型化与参数多态（第 26 与 28 章）、递归类型（第 20 与 21 章）以及类型算子（第 31 章）等特性之间（复杂得多）的交互。]

#subsec("", [Ascription and Casting], [类型归属与强制转换])

#p2[The ascription operator $t$ $"as"$ $T$ was introduced in §11.4 as a form of checked documentation, allowing the programmer to record in the text of the program the assertion that some subterm of a complex expression has some particular type.][类型归属算子 $t$ $"as"$ $T$ 在 §11.4 中作为带检查的文档说明引入，使程序员能在程序正文中记录「复杂表达式的某个子项具有某个特定类型」这一断言。]

#bi[In the examples in this book, ascription is also used to control the way in which types are printed, forcing the typechecker to use a more readable abbreviated form instead of the type that it has actually calculated for a term.][在本书的例子中，类型归属还用来控制类型的打印方式：迫使类型检查器使用更易读的缩写形式，而不是它为某个项实际算出的类型。]

#p2[In languages with subtyping such as Java and C++, ascription becomes quite a bit more interesting.][在 Java 与 C++ 这类带子类型化的语言中，类型归属变得有意思得多。]

#bi[It is often called casting in these languages, and is written $(T) t$.][在这些语言中它常被称为强制转换，写作 $(T) t$。]

#bi[There are actually two quite different forms of casting—so-called up-casts and down-casts.][实际上有两种颇为不同的强制转换形式——所谓的向上转换与向下转换。]

#bi[The former are straightforward; the latter, which involve dynamic type-testing, require a significant extension.][前者直截了当；后者涉及动态类型测试，需要相当大的扩充。]

#p2[Up-casts, in which a term is ascribed a supertype of the type that the typechecker would naturally assign it, are instances of the standard ascription operator.][向上转换是把某个项归属于类型检查器本来会赋予它的类型的超类型，它是标准类型归属算子的实例。]

#bi[We give a term $t$ and a type $T$ at which we intend to “view” $t$.][我们给出一个项 $t$ 与一个类型 $T$，打算在这个类型上「看待」$t$。]

#bi[The typechecker verifies that $T$ is indeed one of the types of $t$ by attempting to build a derivation][类型检查器通过尝试构造如下推导，验证 $T$ 确实是 $t$ 的类型之一]

#rule-box(
  label: "T-Ascribe",
  premises: (
    ([$Gamma tack t : S$ #h(2pt) $"T-Sub"$], [$S <: T$]),
    ([$Gamma tack t : T$],),
  ),
  conclusion: ([$Gamma tack t space "as" space T : T$],),
)

#bi[using the “natural” typing of $t$, the subsumption rule T-Sub, and the ascription rule from §11.4:][其中用到 $t$ 的「自然」定型、包含规则 T-Sub，以及 §11.4 的类型归属规则：]

#rule-box(
  label: "T-Ascribe",
  premises: (([$Gamma tack t_1 : T$],),),
  conclusion: ([$Gamma tack t_1 space "as" space T : T$],),
)

#bi[Up-casts can be viewed as a form of abstraction—a way of hiding the existence of some parts of a value so that they cannot be used in some surrounding context.][向上转换可以看作一种抽象——一种隐藏值中某些部分之存在的方式，使它们在周围上下文中无法被使用。]

#bi[For example, if $t$ is a record (or, more generally, an object), then we can use an up-cast to hide some of its fields (methods).][例如，若 $t$ 是一个记录（或更一般地，一个对象），我们就可以用向上转换隐藏它的某些字段（方法）。]

#p2[A down-cast, on the other hand, allows us to assign types to terms that the typechecker cannot derive statically.][另一方面，向下转换允许我们为类型检查器无法静态导出的项赋予类型。]

#bi[To allow down-casts, we make a somewhat surprising change to the typing rule for $"as"$:][为了允许向下转换，我们对 $"as"$ 的定型规则作一个多少令人意外的改动：]

#rule-box(
  premises: (([$Gamma tack t_1 : S$],),),
  conclusion: ([$Gamma tack t_1 space "as" space T : T$ #h(2em) $"T-Downcast"$],),
)

#bi[That is, we check that $t_1$ is well typed (i.e., that it has some type $S$) and then assign it type $T$, without making any demand about the relation between $S$ and $T$.][也就是说，我们检查 $t_1$ 是良类型的（即它具有某个类型 $S$），然后赋予它类型 $T$，而不对 $S$ 与 $T$ 之间的关系作任何要求。]

#bi[For example, using down-casting we can write a function $f$ that takes any argument whatsoever, casts it down to a record with an $a$ field containing a number, and returns this number:][例如，用向下转换我们可以写出一个函数 $f$：它接受任意实参，将其向下转换为带有一个含数值的字段 $a$ 的记录，并返回这个数值：]

#rule-box(
  conclusion: ([$f = lambda (x : "Top") space (x space "as" space {a:"Nat"}).a ;$],),
)

#bi[In effect, the programmer is saying to the typechecker, “I know (for reasons that are too complex to explain in terms of the typing rules) that $f$ will always be applied to record arguments with numeric $a$ fields; I want you to trust me on this one.”][实际上，程序员是在对类型检查器说：「我知道（出于一些复杂得无法用定型规则解释的理由）$f$ 总是会被施用于带有数值 $a$ 字段的记录实参；这一回请你相信我。」]

#p2[Of course, blindly trusting such assertions will have a disastrous effect on the safety of our language: if the programmer somehow makes a mistake and applies $f$ to a record that does not contain an $a$ field, the results might (depending on the details of the compiler) be completely arbitrary!][当然，盲目相信这类断言会对语言的安全性造成灾难性后果：如果程序员不知怎么犯了错，把 $f$ 施用于一个不含字段 $a$ 的记录，结果可能（取决于编译器的具体实现）完全是任意的！]

#bi[Instead, our motto should be “trust, but verify.”][因此，我们的座右铭应当是「信任，但要核实」。]

#bi[At compile time, the typechecker simply accepts the type given in the down-cast.][在编译期，类型检查器只是接受向下转换中给出的类型。]

#bi[However, it inserts a check that, at run time, will verify that the actual value does indeed have the type claimed.][不过，它插入一个检查，在运行期核实实际的值确实具有所声称的类型。]

#bi[In other words, the evaluation rule for ascriptions should not just discard the annotation, as our original evaluation rule for ascriptions did,][换句话说，类型归属的求值规则不应像我们原先的类型归属求值规则那样只是丢弃标注，]

#rule-box(
  conclusion: ([$v_1 space "as" space T -> v_1$],),
)

#bi[but should first compare the actual (run-time) type of the value with the declared type:][而应先把该值的实际（运行期）类型与所声明的类型作比较：]

#rule-box(
  premises: (([$tack v_1 : T$],),),
  conclusion: ([$v_1 space "as" space T -> v_1$ #h(2em) $"E-Downcast"$],),
)

#bi[For example, if we apply the function $f$ above to the argument ${a = 5, b = "true"}$, then this rule will check (successfully) that $tack {a = 5, b = "true"} : {a:"Nat"}$.][例如，若把上面的函数 $f$ 施用于实参 ${a = 5, b = "true"}$，则该规则将（成功地）核实 $tack {a = 5, b = "true"} : {a:"Nat"}$。]

#bi[On the other hand, if we apply $f$ to ${b = "true"}$, then the E-Downcast rule will not apply and evaluation will get stuck at this point.][另一方面，若把 $f$ 施用于 ${b = "true"}$，则规则 E-Downcast 不适用，求值将在此时停滞。]

#bi[This run-time check recovers the type preservation property.][这一运行期检查恢复了维型性。]

#bi[#text(weight: "bold")[Exercise 15.5.1 [« « 3]]: Prove this. #h(1fr) □][#text(weight: "bold")[练习 15.5.1 [« « 3]]：证明这一点。#h(1fr) □]

#p2[Of course, we lose progress, since a well-typed program can certainly get stuck by attempting to evaluate a bad down-cast.][当然，我们失去了可进性，因为良类型的程序确实可能因试图求值一次糟糕的向下转换而停滞。]

#bi[Languages that provide down-casts normally address this in one of two ways: either by making a failed down-cast raise a dynamic exception that can be caught and handled by the program (cf. Chapter 14) or else by replacing the down-cast operator by a form of dynamic type test:][提供向下转换的语言通常用下面两种方式之一来解决这个问题：要么让失败的向下转换引发一个可由程序捕获并处理的动态异常（参见第 14 章），要么把向下转换算子替换为一种动态类型测试：]

#rule-box(
  premises: (([$Gamma tack t_1 : S$], [$Gamma, x : T tack t_2 : U$], [$Gamma tack t_3 : U$]),),
  conclusion: ([$Gamma tack "if" t_1 "in" T "then" x -> t_2 "else" t_3 : U$ #h(2em) $"T-Typetest"$],),
)

#rule-box(
  premises: (([$tack v_1 : T$],),),
  conclusion: ([$"if" v_1 "in" T "then" x -> t_2 "else" t_3 -> [x |-> v_1] t_2$ #h(2em) $"E-Typetest1"$],),
)

#rule-box(
  premises: (([$not (tack v_1 : T)$],),),
  conclusion: ([$"if" v_1 "in" T "then" x -> t_2 "else" t_3 -> t_3$ #h(2em) $"E-Typetest2"$],),
)

#p2[Uses of down-casts are actually quite common in languages like Java.][在 Java 这类语言中，向下转换的用法其实相当常见。]

#bi[In particular, down-casts support a kind of “poor-man’s polymorphism.”][特别是，向下转换支持一种「穷人版多态」。]

#bi[For example, “collection classes” such as $"Set"$ and $"List"$ are monomorphic in Java: instead of providing a type $"List" T$ (lists containing elements of type $T$) for every type $T$, Java provides just $"List"$, the type of lists whose elements belong to the maximal type $"Object"$.][例如，$"Set"$ 与 $"List"$ 这样的「集合类」在 Java 中是单态的：Java 不为每个类型 $T$ 提供类型 $"List" T$（元素类型为 $T$ 的表），而只提供 $"List"$，即元素属于最大类型 $"Object"$ 的表的类型。]

#bi[Since $"Object"$ is a supertype of every other type of objects in Java, this means that lists may actually contain anything at all: when we want to add an element to a list, we simply use subsumption to promote its type to $"Object"$.][由于 $"Object"$ 是 Java 中其他所有对象类型的超类型，这意味着表实际上可以包含任何东西：当我们想把元素加入表时，只需用包含规则把它的类型提升为 $"Object"$。]

#bi[However, when we take an element out of a list, all the typechecker knows about it is that it has type $"Object"$.][然而，当我们从表中取出一个元素时，类型检查器对它所知道的一切只是它具有类型 $"Object"$。]

#bi[This type does not warrant calling most of the methods of the object, since the type $"Object"$ mentions only a few very generic methods for printing and such, which are shared by all Java objects.][这个类型不足以保证可以调用该对象的大多数方法，因为类型 $"Object"$ 只提到了少数几个非常通用的方法（用于打印之类），它们为所有 Java 对象所共享。]

#bi[In order to do anything useful with it, we must first downcast it to some expected type $T$.][为了对它做任何有用的事，我们必须先把它向下转换到某个期望的类型 $T$。]

#p2[It has been argued—for example, by the designers of Pizza (Odersky and Wadler, 1997), GJ (Bracha, Odersky, Stoutamire, and Wadler, 1998), PolyJ (Myers, Bank, and Liskov, 1997), and NextGen (Cartwright and Steele, 1998)—that it is better to extend the Java type system with real polymorphism (cf. Chapter 23), which is both safer and more efficient than the down-cast idiom, requiring no run-time tests.][有人主张——例如 Pizza（Odersky 与 Wadler，1997）、GJ（Bracha、Odersky、Stoutamire 与 Wadler，1998）、PolyJ（Myers、Bank 与 Liskov，1997）以及 NextGen（Cartwright 与 Steele，1998）的设计者——更好的做法是用真正的多态（参见第 23 章）扩充 Java 的类型系统；它比向下转换惯用法既更安全又更高效，且无需运行期测试。]

#bi[On the other hand, such extensions add significant complexity to an already-large language, interacting with many other features of the language and type system (see Igarashi, Pierce, and Wadler, 1999, Igarashi, Pierce, and Wadler, 2001, for example); this fact supports a view that the down-cast idiom offers a reasonable pragmatic compromise between safety and complexity.][另一方面，这类扩充会给本已庞大的语言增加可观的复杂性，并与语言及类型系统的许多其他特性交互（例如参见 Igarashi、Pierce 与 Wadler，1999，2001）；这一事实支持这样一种看法：向下转换惯用法在安全性与复杂性之间提供了一种合理的实用折衷。]

#p2[Down-casts also play a critical role in Java’s facilities for reflection.][向下转换在 Java 的反射机制中也起着关键作用。]

#bi[Using reflection, the programmer can tell the Java run-time system to dynamically load a bytecode file and create an instance of some class that it contains.][利用反射，程序员可以让 Java 运行时系统动态加载一个字节码文件，并创建其中某个类的实例。]

#bi[Clearly, there is no way that the typechecker can statically predict the shape of the class that will be loaded at this point (the bytecode file can be obtained on demand from across the net, for example), so the best it can do is to assign the maximal type $"Object"$ to the newly created instance.][显然，类型检查器无法静态预测此时将要加载的类的形状（例如，字节码文件可以按需从网络上取得），所以它最多只能给新建的实例赋予最大类型 $"Object"$。]

#bi[Again, in order to do anything useful, we must downcast the new object to some expected type $T$, handle the run-time exception that may result if the class provided by the bytecode file does not actually match this type, and then go ahead and use it with type $T$.][同样，为了做任何有用的事，我们必须把新对象向下转换到某个期望的类型 $T$，处理字节码文件所提供的类实际上并不匹配该类型时可能引发的运行期异常，然后才能以类型 $T$ 使用它。]

#p2[To close the discussion of down-casts, a note about implementation is in order.][在结束向下转换的讨论之前，有必要就实现作一点说明。]

#bi[It seems, from the rules we have given, that including down-casts in a language involves adding all the machinery for typechecking to the runtime system.][从我们给出的规则看，把向下转换加入语言似乎意味着要把整套类型检查机制都加到运行时系统中。]

#bi[Worse, since values are typically represented differently at run time than inside the compiler (in particular, functions are compiled into bytecodes or native machine instructions), it appears that we will need to write a different typechecker for calculating the types needed in dynamic checks.][更糟的是，由于值在运行期的表示通常与编译器内部不同（特别是函数会被编译成字节码或本机机器指令），看起来我们还需要另写一个类型检查器来计算动态检查所需的类型。]

#bi[To avoid this, real languages combine down-casts with type tags—single-word tags (similar in some ways to ML’s datatype constructors and the variant tags in §11.10) that capture a run-time “residue” of compile-time types and that are sufficient to perform dynamic subtype tests.][为避免这一点，真实语言把向下转换与类型标签结合起来——类型标签是单字标签（在某些方面类似于 ML 的数据类型构造器与 §11.10 的变体标签），它捕获编译期类型在运行期的一种「残留」，足以执行动态子类型测试。]

#bi[Chapter 19 develops one instance of this mechanism in detail.][第 19 章将详细展开这一机制的一个实例。]

#subsec("", [Variants], [变体])

#p2[The subtyping rules for variants (cf. §11.10) are nearly identical to the ones for records; the only difference is that the width rule S-VariantWidth allows new variants to be added, not dropped, when moving from a subtype to a supertype.][变体的子类型化规则（参见 §11.10）与记录的规则几乎相同；唯一的差别是宽度规则 S-VariantWidth 在从子类型走向超类型时允许新增变体，而不是丢弃变体。]

#bi[The intuition is that a tagged expression $⟨ l = t ⟩$ belongs to a variant type $⟨ l_i : T_i^(i in 1..n) ⟩$ if its label $l$ is one of the possible labels $l_i$ listed in the type; adding more labels to this set decreases the information it gives us about its elements.][直觉是：带标签的表达式 $⟨ l = t ⟩$ 属于变体类型 $⟨ l_i : T_i^(i in 1..n) ⟩$，若它的标签 $l$ 是类型中列出的可能标签 $l_i$ 之一；向这个集合增加更多标签会减少类型就其元素提供给我们的信息。]

#bi[A singleton variant type $⟨ l_1 : T_1 ⟩$ tells us precisely what label its elements are tagged with; a two-variant type $⟨ l_1 : T_1, l_2 : T_2 ⟩$ tells us that its elements have either label $l_1$ or label $l_2$, etc.][单变体类型 $⟨ l_1 : T_1 ⟩$ 精确地告诉我们其元素带的是哪个标签；双变体类型 $⟨ l_1 : T_1, l_2 : T_2 ⟩$ 则告诉我们其元素的标签是 $l_1$ 或 $l_2$，如此等等。]

#bi[Conversely, when we use variant values, it is always in the context of a case statement, which must have one branch for each variant listed by the type—listing more variants just means forcing case statements to include some unnecessary extra branches.][反过来，当我们使用变体值时，总处在 case 语句的上下文中，而 case 语句必须为类型列出的每个变体提供一个分支——列出更多变体只是迫使 case 语句包含一些不必要的额外分支。]

#fig("assets/fig/fig_p219_0.png", [Figure 15-5: Variants and subtyping], [图 15-5：变体与子类型化], 100)

#p2[Another consequence of combining subtyping and variants is that we can drop the annotation from the tagging construct, writing just $⟨ l = t ⟩$ instead of $⟨ l = t ⟩$ $"as"$ $⟨ l_i : T_i^(i in 1..n) ⟩$, as we did in §11.10, and changing the typing rule for tagging so that it assigns $⟨ l_1 = t_1 ⟩$ the precise type $⟨ l_1 : T_1 ⟩$.][把子类型化与变体结合起来的另一个后果是：我们可以从打标签构造中去掉标注，只写 $⟨ l = t ⟩$，而不像 §11.10 那样写成 $⟨ l = t ⟩$ $"as"$ $⟨ l_i : T_i^(i in 1..n) ⟩$；并把打标签的定型规则改为赋予 $⟨ l_1 = t_1 ⟩$ 精确类型 $⟨ l_1 : T_1 ⟩$。]

#bi[We can then use subsumption plus S-VariantWidth to obtain any larger variant type.][然后我们就可用包含规则加 S-VariantWidth 得到任何更大的变体类型。]

#subsec("", [Lists], [列表])

#p2[We have seen a number of examples of covariant type constructors (records and variants, as well as function types, on their right-hand sides) and one contravariant constructor (arrow, on the left-hand side).][我们已经见过若干协变类型构造器的例子（记录与变体，以及函数类型的右侧），还有一个逆变构造器（箭头的左侧）。]

#bi[The $"List"$ constructor is also covariant: if we have a list whose elements have type $S_1$, and $S_1 <: T_1$, then we can safely regard our list as having elements of type $T_1$.][$"List"$ 构造器也是协变的：若有一个元素类型为 $S_1$ 的表，且 $S_1 <: T_1$，则我们可以安全地把该表的元素看作具有类型 $T_1$。]

#rule-box(
  label: "S-List",
  premises: (([$S_1 <: T_1$],),),
  conclusion: ([$"List" space S_1 <: "List" space T_1$],),
)

#subsec("", [References], [引用])

#p2[Not all type constructors are covariant or contravariant.][并非所有类型构造器都是协变或逆变的。]

#bi[The $"Ref"$ constructor, for example, must be taken to be invariant in order to preserve type safety.][例如，为保持类型安全，$"Ref"$ 构造器必须取为不变的。]

#rule-box(
  label: "S-Ref",
  premises: (([$S_1 <: T_1$], [$T_1 <: S_1$]),),
  conclusion: ([$"Ref" space S_1 <: "Ref" space T_1$],),
)

#bi[For $"Ref" space S_1$ to be a subtype of $"Ref" space T_1$, we demand that $S_1$ and $T_1$ be equivalent under the subtype relation—each a subtype of the other.][要使 $"Ref" space S_1$ 成为 $"Ref" space T_1$ 的子类型，我们要求 $S_1$ 与 $T_1$ 在子类型关系下等价——互为对方的子类型。]

#bi[This gives us the flexibility to reorder the fields of records under a $"Ref"$ constructor—for example, $"Ref" space {a:"Bool", b:"Nat"} <: "Ref" space {b:"Nat", a:"Bool"}$—but nothing more.][这使我们可以灵活地在 $"Ref"$ 构造器之下重排记录的字段——例如 $"Ref" space {a:"Bool", b:"Nat"} <: "Ref" space {b:"Nat", a:"Bool"}$——但也仅此而已。]

#p2[The reason for this very restrictive subtyping rule is that a value of type $"Ref" space T_1$ can be used in a given context in two different ways: for both reading $(!)$ and writing $(: =)$.][这条限制性极强的子类型化规则的理由是：类型为 $"Ref" space T_1$ 的值在给定上下文中可以以两种不同方式使用：既能读（$!$）又能写（$:=$）。]

#bi[When it is used for reading, the context expects to obtain a value of type $T_1$, so if the reference actually yields a value of type $S_1$ then we need $S_1 <: T_1$ to avoid violating the context’s expectations.][当它被用于读时，上下文期望得到一个类型为 $T_1$ 的值，所以若该引用实际产生的是类型为 $S_1$ 的值，我们就需要 $S_1 <: T_1$，以免违背上下文的期望。]

#bi[On the other hand, if the same reference cell is used for writing, then the new value provided by the context will have type $T_1$.][另一方面，若同一个引用单元被用于写，那么上下文提供的新值将具有类型 $T_1$。]

#bi[If the actual type of the reference is $"Ref" space S_1$, then someone else may later read this value and use it as an $S_1$; this will be safe only if $T_1 <: S_1$.][若该引用的实际类型是 $"Ref" space S_1$，那么其他人之后可能会读到这个值并把它当作 $S_1$ 使用；这只有在 $T_1 <: S_1$ 时才是安全的。]

#bi[#text(weight: "bold")[Exercise 15.5.2 [« 3]]: (1) Write a short program that will fail with a run-time type error (i.e., its evaluation will get stuck) if the first premise of S-Ref is dropped. (2) Write another program that will fail if the second premise is dropped. #h(1fr) □][#text(weight: "bold")[练习 15.5.2 [« 3]]：（1）写一个短程序，若去掉 S-Ref 的第一个前提，它就会因运行期类型错误而失败（即其求值会停滞）。（2）再写一个程序，若去掉第二个前提，它就会失败。#h(1fr) □]

#subsec("", [Arrays], [数组])

#p2[Clearly, the motivations behind the invariant subtyping rule for references also apply to arrays, since the operations on arrays include forms of both dereferencing and assignment.][显然，引用之不变子类型化规则背后的理由同样适用于数组，因为数组上的操作既包含解引用也包含赋值。]

#rule-box(
  label: "S-Array",
  premises: (([$S_1 <: T_1$], [$T_1 <: S_1$]),),
  conclusion: ([$"Array" space S_1 <: "Array" space T_1$],),
)

#p2[Interestingly, Java actually permits covariant subtyping of arrays:][有意思的是，Java 实际上允许数组的协变子类型化：]

#rule-box(
  premises: (([$S_1 <: T_1$],),),
  conclusion: ([$"Array" space S_1 <: "Array" space T_1 quad ("in Java syntax," space S_1 "[]" <: T_1 "[]")$ #h(2em) $"S-ArrayJava"$],),
)

#bi[This feature was originally introduced to compensate for the lack of parametric polymorphism in the typing of some basic operations such as copying parts of arrays, but is now generally considered a flaw in the language design, since it seriously affects the performance of programs involving arrays.][这一特性最初是为了弥补某些基本操作（如复制数组的一部分）在定型上缺少参数多态的缺陷，但现在一般被视为语言设计上的一个缺陷，因为它严重影响了涉及数组的程序的性能。]

#bi[The reason is that the unsound subtyping rule must be compensated with a run-time check on every assignment to any array, to make sure the value being written belongs to (a subtype of) the actual type of the elements of the array.][原因在于，这条不可靠的子类型化规则必须靠每次对数组赋值时的运行期检查来补偿，以确保被写入的值属于该数组元素的实际类型（或其子类型）。]

#bi[#text(weight: "bold")[Exercise 15.5.3 [« « « 3]]: Write a short Java program involving arrays that typechecks but fails (by raising an $"ArrayStoreException"$) at run time. #h(1fr) □][#text(weight: "bold")[练习 15.5.3 [« « « 3]]：写一个涉及数组的短 Java 程序，它能通过类型检查，但在运行期失败（引发 $"ArrayStoreException"$）。#h(1fr) □]

#subsec("", [References Again], [再谈引用])

#p2[A more refined analysis of references, first explored by Reynolds in the language Forsythe (1988), can be obtained by introducing two new type constructors, $"Source"$ and $"Sink"$.][对引用作更精细的分析——Reynolds 在语言 Forsythe（1988）中首次探索——可以通过引入两个新的类型构造器 $"Source"$ 与 $"Sink"$ 得到。]

#bi[Intuitively, $"Source" space T$ is thought of as a capability to read values of type $T$ from a cell (but which does not permit assignment), while $"Sink" space T$ is a capability to write to a cell.][直观上，$"Source" space T$ 被看作从某个单元读取类型 $T$ 的值的能力（但不允许赋值），而 $"Sink" space T$ 是向某个单元写入的能力。]

#bi[$"Ref" space T$ is a combination of these two capabilities, giving permission both to read and to write.][$"Ref" space T$ 是这两种能力的组合，既允许读也允许写。]

#p2[The typing rules for dereferencing and assignment (Figure 13-1) are modified so that they demand only the appropriate capability.][解引用与赋值的定型规则（图 13-1）被修改为只要求相应的能力。]

#rule-box(
  label: "T-Deref",
  premises: (([$Gamma | Sigma tack t_1 : "Source" space T_(11)$],),),
  conclusion: ([$Gamma | Sigma tack !t_1 : T_(11)$],),
)

#rule-box(
  label: "T-Assign",
  premises: (([$Gamma | Sigma tack t_1 : "Sink" space T_(11)$], [$Gamma | Sigma tack t_2 : T_(11)$]),),
  conclusion: ([$Gamma | Sigma tack t_1 := t_2 : "Unit"$],),
)

#p2[Now, if we have only the capability to read values from a cell and if these values are guaranteed to have type $S_1$, then it is safe to “downgrade” this to a capability to read values of type $T_1$, as long as $S_1$ is a subtype of $T_1$.][现在，若我们只有从某个单元读取值的能力，且这些值保证具有类型 $S_1$，那么只要 $S_1$ 是 $T_1$ 的子类型，就可以安全地把它「降级」为读取类型 $T_1$ 之值的能力。]

#bi[That is, the $"Source"$ constructor is covariant.][也就是说，$"Source"$ 构造器是协变的。]

#rule-box(
  label: "S-Source",
  premises: (([$S_1 <: T_1$],),),
  conclusion: ([$"Source" space S_1 <: "Source" space T_1$],),
)

#p2[Conversely, a capability to write values of type $S_1$ to a given cell can be downgraded to a capability to write values of some smaller type $T_1$: the $"Sink"$ constructor is contravariant.][反过来，向某个单元写入类型 $S_1$ 之值的能力，可以降级为写入某个更小类型 $T_1$ 之值的能力：$"Sink"$ 构造器是逆变的。]

#rule-box(
  label: "S-Sink",
  premises: (([$T_1 <: S_1$],),),
  conclusion: ([$"Sink" space S_1 <: "Sink" space T_1$],),
)

#p2[Finally, we express the intuition that $"Ref" space T_1$ is a combination of read and write capabilities by two subtyping rules that permit a $"Ref"$ to be downgraded to either a $"Source"$ or a $"Sink"$.][最后，我们用两条子类型化规则来表达「$"Ref" space T_1$ 是读能力与写能力的组合」这一直觉：它们允许把 $"Ref"$ 降级为 $"Source"$ 或 $"Sink"$。]

#rule-box(
  conclusion: (
    ([$"Ref" space T_1 <: "Source" space T_1$],),
    ([$"Ref" space T_1 <: "Sink" space T_1$],),
  ),
)

#subsec("", [Channels], [通道])

#p2[The same intuitions (and identical subtyping rules) form the basis for the treatment of channel types in recent concurrent programming languages such as Pict (Pierce and Turner, 2000; Pierce and Sangiorgi, 1993).][同样的直觉（以及相同的子类型化规则）构成了近期并发程序设计语言（如 Pict；Pierce 与 Turner，2000；Pierce 与 Sangiorgi，1993）中通道类型处理的基础。]

#bi[The key observation is that, from the point of view of typing, a communication channel behaves exactly like a reference cell: it can be used for both reading and writing, and, since it is difficult to determine statically which reads correspond to which writes, the only simple way to ensure type safety is to require that all the values passed along the channel must belong to the same type.][关键的观察是：从定型的角度看，通信通道的行为完全像一个引用单元：它既可用于读也可用于写；而且，由于难以静态判定哪些读对应哪些写，确保类型安全的唯一简单办法就是要求沿通道传递的所有值都必须属于同一类型。]

#bi[Now, if we pass someone only the capability to write to a given channel, then it is safe for them to pass this capability to someone else who promises to write values of a smaller type—the “output channel” type constructor is contravariant.][现在，若我们只把向某个通道写入的能力交给某人，那么他把这一能力转交给另一个承诺写入更小类型之值的人是安全的——「输出通道」类型构造器是逆变的。]

#bi[Similarly, if we pass just the capability to read from a channel, then this capability can safely be downgraded to a capability for reading values of any larger type—the “input channel” constructor is covariant.][同样，若我们只交出从通道读取的能力，那么这一能力可以安全地降级为读取任何更大类型之值的能力——「输入通道」构造器是协变的。]

#subsec("", [Base Types], [基本类型])

#p2[In a full-blown language with a rich set of base types, it is often convenient to introduce primitive subtype relations among these types.][在具有丰富基本类型集合的完整语言中，常常便于在这些类型之间引入原始的子类型关系。]

#bi[For example, in many languages the boolean values $"true"$ and $"false"$ are actually represented by the numbers $1$ and $0$.][例如，在许多语言中，布尔值 $"true"$ 与 $"false"$ 实际上是用数值 $1$ 与 $0$ 表示的。]

#bi[We can, if we like, expose this fact to the programmer by introducing a subtyping axiom $"Bool" <: "Nat"$.][只要愿意，我们可以通过引入子类型化公理 $"Bool" <: "Nat"$ 把这一事实暴露给程序员。]

#bi[Now we can write compact expressions like $5 times b$ instead of $"if" b "then" 5 "else" 0$.][这样我们就能写出像 $5 times b$ 这样紧凑的表达式，而不必写 $"if" b "then" 5 "else" 0$。]
#sec("15.6", [Coercion Semantics for Subtyping], [子类型化的强制转换语义])

#p2[Throughout this chapter, our intuition has been that subtyping is “semantically insignificant.”][本章通篇的直觉一直是：子类型化在「语义上无关紧要」。]

#bi[The presence of subtyping does not change the way programs are evaluated; rather, subtyping is just a way of obtaining additional flexibility in typing terms.][子类型化的存在并不改变程序的求值方式；子类型化只是为项的定型获得额外灵活性的一种手段。]

#bi[This interpretation is simple and natural, but it carries some performance penalties—particularly for numerical calculations and for accessing record fields—that may not be acceptable in high-performance implementations.][这种解释简单而自然，但它带来一些性能代价——特别是在数值计算与访问记录字段时——这些代价在高性能实现中可能不可接受。]

#bi[We sketch here an alternative coercion semantics and discuss some new issues that it, in its turn, raises.][这里我们勾勒一种替代的强制转换语义，并讨论它反过来带来的若干新问题。]

#bi[This section can be skipped if desired.][如有需要，本节可以跳过。]

#subsec("", [Problems with the Subset Semantics], [子集语义的问题])

#p2[As we saw in §15.5, it can be convenient to allow subtyping between different base types.][如 §15.5 所见，允许不同基本类型之间的子类型化可能很方便。]

#bi[But some “intuitively reasonable” inclusions between base types may have a detrimental effect on performance.][但基本类型之间某些「直觉上合理」的包含关系可能对性能有害。]

#bi[For example, suppose we introduce the axiom $"Int" <: "Float"$, so that integers can be used in floating-point calculations without writing explicit coercions—allowing us to write, for example, $4.5 + 6$ instead of $4.5 + "intToFloat"(6)$.][例如，假设我们引入公理 $"Int" <: "Float"$，使整数可以用在浮点计算中而不必写显式的强制转换——例如允许我们写 $4.5 + 6$ 而不写 $4.5 + "intToFloat"(6)$。]

#bi[Under the subset semantics, this implies that the set of integer values must literally be a subset of the set of floats.][在子集语义下，这意味着整数值的集合必须字面上是浮点值集合的子集。]

#bi[But, on most real machines, the concrete representations of integers and floats are entirely different: integers are usually represented in twos-complement form, while floats are divided up into mantissa, exponent, and sign, plus some special cases such as NaN (not-a-number).][但在大多数真实机器上，整数与浮点数的具体表示完全不同：整数通常用二进制补码表示，而浮点数则被划分为尾数、指数与符号，另加一些特殊情况如 NaN（非数）。]

#p2[To reconcile these representational differences with the subset semantics of subtyping, we can adopt a common tagged (or boxed) representation for numbers: an integer is represented as a machine integer plus a tag (either in a separate header word or in the high-order bits of the same word as the actual integer), and a float is represented as a machine float plus a different tag.][为了把这些表示上的差异与子类型化的子集语义调和起来，我们可以对数值采用统一的带标签（或装箱）表示：整数表示为机器整数加一个标签（标签既可放在单独的头部字中，也可放在与实际整数同一个字的高位），浮点数表示为机器浮点数加另一个不同的标签。]

#bi[The type $"Float"$ then refers to the entire set of tagged numbers (floats and ints), while $"Int"$ refers just to the tagged ints.][于是类型 $"Float"$ 指带标签数值（浮点数与整数）的整个集合，而 $"Int"$ 仅指带标签的整数。]

#p2[This scheme is not unreasonable: it corresponds to the representation strategy actually used in many modern language implementations, where the tag bits (or words) are also needed to support garbage collection.][这一方案并非不合理：它对应于许多现代语言实现实际采用的表示策略，其中标签位（或字）也是支持垃圾回收所需要的。]

#bi[The downside is that every primitive operation on numbers must actually be implemented as a tag check on the arguments, a few instructions to unbox the primitive numbers, one instruction for the actual operation, and a couple of instructions for re-boxing the result.][其缺点是：每个数值上的原始操作实际上都必须实现为对实参的标签检查、几条拆箱原始数值的指令、一条执行实际操作的指令，以及几条把结果重新装箱的指令。]

#bi[Clever compiler optimizations can eliminate some of this overhead, but, even with the best currently available techniques, it significantly degrades performance, especially in heavily numeric code such as graphical and scientific calculations.][聪明的编译器优化可以消除其中一部分开销，但即便采用当前可用的最佳技术，它仍会显著降低性能，尤其是在图形与科学计算这类高度数值化的代码中。]

#p2[A different performance problem arises when records are combined with subtyping—in particular, with the permutation rule.][当记录与子类型化结合——特别是与置换规则结合——时，会出现另一种性能问题。]

#bi[Our simple evaluation rule for field projection][我们关于字段投影的简单求值规则]

#rule-box(
  conclusion: ([${l_i = v_i}^(i in 1..n) . l_j -> v_j$],),
)

#bi[can be read as “search for $l_j$ among the labels of the record, and yield the associated value $v_j$.”][可以读作「在记录的标签中查找 $l_j$，并给出与之关联的值 $v_j$」。]

#bi[But, in a real implementation, we certainly do not want to perform a linear search at run time through the fields of the record to find the desired label.][但在真实实现中，我们当然不愿在运行期线性搜索记录的各个字段来寻找所需标签。]

#bi[In a language without subtyping (or with subtyping but without the permutation rule), we can do much better: if the label $l_j$ appears third in the type of the record, then we know statically that all run-time values with this type will have $l_j$ as their third field, so at run time we do not need to look at the labels at all (in fact, we can omit them completely from the run-time representation, effectively compiling records into tuples).][在没有子类型化（或有子类型化但没有置换规则）的语言中，我们可以做得好得多：若标签 $l_j$ 在记录类型中出现在第三位，则我们静态地知道该类型的所有运行期值都会把 $l_j$ 作为第三个字段，因此运行期根本不必查看标签（事实上可以把标签从运行期表示中完全省略，从而有效地把记录编译成元组）。]

#bi[To obtain the value of the $l_j$ field, we generate an indirect load through a register pointing to the start of the record, with a constant offset of 3 words.][为取得 $l_j$ 字段的值，我们生成一条经由指向记录起始处的寄存器的间接取数指令，偏移量是常数 3 个字。]

#bi[The presence of the permutation rule foils this technique, since knowing that some record value belongs to a type where $l_j$ appears as the third field tells us nothing at all, now, about where the $l_j$ field is actually stored in the record.][置换规则的存在破坏了这一技术：现在，知道某个记录值属于一个 $l_j$ 出现在第三位的类型，完全不能告诉我们 $l_j$ 字段实际存放在记录中的什么位置。]

#bi[Again, clever optimizations and run-time tricks can palliate this problem, but in general field projection can require some form of search at run time.][同样，聪明的优化与运行期技巧可以缓解这一问题，但一般来说，字段投影在运行期可能需要某种形式的查找。]

#subsec("", [Coercion Semantics], [强制转换语义])

#p2[We can address both of these problems by adopting a different semantics, in which we “compile away” subtyping by replacing it with run-time coercions.][通过采用另一种语义，我们可以同时解决这两个问题：把子类型化「编译掉」，用运行期强制转换来替代它。]

#bi[If an $"Int"$ is promoted to a $"Float"$ during typechecking, for example, then at run time we physically change this number’s representation from a machine integer to a machine float.][例如，若在类型检查期间把一个 $"Int"$ 提升为 $"Float"$，则在运行期我们实际地把这个数的表示从机器整数改为机器浮点数。]

#bi[Similarly, a use of the record permutation subtyping rule will be compiled into a piece of code that literally rearranges the order of the fields.][同样，对记录置换子类型化规则的一次使用将被编译成一段真正重排字段次序的代码。]

#bi[Primitive numeric operations and field accesses can now proceed without the overhead of unboxing or search.][这样，原始数值运算与字段访问就可以在没有拆箱或查找开销的情况下进行。]

#p2[Intuitively, the coercion semantics for a language with subtyping is expressed as a function that transforms terms from this language into a lower-level language without subtyping.][直观上，带子类型化语言的强制转换语义被表述为一个函数，它把该语言的项变换到不带子类型化的更低层语言中。]

#bi[Ultimately, the low-level language might be machine code for some concrete processor.][最终，这个低层语言可能是某个具体处理器的机器码。]

#bi[For purposes of illustration, however, we can keep the discussion on a more abstract level.][不过为便于说明，我们可以把讨论保持在更抽象的层面上。]

#bi[For the source language, we choose the one we have been using for most of the chapter—the simply typed lambda-calculus with subtyping and records.][源语言我们选用本章大部分篇幅一直在用的那个——带子类型化与记录的简单类型 lambda 演算。]

#bi[For the low-level target language, we choose the pure simply typed lambda-calculus with records and a $"Unit"$ type (which we use to interpret $"Top"$).][低层目标语言我们选用带记录与 $"Unit"$ 类型的纯简单类型 lambda 演算（我们用 $"Unit"$ 来解释 $"Top"$）。]

#p2[Formally, the compilation consists of three translation functions—one for types, one for subtyping, and one for typing.][形式地说，这种编译由三个翻译函数组成——一个用于类型，一个用于子类型化，一个用于定型。]

#bi[For types, the translation just replaces $"Top"$ with $"Unit"$.][对类型而言，翻译只是把 $"Top"$ 替换为 $"Unit"$。]

#bi[We write this function as $\[\[text(—)\]\]$.][我们把这个函数写作 $\[\[text(—)\]\]$。]

#rule-box(
  conclusion: (
    ([$\[\["Top"\]\] = "Unit"$],),
    ([$\[\[T_1 -> T_2\]\] = \[\[T_1\]\] -> \[\[T_2\]\]$],),
    ([$\[\[{l_i : T_i}^(i in 1..n)\]\] = {l_i : \[\[T_i\]\]}^(i in 1..n)$],),
  ),
)

#bi[For example, $\[\["Top" -> {a:"Top", b:"Top"}\]\] = "Unit" -> {a:"Unit", b:"Unit"}$.][例如 $\[\["Top" -> {a:"Top", b:"Top"}\]\] = "Unit" -> {a:"Unit", b:"Unit"}$。]

#bi[(The other translations will also be written $\[\[text(—)\]\]$; the context will always make it clear which one we are talking about.)][（其他翻译也用 $\[\[text(—)\]\]$ 书写；语境总能使我们清楚所指的是哪一个。）]

#p2[To translate a term, we need to know where subsumption is used in typechecking it, since these are the places where run-time coercions will be inserted.][要翻译一个项，我们需要知道在它的类型检查中哪些地方用到了包含规则，因为这些正是将要插入运行期强制转换的地方。]

#bi[One convenient way of formalizing this observation is to give the translation as a function on derivations of typing statements.][把这一观察形式化的一个方便做法，是把翻译给成定型陈述之推导上的函数。]

#bi[Similarly, to generate a coercion function transforming values of type $S$ to type $T$, we need to know not just that $S$ is a subtype of $T$, but also why.][同样，要生成把类型 $S$ 的值变换为类型 $T$ 的值的强制转换函数，我们不仅需要知道 $S$ 是 $T$ 的子类型，还需要知道为什么。]

#bi[We accomplish this by generating coercions from subtyping derivations.][我们通过从子类型化推导生成强制转换来做到这一点。]

#p2[A little notation for naming derivations is needed to formalize the translations.][为形式化这些翻译，需要一点为推导命名的记号。]

#bi[Write $C :: S <: T$ to mean “$C$ is a subtyping derivation tree whose conclusion is $S <: T$.”][写 $C :: S <: T$ 表示「$C$ 是一个结论为 $S <: T$ 的子类型化推导树」。]

#bi[Similarly, write $D :: Gamma tack t : T$ to mean “$D$ is a typing derivation whose conclusion is $Gamma tack t : T$.”][同样，写 $D :: Gamma tack t : T$ 表示「$D$ 是一个结论为 $Gamma tack t : T$ 的定型推导」。]

#p2[Let us look first at the function that, given a derivation $C$ for the subtyping statement $S <: T$, generates a coercion $\[\[C\]\]$.][先来看这个函数：给定子类型化陈述 $S <: T$ 的推导 $C$，它生成一个强制转换 $\[\[C\]\]$。]

#bi[This coercion is nothing but a function (in the target language of the translation, $lambda_arrow.r$) from type $\[\[S\]\]$ to type $\[\[T\]\]$.][这个强制转换不过是（在翻译的目标语言 $lambda_arrow.r$ 中）从类型 $\[\[S\]\]$ 到类型 $\[\[T\]\]$ 的一个函数。]

#bi[The definition goes by cases on the final rule used in $C$.][定义按 $C$ 中最后使用的规则分情形给出。]

#rule-box(
  conclusion: (
    ([$T <: T space "S-Refl"$], [$\[\[C\]\] = lambda x : \[\[T\]\] . x$]),
    ([$S <: "Top" space "S-Top"$], [$\[\[C\]\] = lambda x : \[\[S\]\] . "unit"$]),
    ([$C_1 :: S <: U$], [$C_2 :: U <: T$]),
    ([$S <: T space "S-Trans"$], [$\[\[C\]\] = lambda x : \[\[S\]\] . \[\[C_2\]\](\[\[C_1\]\] space x)$]),
    ([$C_1 :: T_1 <: S_1$], [$C_2 :: S_2 <: T_2$]),
    ([$S_1 -> S_2 <: T_1 -> T_2 space "S-Arrow"$], [$\[\[C\]\] = lambda f : \[\[S_1 -> S_2\]\] . lambda x : \[\[T_1\]\] . \[\[C_2\]\](f(\[\[C_1\]\] space x))$]),
    ([${l_i : T_i}^(i in 1..n+k) <: {l_i : T_i}^(i in 1..n) space "S-RcdWidth"$], [$\[\[C\]\] = lambda r : {l_i : \[\[T_i\]\]}^(i in 1..n+k) . {l_i = r.l_i}^(i in 1..n)$]),
    ([$"for each" i$], [$C_i :: S_i <: T_i$]),
    ([${l_i : S_i}^(i in 1..n) <: {l_i : T_i}^(i in 1..n) space "S-RcdDepth"$], [$\[\[C\]\] = lambda r : {l_i : \[\[S_i\]\]}^(i in 1..n) . {l_i = \[\[C_i\]\](r.l_i)}^(i in 1..n)$]),
    ([${k_j : S_j}^(j in 1..n) "perm. of" {l_i : T_i}^(i in 1..n) space "S-RcdPerm"$], [$\[\[C\]\] = lambda r : {k_j : \[\[S_j\]\]}^(j in 1..n) . {l_i = r.l_i}^(i in 1..n)$]),
  ),
)

#thm("Lemma", "引理", "15.6.1", "", "")

#bi[If $C :: S <: T$, then $tack \[\[C\]\] : \[\[S\]\] -> \[\[T\]\]$. #h(1fr) □][若 $C :: S <: T$，则 $tack \[\[C\]\] : \[\[S\]\] -> \[\[T\]\]$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on $C$. #h(1fr) □][*证明：*对 $C$ 作直接归纳。#h(1fr) □]

#p2[Typing derivations are translated in a similar way.][定型推导以类似方式翻译。]

#bi[If $D$ is a derivation of the statement $Gamma tack t : T$, then its translation $\[\[D\]\]$ is a target-language term of type $\[\[T\]\]$.][若 $D$ 是陈述 $Gamma tack t : T$ 的推导，则其翻译 $\[\[D\]\]$ 是一个类型为 $\[\[T\]\]$ 的目标语言项。]

#bi[This translation function is often called the Penn translation, after the group at the University of Pennsylvania that first studied it (Breazu-Tannen, Coquand, Gunter, and Scedrov, 1991).][这个翻译函数常被称为 Penn 翻译，得名于宾夕法尼亚大学最早研究它的那个小组（Breazu-Tannen、Coquand、Gunter 与 Scedrov，1991）。]

#rule-box(
  conclusion: (
    ([$x : T in Gamma$], [$D :: Gamma tack x : T space "T-Var"$], [$\[\[D\]\] = x$]),
    ([$D_2 :: Gamma, x : T_1 tack t_2 : T_2$], [$Gamma tack lambda x : T_1 . t_2 : T_1 -> T_2 space "T-Abs"$], [$\[\[D\]\] = lambda x : \[\[T_1\]\] . \[\[D_2\]\]$]),
    ([$D_1 :: Gamma tack t_1 : T_(11) -> T_(12)$], [$D_2 :: Gamma tack t_2 : T_(11)$], [$Gamma tack t_1 space t_2 : T_(12) space "T-App"$]),
    ([$$], [$\[\[D\]\] = \[\[D_1\]\] space \[\[D_2\]\]$]),
    ([$"for each" i$], [$D_i :: Gamma tack t_i : T_i$], [$Gamma tack {l_i = t_i}^(i in 1..n) : {l_i : T_i}^(i in 1..n) space "T-Rcd"$]),
    ([$$], [$\[\[D\]\] = {l_i = \[\[D_i\]\]}^(i in 1..n)$]),
    ([$D_1 :: Gamma tack t_1 : {l_i : T_i}^(i in 1..n)$], [$Gamma tack t_1 . l_j : T_j space "T-Proj"$], [$\[\[D\]\] = \[\[D_1\]\] . l_j$]),
    ([$D :: Gamma tack t : S$], [$C :: S <: T$], [$Gamma tack t : T space "T-Sub"$], [$\[\[D\]\] = \[\[C\]\] space \[\[D\]\]$]),
  ),
)

#thm("Theorem", "定理", "15.6.2", "", "")

#bi[If $D :: Gamma tack t : T$, then $\[\[Gamma\]\] tack \[\[D\]\] : \[\[T\]\]$, where $\[\[Gamma\]\]$ is the pointwise extension of the type translation to contexts: $\[\[emptyset\]\] = emptyset$ and $\[\[Gamma, x : T\]\] = \[\[Gamma\]\], x : \[\[T\]\]$. #h(1fr) □][若 $D :: Gamma tack t : T$，则 $\[\[Gamma\]\] tack \[\[D\]\] : \[\[T\]\]$，其中 $\[\[Gamma\]\]$ 是把类型翻译逐点扩充到类型上下文的结果：$\[\[emptyset\]\] = emptyset$ 且 $\[\[Gamma, x : T\]\] = \[\[Gamma\]\], x : \[\[T\]\]$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on $D$, using Lemma 15.6.1 for the T-Sub case. #h(1fr) □][*证明：*对 $D$ 作直接归纳，T-Sub 情形使用引理 15.6.1。#h(1fr) □]

#p2[Having defined these translations, we can drop the evaluation rules for the high-level language with subtyping, and instead evaluate terms by typechecking them (using the high-level typing and subtyping rules), translating their typing derivations to the low-level target language, and then using the evaluation relation of this language to obtain their operational behavior.][定义了这些翻译之后，我们就可以丢弃带子类型化的高层语言的求值规则，改为这样来求值项：先（用高层的定型规则与子类型化规则）对它们作类型检查，再把它们的定型推导翻译到低层目标语言，然后用该语言的求值关系得到它们的操作行为。]

#bi[This strategy is actually used in some high-performance implementations of languages with subtyping, such as the Yale compiler group’s experimental Java compiler (League, Shao, and Trifonov, 1999; League, Trifonov, and Shao, 2001).][这一策略实际上用于某些带子类型化语言的高性能实现中，例如耶鲁编译器小组的实验性 Java 编译器（League、Shao 与 Trifonov，1999；League、Trifonov 与 Shao，2001）。]

#bi[#text(weight: "bold")[Exercise 15.6.3 [« « « 3]]: Modify the translations above to use simply typed lambda-calculus with tuples (instead of records) as a target language. Check that Theorem 15.6.2 still holds. #h(1fr) □][#text(weight: "bold")[练习 15.6.3 [« « « 3]]：修改上面的翻译，改用带元组的简单类型 lambda 演算（而不是记录）作为目标语言。验证定理 15.6.2 仍然成立。#h(1fr) □]

#subsec("", [Coherence], [融贯性])

#p2[When we give a coercion semantics for a language with subtyping, there is a potential pitfall that we need to be careful to avoid.][当我们为带子类型化的语言给出强制转换语义时，有一个需要小心避免的潜在陷阱。]

#bi[Suppose, for example, that we extend the present language with the base types $"Int"$, $"Bool"$, $"Float"$, and $"String"$.][例如，假设我们用基本类型 $"Int"$、$"Bool"$、$"Float"$ 与 $"String"$ 扩充当前语言。]

#bi[The following primitive coercions might all be useful:][下面这些原始强制转换可能都有用：]

#rule-box(
  conclusion: (
    ([$\[\["Bool" <: "Int"\]\] = lambda b : "Bool" . "if" b "then" 1 "else" 0$],),
    ([$\[\["Int" <: "String"\]\] = "intToString"$],),
    ([$\[\["Bool" <: "Float"\]\] = lambda b : "Bool" . "if" b "then" 1.0 "else" 0.0$],),
    ([$\[\["Float" <: "String"\]\] = "floatToString"$],),
  ),
)

#bi[The functions $"intToString"$ and $"floatToString"$ are primitives that construct string representations of numbers.][函数 $"intToString"$ 与 $"floatToString"$ 是构造数值之字符串表示的原始函数。]

#bi[For the sake of the example, suppose that $"intToString"(1) = “1”$, while $"floatToString"(1.0) = “1.000”$.][为这个例子起见，假设 $"intToString"(1) = “1”$，而 $"floatToString"(1.0) = “1.000”$。]

#p2[Now, suppose we are asked to evaluate the term][现在，假设要求我们求值项]

#rule-box(
  conclusion: ([$(lambda x : "String" . x) space "true" ;$],),
)

#bi[using the coercion semantics.][使用强制转换语义。]

#bi[This term is typable, given the axioms above for the primitive types.][给定上面关于基本类型的公理，这个项是可定型的。]

#bi[In fact, it is typable in two distinct ways: we can either use subsumption to promote $"Bool"$ to $"Int"$ and then to $"String"$, to show that $"true"$ is an appropriate argument to a function of type $"String" -> "String"$, or we can promote $"Bool"$ to $"Float"$ and then to $"String"$.][事实上它以两种不同方式可定型：我们可以用包含规则把 $"Bool"$ 提升为 $"Int"$、再提升为 $"String"$，以表明 $"true"$ 是类型为 $"String" -> "String"$ 的函数的合适实参；也可以把 $"Bool"$ 提升为 $"Float"$、再提升为 $"String"$。]

#bi[But if we translate these derivations into $lambda_arrow.r$, we get different behaviors.][但若把这些推导翻译到 $lambda_arrow.r$ 中，我们得到的行为不同。]

#bi[If we coerce $"true"$ to type $"Int"$, we get $1$, from which $"intToString"$ yields the string “1”.][若把 $"true"$ 强制转换到类型 $"Int"$，得到 $1$，再由 $"intToString"$ 得到字符串 “1”。]

#bi[But if we instead coerce $"true"$ to a float and then, using $"floatToString"$, to a $"String"$ (following the structure of a typing derivation in which $"true" : "String"$ is proved by going via $"Float"$), we obtain “1.000”.][但若改为把 $"true"$ 强制转换为浮点数，再用 $"floatToString"$ 转换为 $"String"$（即沿着一条经由 $"Float"$ 证明 $"true" : "String"$ 的定型推导的结构），我们得到 “1.000”。]

#bi[But “1” and “1.000” are very different strings: they do not even have the same length.][可是 “1” 与 “1.000” 是颇为不同的字符串：它们连长度都不一样。]

#bi[In other words, the choice of how to prove $tack (lambda x : "String" . x) space "true" : "String"$ affects the way the translated program behaves!][换句话说，如何证明 $tack (lambda x : "String" . x) space "true" : "String"$ 这一选择会影响翻译后程序的行为！]

#bi[But this choice is completely internal to the compiler—the programmer writes only terms, not derivations—so we have designed a language in which programmers cannot control or even predict the behavior of the programs they write.][但这一选择完全是编译器内部的——程序员只写项，不写推导——于是我们设计出的语言里，程序员无法控制、甚至无法预测自己所写程序的行为。]

#p2[The appropriate response to such problems is to impose an additional requirement, called coherence, on the definition of the translation functions.][对这类问题的恰当回应，是对翻译函数的定义施加一项额外要求，称为融贯性。]

#thm("Definition", "定义", "15.6.4", "", "")

#bi[A translation $\[\[text(—)\]\]$ from typing derivations in one language to terms in another is coherent if, for every pair of derivations $D_1$ and $D_2$ with the same conclusion $Gamma tack t : T$, the translations $\[\[D_1\]\]$ and $\[\[D_2\]\]$ are behaviorally equivalent terms of the target language. #h(1fr) □][一个把一种语言的定型推导翻译为另一种语言的项的翻译 $\[\[text(—)\]\]$ 称为融贯的，若对任何一对具有相同结论 $Gamma tack t : T$ 的推导 $D_1$ 与 $D_2$，翻译 $\[\[D_1\]\]$ 与 $\[\[D_2\]\]$ 都是目标语言中行为等价的项。#h(1fr) □]

#p2[In particular, the translations given above (with no base types) are coherent.][特别地，上面给出的翻译（不含基本类型）是融贯的。]

#bi[To recover coherence when we consider base types (with the axioms above), it suffices to change the definition of the $"floatToString"$ primitive so that $"floatToString"(0.0) = “0”$ and $"floatToString"(1.0) = “1”$.][当考虑基本类型（以及上面的公理）时，要恢复融贯性，只需修改 $"floatToString"$ 原始函数的定义，使 $"floatToString"(0.0) = “0”$ 且 $"floatToString"(1.0) = “1”$。]

#p2[Proving coherence, especially for more complex languages, can be a tricky business.][证明融贯性——特别是对更复杂的语言——可能是件棘手的事。]

#bi[See Reynolds (1980), Breazu-Tannen et al. (1991), Curien and Ghelli (1992), and Reynolds (1991).][参见 Reynolds（1980）、Breazu-Tannen 等（1991）、Curien 与 Ghelli（1992）以及 Reynolds（1991）。]

#sec("15.7", [Intersection and Union Types], [交类型与并类型])

#p2[A powerful refinement of the subtype relation can be obtained by adding an intersection operator to the language of types.][在类型语言中加入交算子，可以得到子类型关系的一种强有力的精细化。]

#bi[Intersection types were invented by Coppo, Dezani, Sallé, and Pottinger (Coppo and Dezani-Ciancaglini, 1978; Coppo, Dezani-Ciancaglini, and Sallé, 1979; Pottinger, 1980).][交类型由 Coppo、Dezani、Sallé 与 Pottinger 发明（Coppo 与 Dezani-Ciancaglini，1978；Coppo、Dezani-Ciancaglini 与 Sallé，1979；Pottinger，1980）。]

#bi[Accessible introductions can be found in Reynolds (1988, 1998b), Hindley (1992), and Pierce (1991b).][通俗易懂的入门介绍可见 Reynolds（1988，1998b）、Hindley（1992）与 Pierce（1991b）。]

#p2[The inhabitants of the intersection type $T_1 and T_2$ are terms belonging to both $T_1$ and $T_2$—that is, $T_1 and T_2$ is an order-theoretic meet (greatest lower bound) of $T_1$ and $T_2$.][交类型 $T_1 and T_2$ 的居留者是属于 $T_1$ 又属于 $T_2$ 的项——也就是说，$T_1 and T_2$ 是 $T_1$ 与 $T_2$ 在序论意义下的交（最大下界）。]

#bi[This intuition is captured by three new subtyping rules.][这一直觉由三条新的子类型化规则捕捉。]

#rule-box(
  conclusion: (
    ([$T_1 and T_2 <: T_1 space "S-Inter1"$],),
    ([$T_1 and T_2 <: T_2 space "S-Inter2"$],),
    ([$S <: T_1$], [$S <: T_2$], [$S <: T_1 and T_2 space "S-Inter3"$]),
  ),
)

#bi[One additional rule allows a natural interaction between intersection and arrow types.][还有一条规则使交类型与箭头类型之间产生自然的交互。]

#rule-box(
  conclusion: ([$S -> T_1 and S -> T_2 <: S -> (T_1 and T_2)$],),
)

#bi[The intuition behind this rule is that, if we know a term has the function types $S -> T_1$ and $S -> T_2$, then we can certainly pass it an $S$ and expect to get back both a $T_1$ and a $T_2$.][这条规则背后的直觉是：若我们知道某个项具有函数类型 $S -> T_1$ 与 $S -> T_2$，那么我们当然可以传给它一个 $S$，并期望同时得到 $T_1$ 与 $T_2$。]

#p2[The power of intersection types is illustrated by the fact that, in a call-by-name variant of the simply typed lambda-calculus with subtyping and intersections, the set of untyped lambda-terms that can be assigned types is exactly the set of normalizing terms—i.e., a term is typable iff its evaluation terminates!][交类型的力量可由下述事实说明：在带子类型化与交类型的简单类型 lambda 演算的按名调用变体中，可被赋予类型的无类型 lambda 项集合恰好就是规范化项的集合——也就是说，一个项可定型当且仅当其求值终止！]

#bi[This immediately implies that the type reconstruction problem (see Chapter 22) for calculi with intersections is undecidable.][这立刻意味着带交类型的演算的类型重构问题（见第 22 章）是不可判定的。]

#p2[More pragmatically, the interest of intersection types is that they support a form of finitary overloading.][更实际地说，交类型的价值在于它们支持一种有限重载。]

#bi[For example, we might assign the type $(("Nat" -> "Nat" -> "Nat") and ("Float" -> "Float" -> "Float"))$ to an addition operator that can be used on both natural numbers and floats (using tag bits in the runtime representation of its arguments, for example, to select the correct instruction).][例如，我们可以把类型 $(("Nat" -> "Nat" -> "Nat") and ("Float" -> "Float" -> "Float"))$ 赋予一个加法算子，使它既能用于自然数又能用于浮点数（例如利用其实参运行期表示中的标签位来选择正确的指令）。]

#p2[Unfortunately, the power of intersection types raises some difficult pragmatic issues for language designers.][不幸的是，交类型的力量给语言设计者带来了一些棘手的实际问题。]

#bi[So far, only one full-scale language, Forsythe (Reynolds, 1988), has included intersections in their most general form.][迄今为止，只有一种完整的语言——Forsythe（Reynolds，1988）——以最一般的形式包含了交类型。]

#bi[A restricted form known as refinement types may prove more manageable (Freeman and Pfenning, 1991; Pfenning, 1993b; Davies, 1997).][一种称为精化类型的受限形式可能更易于驾驭（Freeman 与 Pfenning，1991；Pfenning，1993b；Davies，1997）。]

#p2[The dual notion of union types, $T_1 or T_2$, also turns out to be quite useful.][对偶的概念并类型 $T_1 or T_2$ 也相当有用。]

#bi[Unlike sum and variant types (which, confusingly, are sometimes also called “unions”), $T_1 or T_2$ denotes the ordinary union of the set of values belonging to $T_1$ and the set of values belonging to $T_2$, with no added tag to identify the origin of a given element.][与和类型及变体类型（令人困惑的是，它们有时也被称为「并」）不同，$T_1 or T_2$ 表示属于 $T_1$ 的值集合与属于 $T_2$ 的值集合的普通并集，不附加任何标签来标识某个元素的来源。]

#bi[Thus, $"Nat" or "Nat"$ is actually just another name for $"Nat"$.][因此，$"Nat" or "Nat"$ 其实只是 $"Nat"$ 的另一个名字。]

#bi[Non-disjoint union types have long played an important role in program analysis (Palsberg and Pavlopoulou, 1998), but have featured in few programming languages (notably Algol 68; cf. van Wijngaarden et al., 1975); recently, though, they are increasingly being applied in the context of type systems for processing of “semistructured” database formats such as XML (Buneman and Pierce, 1998; Hosoya, Vouillon, and Pierce, 2001).][非不相交的并类型在程序分析中早已扮演重要角色（Palsberg 与 Pavlopoulou，1998），但只在少数程序设计语言中出现过（尤其是 Algol 68；参见 van Wijngaarden 等，1975）；不过近来，它们越来越多地被应用于处理「半结构化」数据库格式（如 XML）的类型系统之中（Buneman 与 Pierce，1998；Hosoya、Vouillon 与 Pierce，2001）。]

#p2[The main formal difference between disjoint and non-disjoint union types is that the latter lack any kind of case construct: if we know only that a value $v$ has type $T_1 or T_2$, then the only operations we can safely perform on $v$ are ones that make sense for both $T_1$ and $T_2$.][不相交并类型与非不相交并类型的主要形式差别在于：后者缺少任何形式的 case 构造——若我们只知道某个值 $v$ 具有类型 $T_1 or T_2$，那么能对 $v$ 安全执行的唯一一类操作，就是对 $T_1$ 与 $T_2$ 都有意义的操作。]

#bi[(For example, if $T_1$ and $T_2$ are records, it makes sense to project $v$ on their common fields.)][（例如，若 $T_1$ 与 $T_2$ 都是记录，把 $v$ 投影到它们的公共字段上是有意义的。）]

#bi[The untagged union type in C is a source of type safety violations precisely because it ignores this restriction, allowing any operation on an element of $T_1 or T_2$ that makes sense for either $T_1$ or $T_2$.][C 语言中的无标签联合类型正是由于无视这一限制，才成为类型安全性破坏的根源：它允许对 $T_1 or T_2$ 的元素执行任何对 $T_1$ 或对 $T_2$ 有意义的操作。]

#sec("15.8", [Notes], [注记])

#p2[The idea of subtyping in programming languages goes back to the 1960s, in Simula (Birtwistle, Dahl, Myhrhaug, and Nygaard, 1979) and its relatives.][程序设计语言中子类型化的思想可以追溯到 1960 年代的 Simula（Birtwistle、Dahl、Myhrhaug 与 Nygaard，1979）及其亲属语言。]

#bi[The first formal treatments are due to Reynolds (1980) and Cardelli (1984).][最早的形式化处理归功于 Reynolds（1980）与 Cardelli（1984）。]

#p2[The typing and—especially—subtyping rules dealing with records are somewhat heavier than most of the other rules we have seen, involving either variable numbers of premises (one for each field) or additional mechanisms like permutations on the indices of fields.][处理记录的定型规则——尤其是子类型化规则——比我们见过的大多数其他规则都要笨重一些，它们要么涉及数目可变的前提（每个字段一个），要么涉及诸如字段下标置换之类的额外机制。]

#bi[There are many other ways of writing these rules, but all either suffer from similar complexity or else avoid it by introducing informal conventions (e.g., ellipsis: “$l_1 : T_1 ... l_n : T_n$”).][这些规则还有许多别的写法，但全都有类似的复杂性，或者靠引入非形式的约定来回避它（例如省略号：「$l_1 : T_1 ... l_n : T_n$」）。]

#bi[Frustration with this state of affairs led Cardelli and Mitchell to develop their calculus of Operations on Records (1991), in which the macro operation of creating a multi-field record is broken down into a basic empty record value plus an operation for adding a single field at a time.][对这种状况的不满促使 Cardelli 与 Mitchell 发展了他们的记录运算演算（1991）：其中把创建多字段记录这一宏操作分解为一个基本的空记录值，外加一个每次添加单个字段的操作。]

#bi[Additional operations such as in-place field update and record concatenation (Harper and Pierce, 1991) can also be considered in this setting.][原地字段更新与记录拼接（Harper 与 Pierce，1991）等额外操作也可以在这一框架中考虑。]

#bi[The typing rules for these operations become rather subtle, especially in the presence of parametric polymorphism, so most language designers prefer to stick with ordinary records.][这些操作的定型规则变得相当微妙，特别是在有参数多态的情况下，所以大多数语言设计者宁愿沿用普通记录。]

#bi[Nevertheless, Cardelli and Mitchell’s system remains an important conceptual landmark.][尽管如此，Cardelli 与 Mitchell 的系统仍然是一个重要的概念里程碑。]

#bi[An alternative treatment of records based on row-variable polymorphism has been developed by Wand (1987, 1988, 1989b), Rémy (1990, 1989, 1992), and others, and forms the basis for the object-oriented features of OCaml (Rémy and Vouillon, 1998; Vouillon, 2000).][Wand（1987，1988，1989b）、Rémy（1990，1989，1992）等人发展了另一种基于行变量多态的记录处理方式，它构成了 OCaml 面向对象特性的基础（Rémy 与 Vouillon，1998；Vouillon，2000）。]

#epigraph[The fundamental problem addressed by a type theory is to insure that programs have meaning. The fundamental problem caused by a type theory is that meaningful programs may not have meanings ascribed to them. The quest for richer type systems results from this tension. — Mark Mannasse][类型理论所处理的核心问题，是确保程序具有意义。类型理论所造成的核心问题，是富有意义的程序可能无法被赋予意义。对更丰富类型系统的追求，正源于这一张力。—— Mark Mannasse]
