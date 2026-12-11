#import "../template.typ": *

#chapter("29", [Type Operators and Kinding], [类型算子与定类])

#p2[In previous chapters, we have often made use of abbreviations like][在前面的各章中，我们常常使用这样的缩写：]

#rule-box(
  premises: (),
  conclusion: (([$"CBool" = forall X . X -> X -> X ;$],),),
)

#bi[and][以及]

#rule-box(
  premises: (),
  conclusion: (([$"Pair" Y Z = forall X . (Y -> Z -> X) -> X ;$],),),
)

#bi[to make examples easier to read, writing $lambda x : "Pair Nat Bool" . x$, for instance, instead of the more cumbersome $lambda x : forall X . ("Nat" -> "Bool" -> X) -> X . x$.][为的是让例子更易读：例如写 $lambda x : "Pair Nat Bool" . x$，而不是更笨重的 $lambda x : forall X . ("Nat" -> "Bool" -> X) -> X . x$。]

#p2[$"CBool"$ is a simple abbreviation; when we see it in an example, we should just replace it by the right-hand side of its definition.][$"CBool"$ 是一个简单缩写；在例子里见到它时，直接把它替换成其定义右端即可。]

#bi[$"Pair"$, on the other hand, is a parametric abbreviation; when we encounter $"Pair" thin S thin T$, we must substitute the actual types $S$ and $T$ for the parameters $Y$ and $Z$ in its definition.][另一方面，$"Pair"$ 是一个参数化缩写；当我们遇到 $"Pair" thin S thin T$ 时，必须把实际的类型 $S$ 与 $T$ 替换到其定义中的参数 $Y$ 与 $Z$ 上。]

#bi[In other words, abbreviations like $"Pair"$ give us an informal notation for defining functions at the level of type expressions.][换句话说，像 $"Pair"$ 这样的缩写为我们提供了一种非形式的记号，用来在类型表达式的层面上定义函数。]

#p2[We have also used type-level expressions like $"Array" T$ and $"Ref" T$ involving the type constructors $"Array"$ and $"Ref"$.][我们还使用过像 $"Array" T$ 与 $"Ref" T$ 这样的类型层表达式，其中涉及类型构造器 $"Array"$ 与 $"Ref"$。]

#bi[Although these type constructors are built into the language, rather than being defined by the programmer, they are also a form of functions at the level of types.][尽管这些类型构造器是语言内建的，而不是由程序员定义的，它们同样是在类型层面上的一类函数。]

#bi[We can view $"Ref"$, for example, as a function that, for each type $T$, yields the type of reference cells containing an element of $T$.][例如，我们可以把 $"Ref"$ 看作一个函数：对每个类型 $T$，它给出存放 $T$ 类型元素的引用单元的类型。]

#p2[Our task in this and the next two chapters is to treat these type-level functions, collectively called type operators, more formally.][本章以及接下来的两章，任务是把这些类型层面的函数（统称类型算子）处理得更加形式化。]

#bi[In this chapter, we introduce basic mechanisms of abstraction and application at the level of types, along with a precise definition of when two type expressions should be regarded as equivalent and a well-formedness relation, called kinding, that prevents us from writing nonsensical type expressions.][本章引入类型层面上抽象与应用的基本机制，并给出两件事的精确定义：两个类型表达式何时应视为等价，以及一个称为定类的良构性关系——它阻止我们写出无意义的类型表达式。]

#bi[Chapter 30 goes a step further and treats type operators as first-class citizens—i.e., as entities that can be passed as arguments to functions; that chapter introduces the well-known System $F_omega$, generalizing the quantification over types in System F (Chapter 23) to higher-order quantification over type operators.][第 30 章更进一步，把类型算子当作一等公民——即可以作为参数传给函数的实体；那一章引入著名的 System $F_omega$，把 System F（第 23 章）中对类型的量化推广为对类型算子的高阶量化。]

#bi[Chapter 31 considers the combination of type operators, higher-order quantification, and subtyping.][第 31 章考虑类型算子、高阶量化与子类型化的组合。]

#sec("29.1", [Intuitions], [直观])

#p2[To study functions at the level of types, the first thing we need is some notation for abstraction and application.][要研究类型层面的函数，首先需要某种表示抽象与应用的记号。]

#bi[It is standard practice to use the same notations for these as for abstraction and application at the level of terms, indicating abstraction by $lambda$ and application by juxtaposition.][通行的做法是沿用项层面上表示抽象与应用的记号：用 $lambda$ 表示抽象，用并置表示应用。]

#bi[For example, we write $lambda X . {a : X, b : X}$ for the function that, given a type $T$, yields the record type ${a : T, b : T}$.][例如，我们用 $lambda X . {a : X, b : X}$ 表示这样的函数：给定类型 $T$，它给出记录类型 ${a : T, b : T}$。]

#bi[The application of this function to the argument $"Bool"$ is written $(lambda X . {a : X, b : X}) "Bool"$.][把这个函数应用到参数 $"Bool"$ 上，写作 $(lambda X . {a : X, b : X}) "Bool"$。]

#p2[Like ordinary functions, type functions with multiple arguments can be built from one-argument functions by currying.][与普通函数一样，带多个参数的类型函数可以由单参数函数通过柯里化构造出来。]

#bi[For example, the type expression $lambda Y . lambda Z . forall X . (Y -> Z -> X) -> X$ represents a two-argument function—or, strictly speaking, a one-argument function that, when applied to a type $S$, yields another one-argument function that, when applied to a type $T$, yields the type $forall X . (S -> T -> X) -> X$.][例如，类型表达式 $lambda Y . lambda Z . forall X . (Y -> Z -> X) -> X$ 表示一个二元函数——或者严格地说，表示一个一元函数：把它应用到类型 $S$ 上，得到一个一元函数；再把后者应用到类型 $T$ 上，就得到类型 $forall X . (S -> T -> X) -> X$。]

#p2[We will continue to use informal abbreviations for long type expressions, including type operators.][对于冗长的类型表达式（包括类型算子），我们仍将继续使用非形式的缩写。]

#bi[For example, in the remainder of this chapter we will assume we have the abbreviation][例如，在本章余下的部分，我们假定有缩写]

#rule-box(
  premises: (),
  conclusion: (([$"Pair" = lambda Y . lambda Z . forall X . (Y -> Z -> X) -> X ;$],),),
)

#p2[When we write $"Pair" thin S thin T$ in examples, what we really mean is $(lambda Y . lambda Z . forall X . (Y -> Z -> X) -> X) thin S thin T$.][在例子里写 $"Pair" thin S thin T$ 时，我们真正想说的是 $(lambda Y . lambda Z . forall X . (Y -> Z -> X) -> X) thin S thin T$。]

#bi[In other words, we are replacing the informal convention of parametric abbreviation that we have used up to this point with the more elementary informal convention of expanding simple abbreviations to their right-hand sides whenever we see them, plus formal mechanisms for definition and instantiation of type operators.][换句话说，我们不再沿用迄今所用的「参数化缩写」这一非形式约定，而改用更初级的非形式约定：一见到简单缩写就把它展开成右端；再配合类型算子的定义与实例化的形式机制。]

#bi[The operations of defining and expanding abbreviations can also be treated formally—i.e., we can make them operations in the object language, instead of conventions in the meta-language—but we will not do so here.][定义与展开缩写这两种操作也可以形式化处理——即把它们变成对象语言中的操作，而不是元语言中的约定——但本书不这样做。]

#bi[Interested readers are referred to the literature on type systems with definitions or singleton kinds; see Severi and Poll (1994), Stone and Harper (2000), Crary (2000), and other works cited there.][有兴趣的读者可参阅关于带定义或单例种类的类型系统的文献：Severi 与 Poll（1994）、Stone 与 Harper（2000）、Crary（2000），以及其中引用的其他工作。]

#p2[Introducing abstraction and application at the level of types gives us the possibility of writing the same type in different ways.][在类型层面上引入抽象与应用，使我们能够用不同的方式书写同一个类型。]

#bi[For example, if $"Id"$ is an abbreviation for the type operator $lambda X . X$, then the expressions][例如，若 $"Id"$ 是类型算子 $lambda X . X$ 的缩写，那么下列表达式]

#rule-box(
  premises: (),
  conclusion: (
    ([$"Nat" -> "Bool"$], [$"Nat" -> "Id Bool"$], [$"Id Nat" -> "Id Bool"$]),
    ([$"Id Nat" -> "Bool"$], [$"Id" ("Nat" -> "Bool")$], [$"Id" ("Id" ("Id Nat" -> "Bool"))$]),
  ),
)

#bi[are all names for the same arrow type.][全都是同一个箭头类型的名字。]

#bi[To make this intuition precise, we introduce a definitional equivalence relation on types, written $S equiv T$.][为把这一直观精确化，我们引入类型上的定义等价关系，写作 $S equiv T$。]

#bi[The most important clause in the definition of this relation][这个关系的定义中最重要的一条是]

#rule-box(
  premises: (),
  conclusion: (([$(lambda X :: K_(11) . T_(12)) T_2 equiv [X |-> T_2] T_(12)$],),),
)

#bi[tells us that a type-level abstraction applied to an argument is equivalent to the body of the abstraction with the argument substituted for the formal parameter.][它告诉我们：类型层面的抽象应用到某个参数上，等价于把该参数替换到抽象体中的形式参数位置所得的结果。]

#bi[We exploit definitional equivalence in typechecking by a new rule][我们在类型检查中通过下面这条新规则来利用定义等价：]

#rule-box(
  label: "T-Eq",
  premises: (([$Gamma tack t : S$], [$S equiv T$]),),
  conclusion: (([$Gamma tack t : T$],),),
)

#bi[precisely capturing the intuition that, if two types are equivalent, then the members of one are all members of the other.][它恰好刻画了这一直观：若两个类型等价，则其中一个的成员全都是另一个的成员。]

#p2[Another new possibility that abstraction and application mechanisms give us is the ability to write meaningless type expressions.][抽象与应用机制带来的另一种新可能是：我们能够写出无意义的类型表达式。]

#bi[For example, applying one proper type to another, as in the type expression $("Bool" "Nat")$, makes no more sense than applying $"true"$ to $6$ at the term level.][例如，把一个真类型应用到另一个真类型上（如类型表达式 $("Bool" "Nat")$），其荒谬程度不亚于在项层面上把 $"true"$ 应用到 $6$ 上。]

#bi[To prevent this sort of nonsense, we introduce a system of kinds that classify type expressions according to their arity, just as arrow types tell us about the arities of terms.][为防止这类无意义的写法，我们引入种类系统，按元数对类型表达式分类，正如箭头类型告诉我们项的元数一样。]

#p2[Kinds are built from a single atomic kind, written $*$ and pronounced “type,” and a single constructor $arrow.r.double$.][种类由唯一一个原子种类与唯一一个构造器 $arrow.r.double$ 构成；原子种类写作 $*$，读作「type」。]

#bi[They include, for example:][种类包括，例如：]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (
    ([$*$], [the kind of proper types (like $"Bool"$ and $"Bool" -> "Bool"$) #linebreak() #text(font: cjk-font, size: 9pt)[真类型的种类（如 $"Bool"$ 与 $"Bool" -> "Bool"$）]]),
    ([$* arrow.r.double *$], [the kind of type operators (i.e., functions from proper types to proper types) #linebreak() #text(font: cjk-font, size: 9pt)[类型算子的种类（即从真类型到真类型的函数）]]),
    ([$* arrow.r.double * arrow.r.double *$], [the kind of functions from proper types to type operators (i.e., two-argument operators) #linebreak() #text(font: cjk-font, size: 9pt)[从真类型到类型算子的函数的种类（即二元算子）]]),
    ([$(* arrow.r.double *) arrow.r.double *$], [the kind of functions from type operators to proper types #linebreak() #text(font: cjk-font, size: 9pt)[从类型算子到真类型的函数的种类]]),
  ),
)
]

#bi[Kinds, then, are “the types of types.”][于是，种类就是「类型的类型」。]

#bi[In essence, the system of kinds is a copy of the simply typed lambda-calculus, “one level up.”][本质上，种类系统是简单类型 lambda 演算「升一层」的翻版。]

#p2[In what follows, we use the word type for any type-level expression—i.e., both for ordinary types like $"Nat" -> "Nat"$ and $forall X . X -> X$ and for type operators like $lambda X . X$.][在下文中，我们用「类型」一词指任何类型层面的表达式——既指 $"Nat" -> "Nat"$ 与 $forall X . X -> X$ 这样的普通类型，也指 $lambda X . X$ 这样的类型算子。]

#bi[When we want to focus on ordinary types (i.e., the sorts of type expressions that are actually used to classify terms), we call them proper types.][当我们想特指普通类型（即真正用来对项分类的那类类型表达式）时，就称它们为真类型。]

#p2[Type expressions with kinds like $(* arrow.r.double *) arrow.r.double *$ are called higher-order type operators.][种类形如 $(* arrow.r.double *) arrow.r.double *$ 的类型表达式称为高阶类型算子。]

#bi[Unlike higher-order functions at the term level, which are often extremely useful, higher-order type operators are somewhat esoteric.][项层面的高阶函数往往极其有用，与之不同，高阶类型算子则有些玄奥。]

#bi[We will see one class of examples that use them in Chapter 32.][第 32 章会看到一类使用它们的例子。]

#p2[To simplify the problem of checking the well-kindedness of type expressions, we annotate each type-level abstraction with a kind for its bound variable.][为简化检查类型表达式良定类性的问题，我们给每个类型层面的抽象都标注其约束变量的种类。]

#bi[For example, the official form of the $"Pair"$ operator is:][例如，$"Pair"$ 算子的正式形式是：]

#rule-box(
  premises: (),
  conclusion: (([$"Pair" = lambda A :: * . lambda B :: * . forall X . (A -> B -> X) -> X ;$],),),
)

#bi[(Note the doubled colon.)][（注意这里是双冒号。）]

#bi[However, since almost all of these annotations will be $*$, we will continue to write $lambda X . T$ as an abbreviation for $lambda X :: * . T$.][不过，由于这些标注几乎都是 $*$，我们仍将把 $lambda X . T$ 作为 $lambda X :: * . T$ 的缩写。]

#p2[A few pictures may help clarify.][几张示意图也许有助于说明。]

#bi[The expressions of our language are now divided into three separate classes: terms, types, and kinds.][现在，我们语言的表达式被分成三个独立的类：项、类型与种类。]

#bi[The level of terms contains basic data values (integers, floats), compound data values (records, etc.), value-level abstractions, applications, type abstractions, and type applications.][项这一层包含基本数据值（整数、浮点数）、复合数据值（记录等）、值层面的抽象、应用、类型抽象与类型应用。]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (
    ([#text(weight: "bold")[Terms]],),
    ([$5$], [$lambda x : "Nat" . x$], [$(lambda x : "Nat" . x) "true"$]),
    ([$lambda X . lambda x : X . x$], [$(lambda x : "Nat" . x) med 5$], [$"pair" ["Nat"] med ["Bool"] med 5 med "false"$]),
  ),
)
]

#p2[The level of types contains two sorts of expressions.][类型这一层包含两类表达式。]

#bi[First, there are proper types like $"Nat"$, $"Nat" -> "Nat"$, $"Pair Nat Bool"$, and $forall X . X -> X$, which are inhabited by terms.][首先是 $"Nat"$、$"Nat" -> "Nat"$、$"Pair Nat Bool"$ 与 $forall X . X -> X$ 这样的真类型，它们由项居住。]

#bi[(Of course, not all terms have a type; for example $(lambda x : "Nat" . x) "true"$ does not.)][（当然，并非所有项都有类型；例如 $(lambda x : "Nat" . x) "true"$ 就没有。）]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (
    ([#text(weight: "bold")[Types]],),
    ([$"Pair Nat Bool"$], [$"Nat"$], [$(lambda X . X -> X) "Nat"$]),
    ([$"Nat" -> "Nat"$], [$forall X . X -> X$]),
  ),
)
]

#p2[Then there are type operators like $"Pair"$ and $lambda X . X -> X$, which do not themselves classify terms (it does not make sense to ask “What terms have type $lambda X . X -> X$?”), but which can be applied to type arguments to form proper types like $(lambda X . X -> X) "Nat"$ that do classify terms.][其次是 $"Pair"$ 与 $lambda X . X -> X$ 这样的类型算子，它们本身并不对项分类（问「哪些项具有类型 $lambda X . X -> X$？」没有意义），但可以应用到类型参数上，形成 $(lambda X . X -> X) "Nat"$ 这样的真类型，而后者确实对项分类。]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (
    ([#text(weight: "bold")[Types]],),
    ([$"Pair Nat Bool"$], [$"Nat"$], [$(lambda X . X -> X) "Nat"$]),
    ([$"Nat" -> "Nat"$], [$forall X . X -> X$], [$"Pair Nat"$]),
    ([$"Pair"$], [$lambda X . X -> X$], [$"Pair Pair"$]),
  ),
)
]

#p2[Note that proper types—i.e., type expressions of kind $*$—may include type operators of higher kinds as subphrases, as in $(lambda X . X -> X) "Nat"$ or $"Pair Nat Bool"$, just as term expressions belonging to base types like $"Nat"$ may include lambda-abstractions as subexpressions, as in $(lambda x : "Nat" . x) med 5$.][注意，真类型——即种类为 $*$ 的类型表达式——可以把更高种类的类型算子作为子短语包含在内，如 $(lambda X . X -> X) "Nat"$ 或 $"Pair Nat Bool"$；正如属于 $"Nat"$ 这类基本类型的项表达式可以把 lambda-抽象作为子表达式包含在内，如 $(lambda x : "Nat" . x) med 5$。]

#p2[Finally, we have the level of kinds.][最后是种类这一层。]

#bi[The simplest kind is $*$, which has all proper types as members.][最简单的种类是 $*$，它以所有真类型为成员。]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (
    ([#text(weight: "bold")[Kinds]],),
    ([$*$],),
  ),
)
]

#bi[Type operators like $lambda X . X -> X$ and $"Pair"$ belong to arrow kinds like $* arrow.r.double *$ and $* arrow.r.double * arrow.r.double *$.][像 $lambda X . X -> X$ 与 $"Pair"$ 这样的类型算子属于 $* arrow.r.double *$、$* arrow.r.double * arrow.r.double *$ 这样的箭头种类。]

#bi[Ill-formed type-level expressions, like $"Pair Pair"$, do not belong to any kind.][非良构的类型层表达式（如 $"Pair Pair"$）不属于任何种类。]

#block(breakable: false, width: 100%)[
#rule-box(
  premises: (),
  conclusion: (
    ([#text(weight: "bold")[Kinds]],),
    ([$*$], [$* arrow.r.double *$], [$* arrow.r.double * arrow.r.double *$]),
    ([#text(weight: "bold")[Types]],),
    ([$"Pair Nat Bool"$], [$"Nat"$], [$(lambda X . X -> X) "Nat"$]),
    ([$"Nat" -> "Nat"$], [$forall X . X -> X$], [$"Pair Nat"$]),
    ([$"Pair"$], [$lambda X . X -> X$], [$"Pair Pair"$]),
    ([#text(weight: "bold")[Terms]],),
    ([$5$], [$lambda x : "Nat" . x$], [$(lambda x : "Nat" . x) "true"$]),
    ([$lambda X . lambda x : X . x$], [$(lambda x : "Nat" . x) med 5$], [$"pair" ["Nat"] med ["Bool"] med 5 med "false"$]),
  ),
)
]

#bi[#text(weight: "bold")[Exercise 29.1.1 [«]]: What is the difference in meaning between the type-level expressions $forall X . X -> X$ and $lambda X . X -> X$? #h(1fr) □][#text(weight: "bold")[练习 29.1.1 [«]]：类型层表达式 $forall X . X -> X$ 与 $lambda X . X -> X$ 在含义上有什么区别？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 29.1.2 [«]]: Why doesn’t an arrow type like $"Nat" -> "Nat"$ have an arrow kind like $* arrow.r.double *$? #h(1fr) □][#text(weight: "bold")[练习 29.1.2 [«]]：为什么像 $"Nat" -> "Nat"$ 这样的箭头类型不具有 $* arrow.r.double *$ 这样的箭头种类？#h(1fr) □]

#p2[A natural question at this point is “Why stop at three levels of expressions?”][此时一个自然的问题是：「为什么停在三个表达式层次上？」]

#bi[Couldn’t we go on to introduce functions from kinds to kinds, application at the level of kinds, etc., add a fourth level to classify kind expressions according to their functionality, and continue on in this way ad infinitum?][我们难道不能接着引入从种类到种类的函数、种类层面的应用等，再加一个第四层次来按功能对种类表达式分类，如此无限继续下去吗？]

#bi[Such systems have been investigated by the pure type systems community (Terlouw, 1989; Berardi, 1988; Barendregt, 1991, 1992; Jutting, McKinna, and Pollack, 1994; McKinna and Pollack, 1993; Pollack, 1994).][纯类型系统（pure type systems）研究社区考察过这类系统（Terlouw, 1989；Berardi, 1988；Barendregt, 1991, 1992；Jutting、McKinna 与 Pollack, 1994；McKinna 与 Pollack, 1993；Pollack, 1994）。]

#bi[For programming languages, however, three levels have proved sufficient.][不过，对编程语言来说，三个层次已被证明是足够的。]

#p2[Indeed, while type operators can be found, in some form, in essentially all statically typed programming languages, it is relatively rare for language designers to offer programmers even the full power of the present formulation.][确实，虽然几乎在所有静态类型的编程语言中都能以某种形式找到类型算子，但语言设计者很少把本文表述的全部能力都提供给程序员。]

#bi[Some languages (e.g., Java) offer only a few built-in type operators like $"Array"$, with no facilities for defining new ones.][有些语言（如 Java）只提供 $"Array"$ 这样少数几个内建类型算子，没有定义新算子的设施。]

#bi[Others bundle type operators together with other language features; in ML, for example, type operators are provided as part of the datatype mechanism; we can define parametric datatypes like][另一些语言则把类型算子与其他语言特性捆绑在一起；例如在 ML 中，类型算子作为 datatype 机制的一部分提供；我们可以定义这样的参数化数据类型：]

#code("type 'a Tyop = tyoptag of ('a → 'a);")

#bi[which we would write as][我们会把它写成]

#code("Tyop = λX. <tyoptag:X→X>;")

#bi[In other words, in ML we can define parametric variants, but not arbitrary parametric types.][换句话说，在 ML 中我们可以定义参数化变体，但不能定义任意的参数化类型。]

#bi[The benefit of this restriction is that, wherever the type operator $"Tyop"$ appears in a program at the level of types, the corresponding tag $"tyoptag"$ will appear at the level of terms—that is, every place where the typechecker needs to use the definitional equivalence relation to replace a type like $"Tyop Nat"$ by its reduced form $"Nat" -> "Nat"$ will be marked in the program by an explicit occurrence of $"tyoptag"$.][这一限制的好处是：类型算子 $"Tyop"$ 在程序中出现的每一处类型层面，对应的标签 $"tyoptag"$ 都会出现在项层面——也就是说，凡是类型检查器需要用定义等价关系把 $"Tyop Nat"$ 这样的类型替换为其归约形式 $"Nat" -> "Nat"$ 的地方，在程序中都会有一个显式的 $"tyoptag"$ 出现作为标记。]

#bi[This substantially simplifies the typechecking algorithm.][这大大简化了类型检查算法。]

#p2[The $arrow.r.double$ constructor on kinds is the only one that we have space to discuss here, but a great many others have been studied; indeed, the range of kinding systems for checking and tracking various properties of type expressions rivals the range of type systems for analyzing properties of terms.][种类的 $arrow.r.double$ 构造器是我们这里篇幅允许讨论的唯一构造器，但人们研究过大量其他构造器；事实上，用于检查与追踪类型表达式各种性质的定类系统种类之多，可与分析项的性质的类型系统相媲美。]

#bi[There are record kinds (whose elements are records of types—not to be confused with the types of records; they offer a natural way of defining systems of mutually recursive types), row kinds (which describe “rows of fields” that can be used to assemble record types in systems with row variable polymorphism—see page 337), power kinds or power types (which offer an alternate presentation of subtyping—see Cardelli, 1988a), singleton kinds (related to definitions—see page 441—and to module systems with sharing—see page 465), dependent kinds (an analog “one level up” of the dependent types discussed in §30.5), and many more.][有记录种类（其元素是类型的记录——不要与记录的类型混淆；它们为定义互递归类型系统提供了一种自然方式）、行种类（描述「字段行」，在带行变量多态性的系统中可用来装配记录类型——见第 337 页）、幂种类或幂类型（提供子类型化的另一种表述——见 Cardelli, 1988a）、单例种类（与定义有关——见第 441 页——也与带共享的模块系统有关——见第 465 页）、依赖种类（§30.5 所讨论的依赖类型「升一层」的类比），等等。]

#sec("29.2", [Definitions], [定义])

#p2[Figure 29-1 presents the complete definition of a core lambda-calculus with type operators.][图 29-1 给出了带类型算子的核心 lambda 演算的完整定义。]

#bi[At the term level, this calculus includes just the variables, abstraction, and application of the simply typed lambda-calculus (for this reason, it is called the simply typed lambda-calculus with type operators).][在项层面，这个演算只包含简单类型 lambda 演算的变量、抽象与应用（正因如此，它被称为带类型算子的简单类型 lambda 演算）。]

#bi[The type level includes the usual arrow types and type variables, plus operator abstraction and application.][类型层面包含通常的箭头类型与类型变量，外加算子抽象与算子应用。]

#bi[Quantified types like $forall X . T$ are omitted from this system; we return to them in detail in Chapter 30.][像 $forall X . T$ 这样的量化类型在本系统中被略去；我们将在第 30 章详细回到它们。]

#fig("assets/fig/fig_p468_0.png", [Figure 29-1: Type operators and kinding ($lambda_omega$; notation $arrow.r arrow.r.double$, extends $lambda_arrow.r$ (9-1))], [图 29-1：类型算子与定类（$lambda_omega$；记法 $arrow.r arrow.r.double$，扩展 $lambda_arrow.r$（9-1））], 100)

#fig("assets/fig/fig_p469_0.png", [Figure 29-1: Type operators and kinding, continued], [图 29-1：类型算子与定类（续）], 100)

#p2[The presentation of the system extends the framework of the simply typed lambda-calculus in three ways.][本系统的表述从三个方面扩展了简单类型 lambda 演算的框架。]

#bi[First, we add a collection of rules of kinding, which specify how type expressions can be combined to yield new type expressions.][第一，我们加入一组定类规则，它们规定类型表达式可以如何组合，以产生新的类型表达式。]

#bi[We write $Gamma tack T :: K$ for “type $T$ has kind $K$ in context $Gamma$.”][我们用 $Gamma tack T :: K$ 表示「在类型上下文 $Gamma$ 中，类型 $T$ 具有种类 $K$」。]

#bi[Note the similarity between these kinding rules and the typing rules of the original simply typed lambda-calculus (Figure 9-1).][注意这些定类规则与最初的简单类型 lambda 演算的定型规则（图 9-1）之间的相似性。]

#p2[Second, whenever a type $T$ appears in a term (as in $lambda x : T . t$), we must check that $T$ is well formed.][第二，每当一个类型 $T$ 出现在项中（如 $lambda x : T . t$），我们都必须检查 $T$ 是良构的。]

#bi[This involves adding a new premise to the old T-Abs rule that checks $Gamma tack T :: *$.][这需要给原来的 T-Abs 规则增加一个新前提，检查 $Gamma tack T :: *$。]

#bi[Note that $T$ must have exactly kind $*$—i.e., it must be a proper type—since it is being used to describe the values that the term-variable $x$ may range over.][注意 $T$ 必须恰好具有种类 $*$——即它必须是真类型——因为它是用来描述项变量 $x$ 可能取值的范围的。]

#bi[The typing rules maintain the invariant that, whenever we can derive a statement $Gamma tack t : T$, the statement $Gamma tack T :: *$ is also derivable (as long as all the types appearing in the context are well kinded).][定型规则保持这样一条不变式：只要我们能导出陈述 $Gamma tack t : T$，那么（只要上下文中出现的所有类型都是良定类的）陈述 $Gamma tack T :: *$ 也可导出。]

#bi[This point is discussed in more detail in §30.3.][这一点将在 §30.3 中更详细地讨论。]

#p2[Third, we add a collection of rules for the definitional equivalence relation between types.][第三，我们加入一组关于类型之间定义等价关系的规则。]

#bi[We write $S equiv T$ for “types $S$ and $T$ are definitionally equivalent.”][我们用 $S equiv T$ 表示「类型 $S$ 与 $T$ 定义等价」。]

#bi[This relation is quite similar to the reduction relation at the level of terms.][这个关系与项层面的归约关系相当类似。]

#bi[The effect of definitional equivalence on typing is captured by the new T-Eq rule.][定义等价对定型的影响由新的 T-Eq 规则刻画。]

#bi[The kinding premise (which was elided when we discussed the rule in the previous section) maintains the invariant mentioned above, that “typable terms always have kindable types.”][其中的定类前提（上一节讨论该规则时被省略了）维护了上面提到的不变式：「可定型的项总是具有可定类的类型。」]

#bi[Note the similarity of this rule to the rule of subsumption (T-Sub) in systems with subtyping.][注意这条规则与带子类型化系统中的包含规则（T-Sub）的相似性。]

#p2[The basic metatheoretic properties of this system require a little work to develop, since the type equivalence relation introduces significant flexibility in the “shapes” of the types assigned to terms.][这个系统的基本元理论性质需要花一点功夫才能建立，因为类型等价关系使赋予项的类型在「形状」上有了相当大的灵活性。]

#bi[We postpone the development of this theory to Chapter 30.][我们把这一理论的展开推迟到第 30 章。]