#import "../template.typ": *

#chapter("23", [Universal Types], [全称类型])

// 双语 grid 的两列必须同页呈现，禁止块内跨页断开。
#show block: set block(breakable: false)

#bi[In the previous chapter, we studied the simple form of let-polymorphism found in ML.][上一章我们研究了 ML 中所见的 let-多态这种简单形式。]

#bi[In this chapter, we consider a more general form of polymorphism in the setting of a powerful calculus known as System F.][本章我们将在一种称为 System F 的强大演算中，考察一种更一般的多态形式。]

#sec("23.1", [Motivation], [动机])

#bi[As we remarked in §22.7, we can write an infinite number of “doubling” functions in the simply typed lambda-calculus...][正如我们在 §22.7 中所说，在简单类型 lambda 演算中，我们可以写出无穷多个「加倍」函数……]

#code("doubleNat = λf:Nat→Nat. λx:Nat. f (f x);\ndoubleRcd = λf:{l:Bool}→{l:Bool}. λx:{l:Bool}. f (f x);\ndoubleFun = λf:(Nat→Nat)→(Nat→Nat). λx:Nat→Nat. f (f x);")

#bi[Each of these functions is applicable to a different type of argument, but all share precisely the same behavior (indeed, they share precisely the same program text, aside from the typing annotations).][这些函数各自适用于不同类型的参数，但它们的行为完全相同（事实上，除类型标注之外，它们的程序文本也完全相同）。]

#bi[If we want apply the doubling operation to different types of arguments within the same program, we will need to write out separate definitions of doubleT for each T.][如果要在同一个程序内把加倍运算用于不同类型的参数，我们就得为每个 T 分别写出 doubleT 的定义。]

#bi[This kind of cut-and-paste programming violates a basic dictum of software engineering:][这种剪切粘贴式的编程违背了软件工程的一条基本箴言：]

#block(inset: (left: 1.6em))[
  #bi[*Abstraction principle:* Each significant piece of functionality in a program should be implemented in just one place in the source code.][*抽象原则：*程序中的每一处重要功能，都应该只在源代码的一个地方实现。]
  #bi[Where similar functions are carried out by distinct pieces of code, it is generally beneficial to combine them into one by abstracting out the varying parts.][当相似的功能由不同的代码片段完成时，通常有益的做法是把变化的部分抽象出去，将它们合并为一体。]
  #bi[Here, the varying parts are the types!][这里，变化的部分正是类型！]
]

#bi[What we need, then, are facilities for abstracting out a type from a term and later instantiating this abstract term with concrete type annotations.][于是，我们需要一种机制：从一个项中把类型抽象出来，稍后再用具体的类型标注来实例化这个抽象项。]

#sec("23.2", [Varieties of Polymorphism], [多态的种类])

#bi[Type systems that allow a single piece of code to be used with multiple types are collectively known as polymorphic systems (poly = many, morph = form).][允许同一段代码用于多个类型的类型系统，统称为多态系统（poly = 多，morph = 形）。]

#bi[Several varieties of polymorphism can be found in modern languages (this classification comes from Strachey, 1967, and Cardelli and Wegner, 1985).][现代语言中有多种多态（这一分类来自 Strachey, 1967，以及 Cardelli and Wegner, 1985）。]

#bi[Parametric polymorphism, the topic of this chapter, allows a single piece of code to be typed “generically,” using variables in place of actual types, and then instantiated with particular types as needed.][参数多态——本章的主题——允许用变量代替实际类型，把同一段代码「泛型地」定型，再在需要时用具体类型实例化。]

#bi[Parametric definitions are uniform: all of their instances behave the same.][参数定义是一致的：它们的所有实例行为都相同。]

#bi[The most powerful form of parametric polymorphism is the impredicative or first-class polymorphism developed in this chapter.][参数多态最强大的形式，是本章所发展的非直谓多态或一等多态。]

#bi[More common in practice is the form known as ML-style or let-polymorphism, which restricts polymorphism to top-level let-bindings, disallowing functions that take polymorphic values as arguments, and obtains in return a convenient and natural form of automatic type reconstruction (Chapter 22).][实践中更常见的是所谓 ML 式多态或 let-多态：它把多态限制在顶层 let 绑定上，不允许函数把多态值作为参数；作为回报，它得到一种方便而自然的自动类型重构形式（第 22 章）。]

#bi[First-class parametric polymorphism is also becoming popular in programming languages, and forms the technical foundation for the powerful module systems of languages like ML (see Harper and Stone, 2000).][一等的参数多态在程序设计语言中也日益流行，并且构成了 ML 这类语言强大模块系统的技术基础（见 Harper and Stone, 2000）。]

#bi[Ad-hoc polymorphism, by contrast, allows a polymorphic value to exhibit different behaviors when “viewed” at different types.][相比之下，特设多态允许同一个多态值在「以不同类型观察」时表现出不同的行为。]

#bi[The most common example of ad-hoc polymorphism is overloading, which associates a single function symbol with many implementations; the compiler (or the runtime system, depending on whether overloading resolution is static or dynamic) chooses an appropriate implementation for each application of the function, based on the types of the arguments.][特设多态最常见的例子是重载：它把一个函数符号与多个实现关联起来；编译器（或运行时系统，取决于重载消解是静态的还是动态的）根据参数的类型，为该函数的每次应用选择合适的实现。]

#bi[A generalization of function overloading forms the basis for multi-method dispatch in languages such as CLOS (Bobrow et al., 1988; Kiczales et al., 1991) and Cecil (Chambers, 1992; Chambers and Leavens, 1994).][函数重载的一种推广，构成了 CLOS（Bobrow et al., 1988; Kiczales et al., 1991）与 Cecil（Chambers, 1992; Chambers and Leavens, 1994）等语言中多方法分派的基础。]

#bi[This mechanism has been formalized in the λ-& calculus of Castagna, Ghelli, and Longo (1995; cf. Castagna, 1997).][这一机制已在 Castagna、Ghelli 与 Longo（1995；参见 Castagna, 1997）的 λ-& 演算中形式化。]

#bi[A more powerful form of ad-hoc polymorphism known as intensional polymorphism (Harper and Morrisett, 1995; Crary, Weirich, and Morrisett, 1998) permits restricted computation over types at run time.][一种更强大的特设多态称为内涵多态（Harper and Morrisett, 1995; Crary, Weirich, and Morrisett, 1998），它允许在运行时对类型进行受限的计算。]

#bi[Intensional polymorphism is an enabling technology for a variety of advanced implementation techniques for polymorphic languages, including tag-free garbage collection, “unboxed” function arguments, polymorphic marshaling, and space-efficient “flattened” data structures.][内涵多态是多项高级实现技术的使能技术，包括无标记垃圾回收、「非装箱」函数参数、多态编组，以及空间高效的「扁平化」数据结构。]

#bi[Yet more powerful forms of ad-hoc polymorphism can be built from a typecase primitive, which permits arbitrary pattern-matching on type information at run time (Abadi, Cardelli, Pierce, and Rémy, 1995; Abadi, Cardelli, Pierce, and Plotkin, 1991b; Henglein, 1994; Leroy and Mauny, 1991; Thatte, 1990).][还可以用 typecase 基本构造建立更强大的特设多态形式，它允许在运行时对类型信息进行任意模式匹配（Abadi, Cardelli, Pierce, and Rémy, 1995; Abadi, Cardelli, Pierce, and Plotkin, 1991b; Henglein, 1994; Leroy and Mauny, 1991; Thatte, 1990）。]

#bi[Language features such as Java’s instanceof test can be viewed as restricted forms of typecase.][Java 的 instanceof 测试等语言特性，可以看作 typecase 的受限形式。]

#bi[The subtype polymorphism of Chapter 15 gives a single term many types using the rule of subsumption, allowing us to selectively “forget” information about the term’s behavior.][第 15 章的子类型多态利用包含规则让同一个项具有多个类型，使我们能有选择地「忘记」关于该项行为的信息。]

#bi[These categories are not exclusive: different forms of polymorphism can be mixed in the same language.][这些类别并不互斥：不同形式的多态可以在同一门语言中混合使用。]

#bi[For example, Standard ML offers both parametric polymorphism and simple overloading of built-in arithmetic operations, but not subtyping, while Java includes subtyping, overloading, and simple ad-hoc polymorphism (instanceof), but not (at the time of this writing) parametric polymorphism.][例如，Standard ML 同时提供参数多态与内建算术运算的简单重载，但不提供子类型化；而 Java 包含子类型化、重载与简单的特设多态（instanceof），但（在本书写作时）不包含参数多态。]

#bi[There are several proposals for adding parametric polymorphism to Java; the best known of these is GJ (Bracha, Odersky, Stoutamire, and Wadler, 1998).][有若干提案试图为 Java 增加参数多态；其中最著名的是 GJ（Bracha, Odersky, Stoutamire, and Wadler, 1998）。]

#bi[The unqualified term “polymorphism” causes a certain amount of confusion between programming language communities.][不加限定的「多态」一词，在编程语言社群之间常引起一定程度的混淆。]

#bi[Among functional programers (i.e., those who use or design languages like ML, Haskell, etc.), it almost always refers to parametric polymorphism.][在函数式程序员（即使用或设计 ML、Haskell 等语言的人）中间，它几乎总是指参数多态。]

#bi[Among object-oriented programmers, on the other hand, it almost always means subtype polymorphism, while the term genericity (or generics) is used for parametric polymorphism.][另一方面，在面向对象程序员中间，它几乎总是指子类型多态，而参数多态则用泛型性（或泛型）一词来称呼。]

#sec("23.3", [System F], [System F])

#bi[The system we will be studying in this chapter, commonly called System F, was first discovered by Jean-Yves Girard (1972), in the context of proof theory in logic.][本章将要研究的系统通常称为 System F，它最初由 Jean-Yves Girard（1972）在逻辑证明论的背景下发现。]

#bi[A little later, a type system with essentially the same power was developed, independently, by a computer scientist, John Reynolds (1974), who called it the polymorphic lambda-calculus.][稍后，计算机科学家 John Reynolds（1974）独立地发展出一个能力基本相同的类型系统，他称之为多态 lambda 演算。]

#bi[This system has been used extensively as a research vehicle for foundational work on polymorphism and as the basis for numerous programming language designs.][这个系统已被广泛用作研究多态基础工作的载体，并作为众多程序设计语言设计的基础。]

#bi[It is also sometimes called the second-order lambda-calculus, because it corresponds, via the Curry-Howard correspondence, to second-order intuitionistic logic, which allows quantification not only over individuals [terms], but also over predicates [types].][它有时也被称为二阶 lambda 演算，因为通过 Curry-Howard 对应，它对应于二阶直觉主义逻辑——后者不仅允许对个体［项］量化，也允许对谓词［类型］量化。]

#bi[The definition of System F is a straightforward extension of λ→, the simply typed lambda-calculus.][System F 的定义是简单类型 lambda 演算 λ→ 的直接扩展。]

#bi[In λ→, lambda-abstraction is used to abstract terms out of terms, and application is used to supply values for the abstracted parts.][在 λ→ 中，lambda-抽象用于从项中抽象出项，而应用用于为被抽象的部分提供值。]

#bi[Since we want here a mechanism for abstracting types out of terms and filling them in later, we introduce a new form of abstraction, written λX.t, whose parameter is a type, and a new form of application, t [T], in which the argument is a type expression.][由于这里需要一种从项中抽象出类型、稍后再填补进去的机制，我们引入一种新的抽象形式，写作 $lambda X . t$，其参数是一个类型；并引入一种新的应用形式 $t [T]$，其参数是一个类型表达式。]

#bi[We call our new abstractions type abstractions and the new application construct type application or instantiation.][我们把新的抽象称为类型抽象，把新的应用构造称为类型应用或实例化。]

#bi[When, during evaluation, a type abstraction meets a type application, the pair forms a redex, just as in λ→.][在求值过程中，当类型抽象遇到类型应用时，二者构成一个可归约表达式（redex），正如在 λ→ 中一样。]

#bi[We add a reduction rule][我们增加一条归约规则：]

#rule-box(
  label: "E-TApp",
  premises: (),
  conclusion: (([$(lambda X . t_(12)) [T_2] -> [X |-> T_2] t_(12)$],),),
)

#bi[analogous to the ordinary reduction rule for abstractions and applications.][它类似于关于抽象与应用的通常归约规则。]

#rule-box(
  label: "E-AppAbs",
  premises: (),
  conclusion: (([$(lambda x : T_(11) . t_(12)) v_2 -> [x |-> v_2] t_(12)$],),),
)

#bi[For example, when the polymorphic identity function][例如，当把多态恒等函数]

#code("id = λX. λx:X. x;")

#bi[is applied to Nat by writing id [Nat], the result is [X ↦ Nat](λx:X.x), i.e., λx:Nat.x, the identity function on natural numbers.][通过写作 id [Nat] 把它应用于 Nat 时，结果是 $[X |-> "Nat"](lambda x : X . x)$，即 $lambda x : "Nat" . x$，也就是自然数上的恒等函数。]

#bi[Finally, we need to specify the type of a polymorphic abstraction.][最后，我们需要规定多态抽象的类型。]

#bi[We use types like Nat→Nat for classifying ordinary functions like λx:Nat.x; we now need a different form of “arrow type” whose domain is a type, for classifying polymorphic functions like id.][我们用 $"Nat" -> "Nat"$ 这样的类型来对 $lambda x : "Nat" . x$ 这类普通函数进行分类；现在我们需要一种不同形式的「箭头类型」，其定义域是一个类型，用来对 id 这样的多态函数进行分类。]

#bi[Notice that, for each argument T to which it is applied, id yields a function of type T→T; that is, the type of the result of id depends on the actual type that we pass it as argument.][注意，对于所应用的每个参数 $T$，id 都产生一个类型为 $T -> T$ 的函数；也就是说，id 的结果类型取决于我们作为参数传入的实际类型。]

#bi[To capture this dependency, we write the type of id as ∀X.X→X.][为刻画这种依赖关系，我们把 id 的类型写作 $forall X . X -> X$。]

#bi[The typing rules for polymorphic abstraction and application are analogous to the rules for term-level abstraction and application.][多态抽象与应用的定型规则，类似于项层面的抽象与应用规则。]

#rule-box(
  label: "T-TAbs",
  premises: (([$Gamma, X tack t_2 : T_2$],),),
  conclusion: (([$Gamma tack lambda X . t_2 : forall X . T_2$],),),
)

#rule-box(
  label: "T-TApp",
  premises: (([$Gamma tack t_1 : forall X . T_(12)$],),),
  conclusion: (([$Gamma tack t_1 [T_2] : [X |-> T_2] T_(12)$],),),
)

#bi[Note that we include the type variable X in the context used by the subderivation for t.][注意，我们把类型变量 $X$ 包含在用于 $t$ 的子推导的类型上下文中。]

#bi[We continue the convention (5.3.4) that the names of (term or type) variables should be chosen so as to be different from all the names already bound by Γ, and that lambda-bound type variables may be renamed at will in order to satisfy this condition.][我们继续采用约定（5.3.4）：（项变量或类型变量）的名字应当选得不同于 $Gamma$ 已约束的所有名字；并且，为满足这一条件，lambda 约束的类型变量可以随意重命名。]

#bi[(In some presentations of System F, this freshness condition is given as an explicit side condition on the T-TAbs rule, instead of being built into the rules about how contexts are constructed, as we are doing here.)][（在 System F 的某些表述中，这一新鲜性条件作为 T-TAbs 规则的一条显式边条件给出，而不是像我们这里这样，内建到关于类型上下文如何构造的规则之中。）]

#bi[For the moment, the only role of type variables in contexts is to keep track of scopes and make sure that the same type variable is not added twice to a context.][目前，类型变量在类型上下文中的唯一作用，是跟踪作用域，并确保同一个类型变量不会被两次加入同一个上下文。]

#bi[In later chapters, we will annotate type variables with information of various kinds, such as bounds (Chapter 26) and kinds (Chapter 29).][在后面的章节中，我们会给类型变量标注各种信息，例如界（第 26 章）与种类（第 29 章）。]

#fig("assets/fig/fig_p365_0.png", [Figure 23-1: Polymorphic lambda-calculus (System F) (→∀, based on λ→ (9-1))], [图 23-1：多态 lambda 演算（System F）（→∀，基于 λ→（9-1））], 100)

#bi[Figure 23-1 shows the complete definition of the polymorphic lambda-calculus, with differences from λ→ highlighted.][图 23-1 给出了多态 lambda 演算的完整定义，其中相对于 λ→ 的差异以高亮标出。]

#bi[As usual, this summary defines just the pure calculus, omitting other type constructors such as records, base types such as Nat and Bool, and term-language extensions such as let and fix.][像往常一样，这一汇总只定义了纯演算，略去了其他类型构造器（如记录）、基类型（如 Nat 与 Bool），以及项语言的扩展（如 let 与 fix）。]

#bi[These extra constructs can be added straightforwardly to the pure system, and we will use them freely in the examples that follow.][这些额外构造可以直接加到纯系统中，我们将在随后的例子中自由使用它们。]

#sec("23.4", [Examples], [例子])

#bi[We now develop several examples of programming with polymorphism.][现在我们展开几个多态编程的例子。]

#bi[To warm up, we start with a few small but increasingly tricky examples, showing some of the expressive power of System F.][作为热身，我们先看几个虽小却逐渐棘手的例子，展示 System F 的某些表达力。]

#bi[We then review the basic ideas of “ordinary” polymorphic programming with lists, trees, etc.][然后回顾用列表、树等进行「普通」多态编程的基本思想。]

#bi[The last two subsections introduce typed versions of the Church encodings of simple algebraic datatypes like booleans, numbers, and lists that we saw in Chapter 5 for the untyped lambda-calculus.][最后两个小节介绍简单代数数据类型（如布尔值、数值与列表）的丘奇编码的有类型版本；这些编码我们已在第 5 章针对无类型 lambda 演算见过。]

#bi[Although these encodings are of small practical importance—it is easier to compile good code for these important features if they are built into high-level programming languages as primitives— they make excellent exercises for understanding both the intricacies and the power of System F.][尽管这些编码在实际中并不太重要——若把这些重要特性作为基本构造内建到高级语言中，反而更容易为它们编译出好代码——但它们却是理解 System F 的精巧之处与强大之处的极好练习。]

#bi[In Chapter 24, we will see some additional applications of polymorphism in the domain of modular programming and abstract data types.][在第 24 章，我们将看到多态在模块化编程与抽象数据类型领域的一些其他应用。]

#subsec("", [Warm-ups], [热身])

#bi[We have seen already how type abstraction and application can be used to define a single polymorphic identity function][我们已经看到，如何用类型抽象与类型应用定义单个多态恒等函数]

#code("id = λX. λx:X. x;\n  ▶ id : ∀X. X → X")

#bi[and instantiate it to yield any concrete identity function that may be required:][并实例化它，得到所需的任何具体恒等函数：]

#code("id [Nat];\n  ▶ <fun> : Nat → Nat\nid [Nat] 0;\n  ▶ 0 : Nat")

#bi[A more useful example is the polymorphic doubling function:][一个更有用的例子是多态加倍函数：]

#code("double = λX. λf:X→X. λa:X. f (f a);\n  ▶ double : ∀X. (X→X) → X → X")

#bi[The abstraction on the type X allows us to obtain doubling functions for specific types by instantiating double with different type arguments:][对类型 $X$ 的抽象使我们能用不同的类型实参实例化 double，从而得到特定类型的加倍函数：]

#code("doubleNat = double [Nat];\n  ▶ doubleNat : (Nat→Nat) → Nat → Nat\ndoubleNatArrowNat = double [Nat→Nat];\n  ▶ doubleNatArrowNat : ((Nat→Nat)→Nat→Nat) →\n      (Nat→Nat) → Nat → Nat")

#bi[Once instantiated with a type argument, double can be further applied to an actual function and argument of appropriate types:][一旦用类型实参实例化，double 还可以进一步应用于相应类型的实际函数与参数：]

#code("double [Nat] (λx:Nat. succ(succ(x))) 3;\n  ▶ 7 : Nat")

#bi[Here is a slightly trickier example: polymorphic self-application.][下面是一个稍微棘手些的例子：多态自应用。]

#bi[Recall that, in the simply typed lambda-calculus, there is no way to type the untyped term λx. x x (Exercise 9.3.2).][回忆一下，在简单类型 lambda 演算中，无法为无类型项 $lambda x . x x$ 定型（练习 9.3.2）。]

#bi[In System F, on the other hand, this term becomes typable if we give x a polymorphic type and instantiate it appropriately:][另一方面，在 System F 中，只要给 $x$ 一个多态类型并适当地实例化，这个项就变得可定型：]

#code("selfApp = λx:∀X.X→X.\n    x [∀X.X→X] x;\n  ▶ selfApp : (∀X. X→X) → (∀X. X → X)")

#bi[As a (slightly) more useful example of self application, we can apply the polymorphic double function to itself, yielding a polymorphic quadrupling function:][作为自应用的一个（稍微）更有用的例子，我们可以把多态函数 double 应用于它自身，得到一个多态四倍函数：]

#code("quadruple = λX. double [X→X] (double [X]);\n  ▶ quadruple : ∀X. (X→X) → X → X")

#bi[#text(weight: "bold")[Exercise 23.4.1 [« «]]: Using the typing rules in Figure 23-1, convince yourself that the terms above have the types given. #h(1fr) □][#text(weight: "bold")[练习 23.4.1 [« «]]：请用图 23-1 的定型规则说服自己：上述各项具有所给出的类型。#h(1fr) □]

#subsec("", [Polymorphic Lists], [多态列表])

#bi[Most real-world programming with polymorphism is much more pedestrian than the tricky examples above.][现实世界中的多态编程，大多比上面这些棘手例子平淡得多。]

#bi[As an example of straightforward polymorphic programming, suppose our programming language is equipped with a type constructor List and term constructors for the usual list manipulation primitives, with the following types.][作为直接了当的多态编程的例子，假设我们的语言配备了类型构造器 List，以及用于常见列表操作基本构造的项构造器，其类型如下。]

#code("▶ nil : ∀X. List X\ncons : ∀X. X → List X → List X\nisnil : ∀X. List X → Bool\nhead : ∀X. List X → X\ntail : ∀X. List X → List X")

#bi[When we first introduced lists in §11.12, we used “custom” inference rules to allow the operations to be applied to lists with elements of any type.][我们在 §11.12 首次引入列表时，使用了「定制」推理规则，使这些操作能应用于元素为任意类型的列表。]

#bi[Here, we can give the operations polymorphic types expressing exactly the same constraints—that is, lists no longer need to be “baked into” the core language, but can simply be considered as a library providing several constants with particular polymorphic types.][这里，我们可以给这些操作赋予表达完全相同约束的多态类型——也就是说，列表不再需要「烘焙进」核心语言，而可以简单地视为一个库，提供若干具有特定多态类型的常量。]

#bi[The same holds for the Ref type and the primitive operations on reference cells in Chapter 13, and many other common data and control structures.][第 13 章中的 Ref 类型及引用单元的基本操作，以及许多其他常见的数据结构与控制结构，也是如此。]

#bi[We can use these primitives to define our own polymorphic operations on lists.][我们可以用这些基本构造定义自己的多态列表操作。]

#bi[For example, here is a polymorphic map function that takes a function from X to Y and a list of Xs and returns a list of Ys.][例如，下面是一个多态 map 函数：它接受一个从 $X$ 到 $Y$ 的函数和一个 $X$ 的列表，返回一个 $Y$ 的列表。]

#code("map = λX. λY.\n    λf: X→Y.\n    (fix (λm: (List X) → (List Y).\n       λl: List X.\n         if isnil [X] l\n         then nil [Y]\n         else cons [Y] (f (head [X] l))\n                   (m (tail [X] l))));\n  ▶ map : ∀X. ∀Y. (X→Y) → List X → List Y\nl = cons [Nat] 4 (cons [Nat] 3 (cons [Nat] 2 (nil [Nat])));\n  ▶ l : List Nat\nhead [Nat] (map [Nat] [Nat] (λx:Nat. succ x) l);\n  ▶ 5 : Nat")

#bi[#text(weight: "bold")[Exercise 23.4.2 [« «]]: Convince yourself that map really has the type shown. #h(1fr) □][#text(weight: "bold")[练习 23.4.2 [« «]]：请说服自己：map 确实具有图中所示的类型。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 23.4.3 [Recommended, « «]]: Using map as a model, write a polymorphic list-reversing function:][#text(weight: "bold")[练习 23.4.3［推荐，« «］]：以 map 为范本，写一个多态列表反转函数：]

#rule-box(
  premises: (),
  conclusion: (([$"reverse" : forall X . "List" X -> "List" X .$],),),
)

#bi[This exercise is best done on-line.][这个练习最好在线完成。]

#bi[Use the fullomega checker and copy the contents of the file test.f from the fullomega directory to the top of your own input file.][请使用 fullomega 检查器，并把 fullomega 目录中文件 test.f 的内容复制到你自己的输入文件开头。]

#bi[(The file contains definitions of the List constructor and associated operations that require the powerful abstraction facilities of System Fω, discussed in Chapter 29.][（该文件包含 List 构造器及相关操作的定义，这些定义需要 System Fω 的强大抽象机制，将在第 29 章讨论。]

#bi[You do not need to understand exactly how they work to proceed with the present exercise.) #h(1fr) □][你无需确切理解它们如何工作，也可以继续做本练习。）#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 23.4.4 [« « «]]: Write a simple polymorphic sorting function][#text(weight: "bold")[练习 23.4.4 [« « «]]：写一个简单的多态排序函数]

#rule-box(
  premises: (),
  conclusion: (([$"sort" : forall X . (X -> X -> "Bool") -> ("List" X) -> "List" X$],),),
)

#bi[where the first argument is a comparison function for elements of type X. #h(1fr) □][其中第一个参数是用于类型 $X$ 元素的比较函数。#h(1fr) □]

#subsec("", [Church Encodings], [丘奇编码])

#bi[We saw in §5.2 that a variety of primitive data values such as booleans, numbers, and lists can be encoded as functions in the pure untyped lambda-calculus.][我们在 §5.2 中看到，布尔值、数值、列表等各种基本数据值都可以在纯无类型 lambda 演算中编码为函数。]

#bi[In this section, we show how these Church encodings can also be carried out in System F.][本节说明这些丘奇编码如何也能在 System F 中进行。]

#bi[Readers may want to refer to §5.2 to refresh their intuitions about Church encodings.][读者不妨参阅 §5.2，以重温关于丘奇编码的直观理解。]

#bi[These encodings are interesting for two reasons.][这些编码之所以有意思，有两个原因。]

#bi[First, they give our understanding of type abstraction and application a good workout.][第一，它们能很好地锻炼我们对类型抽象与类型应用的理解。]

#bi[Second, they demonstrate that System F, like the pure untyped lambda-calculus, is computationally a very rich language, in the sense that the pure system can express a large range of data and control structures.][第二，它们表明 System F 与纯无类型 lambda 演算一样，在计算上是一门非常丰富的语言：纯系统就能表达大量数据结构与控制结构。]

#bi[This means that, if we later design a full-scale programming language with System F as its core, we can add these features as primitives (for efficiency, and so that we can equip them with more convenient concrete syntax) without disturbing the fundamental properties of the core language.][这意味着，如果我们以后设计一门以 System F 为核心的全尺度程序设计语言，就可以把这些特性作为基本构造加入（既为了效率，也为了能给它们配上更方便的具体语法），而不会扰乱核心语言的基本性质。]

#bi[This will not be true of all interesting high-level language features, of course.][当然，并非所有有意思的高级语言特性都是如此。]

#bi[For example, adding references to System F, as we did for λ→ in Chapter 13, represents a real change in the fundamental computational nature of the system.][例如，像第 13 章为 λ→ 所做的那样，给 System F 增加引用，就代表着该系统的基本计算性质发生了真正的改变。]

#bi[Let us begin with the Church booleans.][让我们从丘奇布尔值开始。]

#bi[Recall that, in the untyped lambda-calculus, we represented the boolean constants true and false by lambda-terms tru and fls defined like this:][回忆一下，在无类型 lambda 演算中，我们用如下定义的 lambda 项 tru 与 fls 表示布尔常量 true 与 false：]

#code("tru = λt. λf. t;\nfls = λt. λf. f;")

#bi[Each of these terms takes two arguments and returns one of them.][这两个项都接受两个参数，并返回其中之一。]

#bi[If we want to assign a common type to tru and fls, we had better assume that the two arguments have the same type (since the caller will not know whether it is interacting with tru or fls), but this type may be arbitrary (since tru and fls do not need to do anything with their arguments except return one of them).][如果我们想给 tru 与 fls 赋予一个共同的类型，最好假定这两个参数具有相同的类型（因为调用者不知道自己在与 tru 还是 fls 打交道）；但这个类型可以是任意的（因为 tru 与 fls 除了返回其中一个参数之外，无需对参数做任何事）。]

#bi[This leads us to the following type for tru and fls.][这引导我们得到 tru 与 fls 的如下类型。]

#code("CBool = ∀X.X→X→X;")

#bi[The System-F terms tru and fls are obtained by adding appropriate type annotations to the untyped versions above.][System F 中的项 tru 与 fls，是通过给上面的无类型版本添加适当的类型标注得到的。]

#code("tru = λX. λt:X. λf:X. t;\n  ▶ tru : CBool\nfls = λX. λt:X. λf:X. f;\n  ▶ fls : CBool")

#bi[We can write common boolean operations like not by constructing a new boolean that uses an existing one to decide which of its arguments to return:][我们可以编写 not 这类常见布尔运算：构造一个新的布尔值，让它利用一个已有的布尔值来决定返回自己的哪一个参数：]

#code("not = λb:CBool. λX. λt:X. λf:X. b [X] f t;\n  ▶ not : CBool → CBool")

#bi[#text(weight: "bold")[Exercise 23.4.5 [Recommended, «]]: Write a term and that takes two arguments of type CBool and computes their conjunction. #h(1fr) □][#text(weight: "bold")[练习 23.4.5［推荐，«］]：写一个项 and，它接受两个类型为 CBool 的参数，并计算它们的合取。#h(1fr) □]

#bi[We can play a similar game with numbers.][对数值我们也可以玩类似的游戏。]

#bi[The Church numerals introduced in §5.2 encode each natural number n as a function that take two arguments s and z and applies s to z, n times:][§5.2 引入的丘奇数把每个自然数 $n$ 编码为一个函数：它接受两个参数 $s$ 与 $z$，并把 $s$ 作用于 $z$，共 $n$ 次：]

#code("c0 = λs. λz. z;\nc1 = λs. λz. s z;\nc2 = λs. λz. s (s z);\nc3 = λs. λz. s (s (s z));")

#bi[Clearly, the z argument should have the same type as the domain of s, and the result returned by s should again have the same type.][显然，参数 $z$ 应当与 $s$ 的定义域具有相同的类型，而 $s$ 返回的结果也应当具有相同的类型。]

#bi[This leads us to the following type for Church numerals in System F:][这引导我们得到 System F 中丘奇数的如下类型：]

#code("CNat = ∀X. (X→X) → X → X;")

#bi[The elements of this type are obtained by adding appropriate annotations to the untyped Church numerals:][该类型的元素，是通过给无类型丘奇数添加适当的标注得到的：]

#code("c0 = λX. λs:X→X. λz:X. z;\n  ▶ c0 : CNat\nc1 = λX. λs:X→X. λz:X. s z;\n  ▶ c1 : CNat\nc2 = λX. λs:X→X. λz:X. s (s z);\n  ▶ c2 : CNat")

#bi[A typed successor function on Church numerals can be defined as follows.][丘奇数的有类型后继函数可以定义如下。]

#code("csucc = λn:CNat. λX. λs:X→X. λz:X. s (n [X] s z);\n  ▶ csucc : CNat → CNat")

#bi[That is, csucc n returns an element of CNat that, given s and z, applies s to z, n times (by applying n to s and z), and then once more.][也就是说，csucc n 返回一个 CNat 的元素：给定 $s$ 与 $z$，它把 $s$ 作用于 $z$ 共 $n$ 次（通过把 $n$ 应用于 $s$ 与 $z$），然后再作用一次。]

#bi[Other arithmetic operations can be defined similarly.][其他算术运算可以类似地定义。]

#bi[For example, addition can be defined either in terms of successor,][例如，加法既可以借助后继函数定义，]

#code("cplus = λm:CNat. λn:CNat. m [CNat] csucc n;\n  ▶ cplus : CNat → CNat → CNat")

#bi[or more directly:][也可以更直接地定义：]

#code("cplus = λm:CNat. λn:CNat.\n    λX. λs:X→X. λz:X. m [X] s (n [X] s z);\n  ▶ cplus : CNat → CNat → CNat")

#bi[If our language also includes primitive numbers (Figure 8-2), then we can convert from Church numerals to ordinary ones using the following function:][如果我们的语言还包含基本数值（图 8-2），那么可以用下面的函数把丘奇数转换为普通数值：]

#code("cnat2nat = λm:CNat. m [Nat] (λx:Nat. succ(x)) 0;\n  ▶ cnat2nat : CNat → Nat")

#bi[This allows us to verify that our operations on Church numerals actually compute the desired arithmetic functions:][这使我们能够验证：我们对丘奇数的运算确实计算了所需的算术函数：]

#code("cnat2nat (cplus (csucc c0) (csucc (csucc c0)));\n  ▶ 3 : Nat")

#bi[#text(weight: "bold")[Exercise 23.4.6 [Recommended, « «]]: Write a function iszero that will return tru when applied to the Church numeral c0 and fls otherwise. #h(1fr) □][#text(weight: "bold")[练习 23.4.6［推荐，« «］]：写一个函数 iszero，当应用于丘奇数 c0 时返回 tru，否则返回 fls。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 23.4.7 [« « «]]: Verify that the terms][#text(weight: "bold")[练习 23.4.7 [« « «]]：验证下列项]

#code("ctimes = λm:CNat. λn:CNat.\n    λX. λs:X→X. n [X] (m [X] s);\n  ▶ ctimes : CNat → CNat → CNat\ncexp = λm:CNat. λn:CNat.\n    λX. n [X→X] (m [X]);\n  ▶ cexp : CNat → CNat → CNat")

#bi[have the indicated types.][具有所指出的类型。]

#bi[Give an informal argument that they implement the arithmetic multiplication and exponentiation operators. #h(1fr) □][请给出一个非形式论证，说明它们实现了算术乘法与指数运算。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 23.4.8 [Recommended, « «]]: Show that the type][#text(weight: "bold")[练习 23.4.8［推荐，« «］]：证明类型]

#rule-box(
  premises: (),
  conclusion: (([$"PairNat" = forall X . ("CNat" -> "CNat" -> X) -> X ;$],),),
)

#bi[can be used to represent pairs of numbers, by writing functions][可以用来表示数值的序对：请写出函数]

#rule-box(
  premises: (),
  conclusion: (
    ([$"pairNat" : "CNat" -> "CNat" -> "PairNat" ;$],),
    ([$"fstNat" : "PairNat" -> "CNat" ;$],),
    ([$"sndNat" : "PairNat" -> "CNat" ;$],),
  ),
)

#bi[for constructing elements of this type from pairs of numbers and for accessing their first and second components. #h(1fr) □][用于从数值序对构造该类型的元素，并访问其第一个与第二个分量。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 23.4.9 [Recommended, « « «]]: Use the functions defined in Exercise 23.4.8 to write a function pred that computes the predecessor of a Church numeral (returning 0 if its input is 0).][#text(weight: "bold")[练习 23.4.9［推荐，« « «］]：用练习 23.4.8 中定义的函数写一个函数 pred，计算丘奇数的前驱（若输入为 0 则返回 0）。]

#bi[Hint: the key idea is developed in the example in §5.2.][提示：关键想法在 §5.2 的例子中展开。]

#bi[Define a function f : PairNat→PairNat that maps the pair (i, j) into (i + 1, i)—that is, it throws away the second component of its argument, copies the first component to the second, and increments the first.][定义函数 $f : "PairNat" -> "PairNat"$，它把序对 $(i, j)$ 映射为 $(i + 1, i)$——也就是说，它丢弃参数的第二分量，把第一分量复制到第二分量，并把第一分量加一。]

#bi[Then n applications of f to the starting pair (0, 0) yields the pair (n, n − 1), from which we extract the predecessor of n by projecting the second component. #h(1fr) □][于是，把 $f$ 应用于起始序对 $(0, 0)$ 共 $n$ 次，得到序对 $(n, n - 1)$；再从其中投射出第二分量，即得到 $n$ 的前驱。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 23.4.10 [« « «]]: There is another way of computing the predecessor function on Church numerals.][#text(weight: "bold")[练习 23.4.10 [« « «]]：还有另一种计算丘奇数前驱函数的方法。]

#bi[Let k stand for the untyped lambda-term λx. λy. x and i for λx. x.][令 $k$ 表示无类型 lambda 项 $lambda x . lambda y . x$，$i$ 表示 $lambda x . x$。]

#bi[The untyped lambda-term][无类型 lambda 项]

#code("vpred = λn. λs. λz. n (λp. λq. q (p s)) (k z) i")

#bi[(from Barendregt, 1992, who attributes it to J. Velmans) computes the predecessor of an untyped Church numeral.][（出自 Barendregt, 1992；他把该式归功于 J. Velmans）计算无类型丘奇数的前驱。]

#bi[Show that this term can be typed in System F by adding type abstractions and applications as necessary and annotating the bound variables in the untyped term with appropriate types.][证明：通过按需添加类型抽象与类型应用，并给无类型项中的约束变量标注适当的类型，这个项可以在 System F 中定型。]

#bi[For extra credit, explain why it works! #h(1fr) □][附加题：解释它为什么有效！#h(1fr) □]

#subsec("", [Encoding Lists], [编码列表])

#bi[As a final example, let us extend the Church encodings of numbers to lists.][作为最后一个例子，让我们把数值的丘奇编码扩展到列表。]

#bi[This is a nice demonstration of the expressive power of pure System F, since it shows that all of the programming examples in the subsection above on polymorphic list manipulation can actually be expressed in the pure language.][这很好地展示了纯 System F 的表达力，因为它表明：上一小节关于多态列表操作的所有编程例子，其实都能在纯语言中表达。]

#bi[(For convenience, we do use the fix construct for defining general recursive functions, but essentially the same constructions can be carried out without it.][（为方便起见，我们确实使用 fix 构造来定义一般递归函数；但本质上相同的构造不用它也能完成。]

#bi[See Exercises 23.4.11 and 23.4.12.)][见练习 23.4.11 与 23.4.12。）]

#bi[We saw in Exercise 5.2.8 that lists can be encoded in the untyped lambda-calculus in a fashion quite similar to the encoding of natural numbers.][我们在练习 5.2.8 中看到，列表可以一种与自然数编码十分相似的方式在无类型 lambda 演算中编码。]

#bi[In effect, a number in unary notation is like a list of dummy elements.][实际上，一元记法中的数就像一个由哑元素组成的列表。]

#bi[Generalizing this idea to elements of any type, we arrive at a Church encoding for lists, where a list with elements x, y, and z is represented as a function that, given any function f and starting value v, calculates f x (f y (f z v)).][把这一想法推广到任意类型的元素，就得到列表的丘奇编码：元素为 $x$、$y$、$z$ 的列表表示为一个函数，给定任意函数 $f$ 与起始值 $v$，它计算 $f x (f y (f z v))$。]

#bi[In OCaml terminology, a list is represented as its own fold_right function.][用 OCaml 的术语说，列表被表示为它自己的 #raw("fold_right") 函数。]

#bi[The type List X of lists with elements of type X is defined as follows:][元素类型为 $X$ 的列表类型 $"List" X$ 定义如下：]

#code("List X = ∀R. (X→R→R) → R → R;")

#bi[The nil value for this representation of lists easy to write.][这种列表表示下的 nil 值很容易写出。]

#code("nil = λX. (λR. λc:X→R→R. λn:R. n) as List X;\n  ▶ nil : ∀X. List X")

#bi[The cons and isnil operations are also easy:][cons 与 isnil 操作也很容易：]

#code("cons = λX. λhd:X. λtl:List X.\n    (λR. λc:X→R→R. λn:R. c hd (tl [R] c n)) as List X;\n  ▶ cons : ∀X. X → List X → List X\nisnil = λX. λl:List X. l [Bool] (λhd:X. λtl:Bool. false) true;\n  ▶ isnil : ∀X. List X → Bool")

#bi[For the head operation, we need to work a little harder.][对于 head 操作，我们需要多费点功夫。]

#bi[The first difficulty is what to do about head of the empty list.][第一个困难是空列表的 head 该怎么办。]

#bi[We can address this by recalling that, if we have a general fixed point operator in the language, we can use it to construct an expression of any type.][回顾一下：如果语言中有一般的固定点算子，就可以用它构造任意类型的表达式，由此可以解决这个困难。]

#bi[In fact, using type abstraction, we can go further and write a single, uniform function that, given a type X, yields a function from Unit to X that diverges when applied to unit.][事实上，利用类型抽象，我们可以更进一步，写出单个统一的函数：给定类型 $X$，它产生一个从 Unit 到 $X$ 的函数，该函数应用于 unit 时会发散。]

#code("diverge = λX. λ_:Unit. fix (λx:X. x);\n  ▶ diverge : ∀X. Unit → X")

#bi[Now we can use diverge [X] unit as the “result” of head [X] nil.][现在可以把 diverge [X] unit 用作 head [X] nil 的「结果」。]

#code("head = λX. λl:List X. l [X] (λhd:X. λtl:X. hd) (diverge [X] unit);\n  ▶ head : ∀X. List X → X")

#bi[Unfortunately, this definition is not yet quite what we want: it will always diverge, even when applied to non-empty lists.][不幸的是，这个定义还不是我们想要的样子：它总会发散，即使应用于非空列表也是如此。]

#bi[To get the right behavior, we need to reorganize it a little so that diverge[X] is not actually passed its Unit argument when it is supplied as an argument to l.][要得到正确的行为，我们需要稍作重组，使得 diverge[X] 作为参数传给 $l$ 时，并不真正接收它的 Unit 参数。]

#bi[This is accomplished by removing the unit argument and changing the type of the first argument to l correspondingly:][做法是去掉 unit 参数，并相应地改变 $l$ 的第一个参数的类型：]

#code("head =\n  λX. λl:List X.\n    (l [Unit→X] (λhd:X. λtl:Unit→X. λ_:Unit. hd) (diverge [X]))\n      unit;\n  ▶ head : ∀X. List X → X")

#bi[That is, l is applied to a function of type X→(Unit→X)→(Unit→X) and a base value of type Unit→X, and it constructs a function of type Unit→X.][也就是说，$l$ 被应用于一个类型为 $X -> ("Unit" -> X) -> ("Unit" -> X)$ 的函数，以及一个类型为 $"Unit" -> X$ 的基值，并构造出一个类型为 $"Unit" -> X$ 的函数。]

#bi[In the case where l represents the empty list, this result will be diverge[X]; but in the case where l represents a non-empty list, the result will be a function that takes unit and returns the head element of l.][当 $l$ 表示空列表时，这个结果就是 diverge[X]；但当 $l$ 表示非空列表时，结果将是一个接受 unit 并返回 $l$ 的头元素的函数。]

#bi[The result from l is applied to unit at the end to get the actual head element (or, if we are unlucky, diverge), so that head has the type we expect.][最后，来自 $l$ 的结果被应用于 unit，以得到真正的头元素（或者，如果我们不走运，就得到 diverge），从而使 head 具有我们所期望的类型。]

#bi[For the tail function, we use the abbreviation Pair X Y (generalizing the PairNat type from Exercise 23.4.8) for the Church encoding of pairs with first component of type X and second component of type Y:][对于 tail 函数，我们使用缩写 $"Pair" X Y$（它推广了练习 23.4.8 中的 PairNat 类型），表示第一个分量为 $X$、第二个分量为 $Y$ 的序对的丘奇编码：]

#code("Pair X Y = ∀R. (X→Y→R) → R;")

#bi[The operations on pairs are simple generalizations of the operations on the type PairNat above:][序对上的操作，是上述 PairNat 类型上操作的简单推广：]

#code("▶ pair : ∀X. ∀Y. X → Y → Pair X Y\nfst : ∀X. ∀Y. Pair X Y → X\nsnd : ∀X. ∀Y. Pair X Y → Y")

#bi[Now the tail function can be written like this:][现在 tail 函数可以这样写：]

#code("tail =\n  λX. λl: List X.\n    (fst [List X] [List X] (\n       l [Pair (List X) (List X)]\n         (λhd: X. λtl: Pair (List X) (List X).\n            pair [List X] [List X]\n              (snd [List X] [List X] tl)\n              (cons [X] hd (snd [List X] [List X] tl)))\n         (pair [List X] [List X] (nil [X]) (nil [X]))));\n  ▶ tail : ∀X. List X → List X")

#bi[#text(weight: "bold")[Exercise 23.4.11 [« «]]: Strictly speaking, the examples in this subsection have not been expressed in pure System F, since we used the fix operator to construct a value to be “returned” when head is applied to an empty list.][#text(weight: "bold")[练习 23.4.11 [« «]]：严格来说，本小节的例子并未用纯 System F 表达，因为我们使用了 fix 算子来构造 head 应用于空列表时「返回」的值。]

#bi[Write an alternative version of head that takes an extra parameter to be returned (instead of diverging) when the list is empty. #h(1fr) □][请写出 head 的另一种版本：它多接受一个参数，当列表为空时返回该参数（而不是发散）。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 23.4.12 [Recommended, « « «]]: In pure System F (without fix), write a function insert of type][#text(weight: "bold")[练习 23.4.12［推荐，« « «］]：在纯 System F（不含 fix）中，写一个类型如下的函数 insert]

#rule-box(
  premises: (),
  conclusion: (([$forall X . (X -> X -> "Bool") -> "List" X -> X -> "List" X$],),),
)

#bi[that takes a comparison function, a sorted list, and a new element, and inserts the element into the list at the appropriate point (i.e., after all the elements smaller than it).][它接受一个比较函数、一个有序列表和一个新元素，并把该元素插入列表中合适的位置（即所有比它小的元素之后）。]

#bi[Next, use insert to build a sorting function for lists in pure System F. #h(1fr) □][接下来，用 insert 在纯 System F 中构造一个列表排序函数。#h(1fr) □]

#sec("23.5", [Basic Properties], [基本性质])

#bi[The fundamental properties of System F are very similar to those of the simply typed lambda-calculus.][System F 的基本性质与简单类型 lambda 演算非常相似。]

#bi[In particular, the proofs of type preservation and progress are straightforward extensions of the ones we saw in Chapter 9.][特别是，类型维型性与可进性的证明，是第 9 章所见证明的直接扩展。]

#thm("Theorem", "定理", "23.5.1", [Preservation], [维型性])

#bi[If Γ ⊢ t : T and t→ t′, then Γ ⊢ t′ : T. #h(1fr) □][若 $Gamma tack t : T$ 且 $t -> t'$，则 $Gamma tack t' : T$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « « «]. #h(1fr) □][*证明：*练习［推荐，« « «］。#h(1fr) □]

#thm("Theorem", "定理", "23.5.2", [Progress], [可进性])

#bi[If t is a closed, well-typed term, then either t is a value or else there is some t′ with t→ t′. #h(1fr) □][若 $t$ 是闭的良类型项，则 $t$ 要么是值，要么存在某个 $t'$ 使得 $t -> t'$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « « «]. #h(1fr) □][*证明：*练习［推荐，« « «］。#h(1fr) □]

#bi[System F also shares with λ→ the property of normalization—the fact that the evaluation of every well-typed program terminates.][System F 还与 λ→ 共有规范化性质——即每个良类型程序的求值都会终止。]

#bi[Unlike the type safety theorems above, normalization is quite difficult to prove (indeed, it is somewhat astonishing that it holds at all, considering that we can code things like sorting functions in the pure language, as we did in Exercise 23.4.12, without resorting to fix).][与上面的类型安全定理不同，规范化性质相当难以证明（想到我们可以在纯语言中像练习 23.4.12 那样，不用 fix 就编写排序函数之类的程序，它竟然成立，多少有些令人惊讶）。]

#bi[This proof, based on a generalization of the method presented in Chapter 12, was a major achievement of Girard’s doctoral thesis (1972; also see Girard, Lafont, and Taylor, 1989).][这个证明基于第 12 章所述方法的推广，是 Girard 博士论文（1972；另见 Girard, Lafont, and Taylor, 1989）的一项重大成就。]

#bi[Since then, his proof technique has been analyzed and reworked by many others; see Gallier (1990).][此后，他的证明技术被许多人分析和改写；见 Gallier（1990）。]

#thm("Theorem", "定理", "23.5.3", [Normalization], [规范化])

#bi[Well-typed System F terms are normalizing. #h(1fr) □][良类型的 System F 项都是规范化的。#h(1fr) □]

#sec("23.6", [Erasure, Typability, and Type Reconstruction], [类型擦除、可定型性与类型重构])

#bi[As we did for λ→ in §9.5, we can define a type erasure function mapping System F terms to untyped lambda-terms by stripping out all their type annotations (including all type abstractions and applications):][正如我们在 §9.5 对 λ→ 所做的那样，我们可以定义一个类型擦除函数，通过剥去 System F 项的所有类型标注（包括所有类型抽象与类型应用），把它们映射为无类型 lambda 项：]

#code("erase(x) = x\nerase(λx:T1. t2) = λx. erase(t2)\nerase(t1 t2) = erase(t1) erase(t2)\nerase(λX. t2) = erase(t2)\nerase(t1 [T2]) = erase(t1)")

#bi[A term M in the untyped lambda-calculus is said to be typable in System F if there is some well-typed term t such that erase(t) = m.][若存在某个良类型项 $t$ 使得 $"erase"(t) = m$，则称无类型 lambda 演算中的项 $M$ 在 System F 中可定型。]

#bi[The type reconstruction problem then asks, given an untyped term m, whether we can find some well-typed term that erases to m.][类型重构问题于是问：给定无类型项 $m$，能否找到某个良类型项，使它擦除后得到 $m$。]

#bi[Type reconstruction for System F was one of the longest-standing problems in the programming languages literature, remaining open from the early 1970s until it was finally settled (negatively) by Wells in the early 1990s.][System F 的类型重构曾是程序设计语言文献中悬置最久的问题之一，从 1970 年代初一直开放，直到 1990 年代初才由 Wells 最终（否定地）解决。]

#thm("Theorem", "定理", "23.6.1", [Wells, 1994], [Wells, 1994])

#bi[It is undecidable whether, given a closed term m of the untyped lambda-calculus, there is some well-typed term t in System F such that erase(t) = m. #h(1fr) □][给定无类型 lambda 演算的闭项 $m$，是否存在 System F 中的某个良类型项 $t$ 使得 $"erase"(t) = m$，这是不可判定的。#h(1fr) □]

#bi[Not only full type reconstruction but also various forms of partial type reconstruction are known to be undecidable for System F.][已知对 System F 来说，不仅完全类型重构不可判定，各种形式的部分类型重构也不可判定。]

#bi[For example, consider the following “partial erasure” function, which leaves intact all typing annotations except the arguments to type applications:][例如，考虑下面的「部分擦除」函数，它保留所有类型标注，唯独去掉类型应用的实参：]

#code("erasep(x) = x\nerasep(λx:T1. t2) = λx:T1. erasep(t2)\nerasep(t1 t2) = erasep(t1) erasep(t2)\nerasep(λX. t2) = λX. erasep(t2)\nerasep(t1 [T2]) = erasep(t1) []")

#bi[Note that type applications are still marked (with empty square brackets) in the erased terms; we can see where they must occur, but not what type must be supplied.][注意，在擦除后的项中，类型应用仍有标记（用空方括号）；我们能看出它们必须出现在哪里，却看不出必须提供什么类型。]

#thm("Theorem", "定理", "23.6.2", [Boehm 1985, 1989], [Boehm 1985, 1989])

#bi[It is undecidable whether, given a closed term s in which type applications are marked but the arguments are omitted, there is some well-typed System F term t such that erasep(t) = s. #h(1fr) □][给定一个类型应用已标记但实参已省略的闭项 $s$，是否存在某个良类型的 System F 项 $t$ 使得 $"erasep"(t) = s$，这是不可判定的。#h(1fr) □]

#bi[Boehm showed that this form of type reconstruction was just as hard as higher-order unification, hence undecidable.][Boehm 表明，这种形式的类型重构与高阶合一一样困难，因而不可判定。]

#bi[Interestingly, this negative result led directly to a useful partial type reconstruction technique (Pfenning, 1988, 1993a) based on Huet’s earlier work on efficient semi-algorithms for higher-order unification (Huet, 1975).][有趣的是，这一否定结果直接促成了一种有用的部分类型重构技术（Pfenning, 1988, 1993a），它基于 Huet 早先关于高效高阶合一半算法的工作（Huet, 1975）。]

#bi[Later improvements in this line of development have included using a more refined algorithm for higher-order constraint solving (Dowek, Hardin, Kirchner, and Pfenning, 1996), eliminating the troublesome possibilities of nontermination or generation of nonunique solutions.][这一发展方向后来的改进包括使用更精细的高阶约束求解算法（Dowek, Hardin, Kirchner, and Pfenning, 1996），消除了不终止或产生非唯一解这些棘手可能性。]

#bi[Experience with related algorithms in languages such as LEAP (Pfenning and Lee, 1991), Elf (Pfenning, 1989), and FX (O’Toole and Gifford, 1989) has shown them to be quite well behaved in practice.][在 LEAP（Pfenning and Lee, 1991）、Elf（Pfenning, 1989）与 FX（O’Toole and Gifford, 1989）等语言中使用相关算法的经验表明，它们在实践中表现相当良好。]

#bi[A different approach to partial type reconstruction was sparked by Perry’s observation that first-class existential types (see Chapter 24) can be integrated with ML’s datatype mechanism (Perry, 1990); the idea was further developed by Läufer and Odersky (Läufer, 1992; Läufer and Odersky, 1994).][另一条部分类型重构的途径，源于 Perry 的观察：一等的存在类型（见第 24 章）可以与 ML 的数据类型机制集成（Perry, 1990）；这一想法由 Läufer 与 Odersky 进一步发展（Läufer, 1992; Läufer and Odersky, 1994）。]

#bi[In essence, datatype constructors and destructors can be regarded as explicit type annotations, marking where values must be injected into and projected from disjoint union types, where recursive types must be folded and unfolded, and (when existentials are added) where packing and unpacking must occur.][本质上，数据类型构造器与解构器可以看作显式的类型标注，标出值必须在何处注入不相交并类型、从何处投射出来，递归类型必须在何处折叠与展开，以及（加入存在类型时）打包与解包必须发生在何处。]

#bi[This idea was extended to include first-class (impredicative) universal quantifiers by Rémy (1994).][Rémy（1994）把这一想法扩展到了包含一等（非直谓）全称量词的情形。]

#bi[A more recent proposal by Odersky and Läufer (1996), further developed by Garrigue and Rémy (1997), conservatively extends ML-style type reconstruction by allowing programmers to explicitly annotate function arguments with types, which may (unlike the annotations that can be inferred automatically) contain embedded universal quantifiers, thus partly bridging the gap between ML and more powerful impredicative systems.][Odersky 与 Läufer（1996）较近的一项提案由 Garrigue 与 Rémy（1997）进一步发展：它保守地扩展 ML 式类型重构，允许程序员用类型显式标注函数参数；这些类型（不同于可自动推断的标注）可以包含内嵌的全称量词，从而部分弥合了 ML 与更强大的非直谓系统之间的差距。]

#bi[This family of approaches to type reconstruction has the advantage of relative simplicity and clean integration with the polymorphism of ML.][这一族类型重构方法的优点是相对简单，并且能与 ML 的多态干净地集成。]

#bi[A pragmatic approach to partial type reconstruction for systems involving both subtyping and impredicative polymorphism, called local type inference (or local type reconstruction), was proposed by Pierce and Turner (1998; also see Pierce and Turner, 1997; Hosoya and Pierce, 1999).][针对同时涉及子类型化与非直谓多态的系统，Pierce 与 Turner（1998；另见 Pierce and Turner, 1997; Hosoya and Pierce, 1999）提出了一种实用的部分类型重构方法，称为局部类型推断（或局部类型重构）。]

#bi[Local type inference has appeared in several recent language designs, including GJ (Bracha, Odersky, Stoutamire, and Wadler, 1998) and Funnel (Odersky and Zenger, 2001), the latter introducing a more powerful form called colored local type inference (Odersky, Zenger, and Zenger, 2001).][局部类型推断已出现在若干近期的语言设计中，包括 GJ（Bracha, Odersky, Stoutamire, and Wadler, 1998）与 Funnel（Odersky and Zenger, 2001）；后者引入了一种更强大的形式，称为着色局部类型推断（Odersky, Zenger, and Zenger, 2001）。]

#bi[A simpler but less predictable greedy type inference algorithm was proposed by Cardelli (1993); similar algorithms have also been used in proofcheckers for dependent type theories, such as NuPrl (Howe, 1988) and Lego (Pollack, 1990).][Cardelli（1993）提出了一种更简单但可预测性较差的贪心类型推断算法；类似的算法也用于依赖类型理论的证明检查器，例如 NuPrl（Howe, 1988）与 Lego（Pollack, 1990）。]

#bi[The idea here is that any type annotation may be omitted by the programmer: a fresh unification variable X will be generated for each one by the parser.][其想法是：程序员可以省略任何类型标注，解析器会为每个省略处生成一个新的合一变量 $X$。]

#bi[During typechecking, the subtype-checking algorithm may be asked to check whether some type S is a subtype T, where both S and T may contain unification variables.][在类型检查过程中，子类型检查算法可能被要求检查某个类型 $S$ 是否为类型 $T$ 的子类型，其中 $S$ 与 $T$ 都可能包含合一变量。]

#bi[Subtype-checking proceeds as usual until a subgoal of the form X <: T or T <: X is encountered, at which point X is instantiated to T, thus satisfying the immediate constraint in the simplest possible way.][子类型检查照常进行，直到遇到形如 $X <: T$ 或 $T <: X$ 的子目标；此时把 $X$ 实例化为 $T$，从而以尽可能简单的方式满足当下的约束。]

#bi[However, setting X to T may not be the best possible choice, and this may cause later subtype-checks for types involving X to fail when a different choice would have allowed them to succeed; but, again, practical experience with this algorithm in Cardelli’s implementation and in an early version of the Pict language (Pierce and Turner, 2000) shows that the algorithm’s greedy choice is correct in nearly all cases.][然而，把 $X$ 设为 $T$ 未必是最佳选择；这可能使以后涉及 $X$ 的子类型检查失败，而换一个选择本可成功。但同样，在 Cardelli 的实现以及 Pict 语言早期版本（Pierce and Turner, 2000）中使用该算法的实际经验表明，其贪心选择在几乎所有情况下都是正确的。]

#bi[However, when it goes wrong, the greedy algorithm’s behavior can be quite puzzling to the programmer, yielding mysterious errors far from the point where a suboptimal instantiation is made.][不过，一旦出错，贪心算法的行为可能让程序员相当困惑：它会在远离次优实例化之处产生莫名其妙的错误。]

#bi[#text(weight: "bold")[Exercise 23.6.3 [« « « «]]: The normalization property implies that the untyped term omega = (λx. x x) (λy. y y) cannot be typed in System F, since reduction of omega never reaches a normal form.][#text(weight: "bold")[练习 23.6.3 [« « « «]]：规范化性质意味着无类型项 $omega = (lambda x . x x) (lambda y . y y)$ 不能在 System F 中定型，因为 $omega$ 的归约永远到达不了范式。]

#bi[However, it is possible to give a more direct, “combinatorial” proof of this fact, using just the rules defining the typing relation.][不过，仅使用定义定型关系的规则，也可以对这个事实给出一个更直接的「组合式」证明。]

#bi[#text(weight: "bold")[1.] Let us call a System F term exposed if it is a variable, an abstraction λx:T.t, or an application t s (i.e., if it is not a type abstraction λX.t or type application t [S]).][#text(weight: "bold")[1.] 我们把 System F 项称为暴露的，若它是变量、抽象 $lambda x : T . t$ 或应用 $t s$（也就是说，它不是类型抽象 $lambda X . t$，也不是类型应用 $t [S]$）。]

#bi[Show that if t is well typed (in some context) and erase(t) = m, then there is some exposed term s such that erase(s) = m and s is well typed (possibly in a different context).][证明：若 $t$（在某个上下文中）是良类型的，且 $"erase"(t) = m$，则存在某个暴露项 $s$，使得 $"erase"(s) = m$，且 $s$（可能在另一个上下文中）是良类型的。]

#bi[#text(weight: "bold")[2.] Write λX.t as shorthand for a nested sequence of type abstractions of the form λX1. . . λXn.t.][#text(weight: "bold")[2.] 把 $lambda X . t$ 作为形如 $lambda X_1 . ... lambda X_n . t$ 的嵌套类型抽象序列的简写。]

#bi[Similarly, write t [A] for a nested sequence of type applications ((t [A1]) . . . [An−1]) [An] and ∀X.T for a nested sequence of polymorphic types ∀X1. . . ∀Xn.T.][类似地，把 $t [A]$ 作为嵌套类型应用序列 $((t [A_1]) ... [A_(n-1)]) [A_n]$ 的简写，把 $forall X . T$ 作为嵌套多态类型序列 $forall X_1 . ... forall X_n . T$ 的简写。]

#bi[Note that these sequences are allowed to be empty.][注意，这些序列允许为空。]

#bi[For example, if X is the empty sequence of type variables, then ∀X.T is just T.][例如，若 $X$ 是空的类型变量序列，则 $forall X . T$ 就只是 $T$。]

#bi[Show that if erase(t) = m and Γ ⊢ t : T, then there exists some s of the form λX. (u [A]), for some sequence of type variables X, some sequence of types A, and some exposed term u, with erase(s) = m and Γ ⊢ s : T.][证明：若 $"erase"(t) = m$ 且 $Gamma tack t : T$，则存在某个形如 $lambda X . (u [A])$ 的 $s$，其中 $X$ 是某个类型变量序列、$A$ 是某个类型序列、$u$ 是某个暴露项，且满足 $"erase"(s) = m$ 与 $Gamma tack s : T$。]

#bi[#text(weight: "bold")[3.] Show that if t is an exposed term of type T (under Γ) and erase(t) = m n, then t has the form s u for some terms s and u such that erase(s) = m and erase(u) = n, with Γ ⊢ s : U→T and Γ ⊢ u : U.][#text(weight: "bold")[3.] 证明：若 $t$ 是（在 $Gamma$ 下）类型为 $T$ 的暴露项，且 $"erase"(t) = m n$，则 $t$ 形如 $s u$，其中 $s$ 与 $u$ 是某些项，满足 $"erase"(s) = m$、$"erase"(u) = n$，并且 $Gamma tack s : U -> T$、$Gamma tack u : U$。]

#bi[#text(weight: "bold")[4.] Suppose x:T ∈ Γ. Show that if Γ ⊢ u : U and erase(u) = x x, then either (a) T = ∀X.Xi, where Xi ∈ X, or else (b) T = ∀X1X2.T1→T2, where [X1X2 ↦ A]T1 = [X1 ↦ B](∀Z.T1→T2) for some sequences of types A and B with |A| = |X1X2| and |B| = |X1|.][#text(weight: "bold")[4.] 设 $x : T in Gamma$。证明：若 $Gamma tack u : U$ 且 $"erase"(u) = x x$，则要么 (a) $T = forall X . X_i$，其中 $X_i in X$；要么 (b) $T = forall X_1 X_2 . T_1 -> T_2$，其中 $[X_1 X_2 |-> A] T_1 = [X_1 |-> B](forall Z . T_1 -> T_2)$，$A$ 与 $B$ 是某些类型序列，满足 $|A| = |X_1 X_2|$ 且 $|B| = |X_1|$。]

#bi[#text(weight: "bold")[5.] Show that if erase(s) = λx.m and Γ ⊢ s : S, then S has the form ∀X.S1→S2, for some X, S1, and S2.][#text(weight: "bold")[5.] 证明：若 $"erase"(s) = lambda x . m$ 且 $Gamma tack s : S$，则 $S$ 形如 $forall X . S_1 -> S_2$，其中 $X$、$S_1$ 与 $S_2$ 为某些对象。]

#bi[#text(weight: "bold")[6.] Define the leftmost leaf of a type T as follows:][#text(weight: "bold")[6.] 如下定义类型 $T$ 的最左叶：]

#code("leftmost-leaf(X) = X\nleftmost-leaf(S→T) = leftmost-leaf(S)\nleftmost-leaf(∀X.S) = leftmost-leaf(S).")

#bi[Show that if [X1X2 ↦ A](∀Y.T1) = [X1 ↦ B](∀Z.(∀Y.T1)→T2), then it must be the case that leftmost-leaf(T1) = Xi for some Xi ∈ X1X2.][证明：若 $[X_1 X_2 |-> A](forall Y . T_1) = [X_1 |-> B](forall Z . (forall Y . T_1) -> T_2)$，则必有 $"leftmost-leaf"(T_1) = X_i$，其中 $X_i in X_1 X_2$。]

#bi[#text(weight: "bold")[7.] Show that omega is not typable in System F. #h(1fr) □][#text(weight: "bold")[7.] 证明 $omega$ 在 System F 中不可定型。#h(1fr) □]

#sec("23.7", [Erasure and Evaluation Order], [类型擦除与求值顺序])

#bi[The operational semantics given to System F in Figure 23-1 is a type-passing semantics: when a polymorphic function meets a type argument, the type is actually substituted into the body of the function.][图 23-1 给 System F 的操作语义是一种传类型语义：当多态函数遇到类型实参时，类型会被真正替换到函数体里。]

#bi[The ML implementation of System F in Chapter 25 does exactly this.][第 25 章中 System F 的 ML 实现正是这样做的。]

#bi[In a more realistic interpreter or compiler for a programming language based on System F, this manipulation of types at run time could impose a significant cost.][在基于 System F 的程序设计语言的更现实的解释器或编译器中，这种运行时的类型操作可能带来可观的开销。]

#bi[Moreover, it is easy to see that type annotations play no significant role at run time, in the sense that no run-time decisions are made on the basis of types: we can take a well-typed program, rewrite its type annotations in an arbitrary way, and obtain a program that behaves just the same.][此外，容易看出类型标注在运行时并不起重要作用：不会有任何运行时决策是依据类型作出的——我们可以取一个良类型程序，任意改写其类型标注，得到的程序行为完全相同。]

#bi[For these reasons, many polymorphic languages instead adopt a type-erasure semantics, where, after the typechecking phase, all the types are erased and the resulting untyped terms are interpreted or compiled to machine code.][由于这些原因，许多多态语言转而采用类型擦除语义：在类型检查阶段之后擦除所有类型，再对所得的无类型项进行解释或编译为机器码。]

#bi[However, in a full-blown programming language, which may include side-effecting features such as mutable reference cells or exceptions, the type-erasure function needs to be defined a little more delicately than the full erasure function in §23.6.][然而，在一门成熟的程序设计语言中（可能包含可变引用单元或异常等带副作用的特性），类型擦除函数需要定义得比 §23.6 中的完全擦除函数更精细一些。]

#bi[For example, if we extend System F with an exception-raising primitive error (§14.1), then the term][例如，如果我们给 System F 增加一个抛出异常的基本构造 error（§14.1），那么项]

#code("let f = (λX.error) in 0;")

#bi[evaluates to 0 because λX.error is a syntactic value and the error in its body is never evaluated, while its erasure][求值为 0，因为 $lambda X . "error"$ 是一个语法值，其体内的 error 永远不会被求值；而它的擦除结果]

#code("let f = error in 0;")

#bi[raises an exception when evaluated.#footnote[This is related to the problem we saw with the unsound combination of references and ML-style let-polymorphism in §22.7. The generalization of the let-body in that example corresponds to the explicit type abstraction here. #text(font: cjk-font)[这与我们在 §22.7 中看到的引用与 ML 式 let-多态的不健全组合问题有关。该例中对 let 体所作的推广，对应于这里的显式类型抽象。]]][在求值时抛出异常。]

#bi[What this shows is that type abstractions do play a significant semantic role, since they stop evaluation under a call-by-value evaluation strategy and hence can postpone or prevent the evaluation of side-effecting primitives.][这说明类型抽象确实起着重要的语义作用：在按值调用求值策略下，它们会阻止求值继续进行，因而能推迟或阻止带副作用基本构造的求值。]

#bi[#text(weight: "bold")[Exercise 23.7.1 [« «]]: Translate the unsound example on page 335 into System F extended with references (Figure 13-1). #h(1fr) □][#text(weight: "bold")[练习 23.7.1 [« «]]：把第 335 页的不健全例子翻译成带引用的 System F（图 13-1）。#h(1fr) □]

#bi[We can repair this discrepancy by introducing a new form of erasure appropriate for call-by-value evaluation, in which we erase a type abstraction to a term-abstraction][我们可以引入一种适合按值调用求值的新擦除形式来弥补这一差异：把类型抽象擦除为项抽象]

#code("erasev(x) = x\nerasev(λx:T1. t2) = λx. erasev(t2)\nerasev(t1 t2) = erasev(t1) erasev(t2)\nerasev(λX. t2) = λ_. erasev(t2)\nerasev(t1 [T2]) = erasev(t1) dummyv")

#bi[where dummyv is some arbitrary untyped value, such as unit.][其中 dummyv 是某个任意的无类型值，例如 unit。]

#bi[The appropriateness of this new erasure function is expressed by the observation that it “commutes” with untyped evaluation, in the sense that erasure and evaluation can be performed in either order:][这种新擦除函数的适当性，可由下述观察表达：它与无类型求值「可交换」，也就是说，擦除与求值可以按任意顺序进行：]

#thm("Theorem", "定理", "23.7.2", "", "")

#bi[If erasev(t) = u, then either (1) both t and u are normal forms according to their respective evaluation relations, or (2) t→ t′ and u→ u′, with erasev(t′) = u′. #h(1fr) □][若 $"erasev"(t) = u$，则要么 (1) $t$ 与 $u$ 按各自的求值关系都是范式，要么 (2) $t -> t'$ 且 $u -> u'$，并且 $"erasev"(t') = u'$。#h(1fr) □]

#sec("23.8", [Fragments of System F], [System F 的片段])

#bi[The elegance and power of System F have earned it a central role in theoretical studies of polymorphism.][System F 的优雅与力量，使它在多态的理论研究中占据了核心地位。]

#bi[For language design, however, the loss of type reconstruction is sometimes considered to be too heavy a price to pay for a feature whose full power is seldom used.][然而，就语言设计而言，失去类型重构有时被认为代价过于沉重，不值得为一个其全部力量很少被用到的特性付出这样的代价。]

#bi[This has led to various proposals for restricted fragments of System F with more tractable reconstruction problems.][这导致了各种关于 System F 受限片段的提案，这些片段的类型重构问题更容易处理。]

#bi[The most popular of these is the let-polymorphism of ML (§22.7), which is sometimes called prenex polymorphism because it can be viewed as a fragment of System F in which type variables range only over quantifier-free types (monotypes) and in which quantified types (polytypes, or type schemes) are not allowed to appear on the left-hand sides of arrows.][其中最流行的是 ML 的 let-多态（§22.7），它有时被称为前束多态，因为它可以看作 System F 的一个片段：其中类型变量只在无量词类型（单态类型）上取值，且量词化类型（多态类型，或类型模式）不允许出现在箭头的左侧。]

#bi[The special role of let in ML makes the correspondence slightly tricky to state precisely; see Jim (1995) for details.][let 在 ML 中的特殊作用，使这一对应关系难以精确陈述；细节见 Jim（1995）。]

#bi[Another well-studied restriction of System F is rank-2 polymorphism, introduced by Leivant (1983) and further investigated by many others (see Jim, 1995, 1996).][另一个被充分研究的 System F 限制是二秩多态，由 Leivant（1983）引入，并由许多其他人进一步研究（见 Jim, 1995, 1996）。]

#bi[A type is said to be of rank 2 if no path from its root to a ∀ quantifier passes to the left of 2 or more arrows, when the type is drawn as a tree.][把类型画成树时，若从其根到某个 $forall$ 量词的路都不经过 2 个或更多箭头的左侧，则称该类型是二秩的。]

#bi[For example, (∀X.X→X)→Nat is of rank 2, as are Nat→Nat and Nat→(∀X.X→X)→Nat→Nat, but ((∀X.X→X)→Nat)→Nat is not.][例如，$(forall X . X -> X) -> "Nat"$ 是二秩的，$"Nat" -> "Nat"$ 与 $"Nat" -> (forall X . X -> X) -> "Nat" -> "Nat"$ 也是，但 $((forall X . X -> X) -> "Nat") -> "Nat"$ 不是。]

#bi[In the rank-2 system, all types are restricted to be of rank 2.][在二秩系统中，所有类型都被限制为二秩。]

#bi[This system is slightly more powerful than the prenex (ML) fragment, in the sense that it can assign types to more untyped lambda-terms.][这个系统比前束（ML）片段稍强，因为它能为更多无类型 lambda 项赋予类型。]

#bi[Kfoury and Tiuryn (1990) proved that the complexity of type reconstruction for the rank-2 fragment of System F is identical to that of ML (i.e., DExptime-complete).][Kfoury 与 Tiuryn（1990）证明，System F 的二秩片段的类型重构复杂度与 ML 相同（即 DExptime 完全的）。]

#bi[Kfoury and Wells (1999) gave the first correct type reconstruction algorithm for the rank 2 system and showed that type reconstruction for ranks 3 and higher of System F is undecidable.][Kfoury 与 Wells（1999）给出了二秩系统的第一个正确的类型重构算法，并证明 System F 中三秩及更高秩的类型重构是不可判定的。]

#bi[The rank-2 restriction can be applied to other powerful type constructors besides quantifiers.][二秩限制还可以应用于量词之外的其他强大类型构造器。]

#bi[For example, intersection types (see §15.7) can be restricted to rank 2 by excluding types in which an intersection appears to the left of 2 or more arrows (Kfoury, Mairson, Turbak, and Wells, 1999).][例如，交集类型（见 §15.7）可以通过排除交集出现在 2 个或更多箭头左侧的类型，来限制为二秩（Kfoury, Mairson, Turbak, and Wells, 1999）。]

#bi[The rank-2 fragments of System F and of the first-order intersection type system are closely related.][System F 的二秩片段与一阶交集类型系统的二秩片段密切相关。]

#bi[Indeed, Jim (1995) showed that they can type exactly the same untyped terms.][事实上，Jim（1995）表明它们能定型的无类型项完全相同。]

#sec("23.9", [Parametricity], [参数性])

#bi[Recall from §23.4 how we defined the type CBool of Church booleans][回忆 §23.4 中我们如何定义丘奇布尔的类型 CBool]

#code("CBool = ∀X.X→X→X;")

#bi[and the constants tru and fls:][以及常量 tru 与 fls：]

#code("tru = λX. λt:X. λf:X. t;\n  ▶ tru : CBool\nfls = λX. λt:X. λf:X. f;\n  ▶ fls : CBool")

#bi[Given the type CBool, we can actually write the definitions of tru and fls rather mechanically, simply by looking at the structure of the type.][给定类型 CBool，我们其实可以相当机械地写出 tru 与 fls 的定义，只需观察该类型的结构。]

#bi[Since CBool begins with a ∀, any value of type CBool must be a type abstraction, so tru and fls must both begin with a λX.][由于 CBool 以 $forall$ 开头，任何类型为 CBool 的值都必须是类型抽象，所以 tru 与 fls 都必须以 $lambda X$ 开头。]

#bi[Then, since the body of CBool is an arrow type X→X→X, every value of this type must take two arguments of type X—i.e., the bodies of tru and fls must each begin λt:X.λf:X.][然后，由于 CBool 的主体是箭头类型 $X -> X -> X$，该类型的每个值都必须接受两个类型为 $X$ 的参数——也就是说，tru 与 fls 的主体都必须以 $lambda t : X . lambda f : X$ 开头。]

#bi[Finally, since the result type of CBool is X, any value of type CBool must return an element of type X.][最后，由于 CBool 的结果类型是 $X$，任何类型为 CBool 的值都必须返回一个类型为 $X$ 的元素。]

#bi[But since X is a parameter, the only values of this type that we can possibly return are the bound variables t and f—we have no other way of obtaining or constructing values of this type ourselves.][但既然 $X$ 是一个参数，我们唯一可能返回的该类型值就是约束变量 $t$ 与 $f$——我们没有其他办法自行获得或构造该类型的值。]

#bi[In other words, tru and fls are essentially the only inhabitants of the type CBool.][换言之，tru 与 fls 本质上是类型 CBool 仅有的居留者。]

#bi[Strictly speaking, CBool contains some other terms like (λb:CBool.b) tru, but it is intuitively clear that every one of them must behave like either tru or fls.][严格来说，CBool 还包含一些其他项，如 $(lambda b : "CBool" . b) "tru"$，但直观上很清楚：其中每个项的行为都必然像 tru 或 fls。]

#bi[This observation is a simple consequence of a powerful principle known as parametricity, which formalizes the uniform behavior of polymorphic programs.][这一观察是一个称为参数性的强大原则的简单推论；参数性形式化了多态程序的一致行为。]

#bi[Parametricity was introduced by Reynolds (1974, 1983) and has been further explored, along with related notions, by Reynolds (1984, Reynolds and Plotkin, 1993), Bainbridge et al. (1990), Ma (1992), Mitchell (1986), Mitchell and Meyer (1985), Hasegawa (1991), Pitts (1987, 1989, 2000), Abadi, Cardelli, Curien, and Plotkin (Abadi, Cardelli, and Curien, 1993; Plotkin and Abadi, 1993; Plotkin, Abadi, and Cardelli, 1994), Wadler (1989, 2001), and others.][参数性由 Reynolds（1974, 1983）引入，并与相关概念一起由 Reynolds（1984; Reynolds and Plotkin, 1993）、Bainbridge et al.（1990）、Ma（1992）、Mitchell（1986）、Mitchell and Meyer（1985）、Hasegawa（1991）、Pitts（1987, 1989, 2000）、Abadi、Cardelli、Curien 与 Plotkin（Abadi, Cardelli, and Curien, 1993; Plotkin and Abadi, 1993; Plotkin, Abadi, and Cardelli, 1994）、Wadler（1989, 2001）等人进一步探讨。]

#bi[See Wadler (1989) for an expository introduction.][阐述性导论见 Wadler（1989）。]

#sec("23.10", [Impredicativity], [非直谓性])

#bi[The polymorphism of System F is often called impredicative.][System F 的多态常被称为非直谓的。]

#bi[In general, a definition (of a set, a type, etc.) is called “impredicative” if it involves a quantifier whose domain includes the very thing being defined.][一般而言，一个定义（关于集合、类型等）若涉及的量词，其论域包含正在被定义的东西本身，则称为「非直谓的」。]

#bi[For example, in System F, the type variable X in the type T = ∀X.X→X ranges over all types, including T itself (so that, for example, we can instantiate a term of type T at type T, yielding a function from T to T).][例如，在 System F 中，类型 $T = forall X . X -> X$ 里的类型变量 $X$ 在所有类型上取值，包括 $T$ 自身（因此，例如我们可以把类型为 $T$ 的项在类型 $T$ 上实例化，得到一个从 $T$ 到 $T$ 的函数）。]

#bi[The polymorphism found in ML, on the other hand, is often called predicative (or stratified), because the range of type variables is restricted to monotypes, which do not contain quantifiers.][另一方面，ML 中的多态常被称为直谓的（或分层的），因为类型变量的取值范围被限制在不含量词的单态类型上。]

#bi[The terms “predicative” and “impredicative” originate in logic.][「直谓」与「非直谓」这两个术语源于逻辑学。]

#bi[Quine (1987) offers a lucid summary of their history:][Quine（1987）对其历史给出了清晰的概述：]

#block(inset: (left: 1.6em))[
#bi[In exchanges with Henri Poincaré. . . Russell attributed [Russell’s] paradox tentatively to what he called a vicious-circle fallacy.][在与 Henri Poincaré 的交流中……Russell 暂时把［Russell 的］悖论归因于他所谓的恶性循环谬误。]
#bi[The “fallacy” consisted in specifying a class by a membership condition that makes reference directly or indirectly to a range of classes one of which is the very class that is being specified.][这种「谬误」在于：用一个成员条件来指定一个类，而该条件直接或间接地指涉一个类域，其中有一个类正是正在被指定的那个类。]
#bi[For instance the membership condition behind Russell’s Paradox is non-self-membership: x not a member of x.][例如，Russell 悖论背后的成员条件是非自成员关系：$x$ 不是 $x$ 的成员。]
#bi[The paradox comes of letting the x of the membership condition be, among other things, the very class that is being defined by the membership condition.][悖论的产生，是因为允许成员条件中的 $x$ 除其他东西之外，还可以是正由该成员条件定义的那个类本身。]
#bi[Russell and Poincaré came to call such a membership condition impredicative, and disqualified it as a means of specifying a class.][Russell 与 Poincaré 后来把这样的成员条件称为非直谓的，并取消了它作为指定类之手段的资格。]
#bi[The paradoxes of set theory, Russell’s and others, were thus dismantled. . .][集合论的悖论——Russell 的以及其他人的——就这样被拆解了……]
#bi[Speaking of terminology, whence “predicative” and “impredicative”?][说到术语，「直谓」与「非直谓」从何而来？]
#bi[Our tattered platitude about classes and membership conditions was, in Russell’s phrase, that every predicate determines a class; and then he accommodates the tattering of the platitude by withdrawing the title of predicate from such membership conditions as were no longer to be seen as determining classes.][我们关于类与成员条件的那条破旧的老生常谈，用 Russell 的话说，就是每个谓词都决定一个类；随后，他为了迁就这条老生常谈的破败，就不再赋予那些不再被视为决定类的成员条件以「谓词」之名。]
#bi[“Predicative” thus did not connote the hierarchical approach in particular, or the metaphor of progressive construction; that was just Russell and Poincaré’s particular proposal of what membership conditions to accept as class-productive, or “predicative.”][因此，「直谓」并不特别暗示分层进路，也不暗示逐步构造的隐喻；那只是 Russell 与 Poincaré 关于应接受哪些成员条件为可产生类的、或「直谓的」所作的具体提议。]
#bi[But the tail soon came to wag the dog.][但很快，尾巴就摇起了狗。]
#bi[Today predicative set theory is constructive set theory, and impredicative definition is strictly as explained in the foregoing paragraph, regardless of what membership conditions one may choose to regard as determining classes.][今天，直谓集合论就是构造性集合论；而非直谓定义严格就是上一段所解释的那样，不管人们选择把哪些成员条件视为决定类。]
]

#sec("23.11", [Notes], [注记])

#bi[Further reading on System F can be found in Reynolds’s introductory article (1990) and his Theories of Programming Languages (1998b).][关于 System F 的进一步阅读，可参见 Reynolds 的导论性文章（1990）及其《Theories of Programming Languages》（1998b）。]
