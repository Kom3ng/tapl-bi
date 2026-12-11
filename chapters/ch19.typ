#import "../template.typ": *

#chapter("19", [Case Study: Featherweight Java], [案例研究：羽量级 Java])

// 防止 #bi 的一行在分页处被拆成两半
#show block: set block(breakable: false)

#sec("19.1", [Introduction], [引言])

#p2[We saw in Chapter 18 how a lambda-calculus with subtyping, records, and references can model certain key features of object-oriented programming.][我们在第 18 章看到，一个带子类型化、记录与引用的 lambda 演算如何能建模面向对象程序设计的某些关键特性。]

#bi[The goal in that chapter was to deepen our understanding of these features by encoding them in terms of more elementary ones.][那一章的目标是通过把这些特性编码为更基本的机制，来加深我们对它们的理解。]

#bi[In this chapter, we take a different approach, showing how to adapt the ideas in previous chapters to a direct treatment of a core object-oriented language based on Java.][本章采取另一种途径：说明如何把前几章的思想加以改造，用于直接处理一门基于 Java 的核心面向对象语言。]

#bi[Prior acquaintance with Java is assumed.][假定读者已具备 Java 的基础知识。]

#p2[Formal modeling can offer a significant boost to the design of complex real-world artifacts such as programming languages.][形式化建模能为程序设计语言这类复杂的现实产物之设计提供可观的助力。]

#bi[A formal model may be used to describe some aspect of a design precisely, to state and prove its properties, and to direct attention to issues that might otherwise be overlooked.][形式化模型可用来精确描述设计的某个方面，陈述并证明其性质，并把注意力引向那些否则可能被忽略的问题。]

#bi[In formulating a model, however, there is a tension between completeness and compactness: the more aspects the model addresses at the same time, the more unwieldy it becomes.][然而在构造模型时，完备性与紧凑性之间存在张力：模型同时处理的方面越多，就越笨重。]

#bi[Often it is sensible to choose a model that is less complete but more compact, offering maximum insight for minimum investment.][通常明智的做法是选择一个不那么完备但更紧凑的模型，以最小的投入换取最大的洞见。]

#bi[This strategy may be seen in a flurry of recent papers on the formal properties of Java, which omit advanced features such as concurrency and reflection and concentrate on fragments of the full language to which well-understood theory can be applied.][这一策略可见于近来涌现的一批关于 Java 形式性质的论文：它们略去并发与反射等高级特性，集中于完整语言中那些可以套用成熟理论的片段。]

#p2[Featherweight Java, or FJ, was proposed by Igarashi, Pierce, and Wadler (1999) as a contender for a minimal core calculus for modeling Java's type system.][羽量级 Java（Featherweight Java，简称 FJ）由 Igarashi、Pierce 与 Wadler（1999）提出，意在成为建模 Java 类型系统的一个极小核心演算。]

#bi[The design of FJ favors compactness over completeness almost obsessively, having just five forms of term: object creation, method invocation, field access, casting, and variables.][FJ 的设计近乎偏执地偏爱紧凑而非完备：它只有五种形式的项——对象创建、方法调用、字段访问、造型以及变量。]

#bi[Its syntax, typing rules, and operational semantics fit comfortably on a single (letter-sized) page.][它的语法、定型规则与操作语义可以舒舒服服地放下一整页（信纸大小）。]

#bi[Indeed, the aim of its design was to omit as many features as possible—even assignment—while retaining the core features of Java typing.][事实上，其设计目标就是尽可能多地略去特性——连赋值也不例外——同时保留 Java 定型的核心特性。]

#bi[There is a direct correspondence between FJ and a purely functional core of Java, in the sense that every FJ program is literally an executable Java program.][FJ 与 Java 的纯函数式核心之间存在直接的对应关系，其意义是：每个 FJ 程序都字面地是一个可执行的 Java 程序。]

#p2[FJ is only a little larger than the lambda-calculus or Abadi and Cardelli's object calculus (1996), and is significantly smaller than other formal models of class-based languages like Java, including those of Drossopoulou, Eisenbach, and Khurshid (1999), Syme (1997), Nipkow and Oheimb (1998), and Flatt, Krishnamurthi, and Felleisen (1998a, 1998b).][FJ 只比 lambda 演算或 Abadi 与 Cardelli 的对象演算（1996）大一点点，而比 Java 这类基于类的语言的其他形式模型小得多，包括 Drossopoulou、Eisenbach 与 Khurshid（1999）、Syme（1997）、Nipkow 与 Oheimb（1998）以及 Flatt、Krishnamurthi 与 Felleisen（1998a，1998b）的模型。]

#bi[Being smaller, FJ can focus on just a few key issues.][由于更小，FJ 能够只聚焦于少数几个关键问题。]

#bi[For example, we shall see that capturing the behavior of Java's casting construct in a small-step operational semantics is trickier than we might have expected.][例如，我们将看到，在小步操作语义中刻画 Java 造型构造的行为，比我们预想的要棘手。]

#p2[FJ's main application is modeling extensions of Java.][FJ 的主要应用是为 Java 的扩展建模。]

#bi[Because FJ itself is so compact, it focuses attention on essential aspects of an extension.][由于 FJ 本身极为紧凑，它能把注意力集中在扩展的本质方面。]

#bi[Moreover, because the proof of type safety for pure FJ is very simple, a rigorous safety proof for even a significant extension may remain manageable.][此外，由于纯 FJ 的类型安全证明非常简单，即使是对一个相当大的扩展，严格的安全证明也仍然可控。]

#bi[The original FJ paper illustrated this utility by enriching FJ with generic classes and methods à la GJ (Bracha, Odersky, Stoutamire, and Wadler, 1998).][最初的 FJ 论文通过给 FJ 增加仿照 GJ 的泛型类与泛型方法（Bracha、Odersky、Stoutamire 与 Wadler，1998），展示了这种用途。]

#bi[A follow-up paper (Igarashi, Pierce, and Wadler, 2001) formalized raw types, a feature introduced in GJ to ease evolution of Java programs to GJ.][后续的一篇论文（Igarashi、Pierce 与 Wadler，2001）形式化了原始类型（raw types），这是 GJ 为便于把 Java 程序演进到 GJ 而引入的特性。]

#bi[Igarashi and Pierce (2000) used FJ as the basis for a study of Java's inner class features.][Igarashi 与 Pierce（2000）以 FJ 为基础研究了 Java 的内部类特性。]

#bi[FJ has also been used for studies of type-preserving compilation (League, Trifonov, and Shao, 2001) and semantic foundations (Studer, 2001) for Java.][FJ 也被用于研究保持类型的编译（League、Trifonov 与 Shao，2001）以及 Java 的语义基础（Studer，2001）。]

#p2[The goal in designing FJ was to make its proof of type safety as concise as possible, while still capturing the essence of the safety argument for the central features of full Java.][设计 FJ 的目标是使其类型安全证明尽可能简洁，同时仍然抓住完整 Java 各核心特性之安全论证的精髓。]

#bi[Any language feature that made the safety proof longer without making it significantly different was a candidate for omission.][任何会使安全证明变长、却不使其发生实质变化的语言特性，都是可以略去的候选。]

#bi[Like other studies of its kind, FJ omits advanced features such as concurrency and reflection.][与同类研究一样，FJ 略去了并发与反射等高级特性。]

#bi[Other Java features missing from FJ include assignment, interfaces, overloading, messages to #raw("super"), null pointers, base types (#raw("int"), #raw("bool"), etc.), abstract method declarations, inner classes, shadowing of superclass fields by subclass fields, access control (#raw("public"), #raw("private"), etc.), and exceptions.][FJ 中缺失的其他 Java 特性还包括：赋值、接口、重载、发往 #raw("super") 的消息、空指针、基类型（#raw("int")、#raw("bool") 等）、抽象方法声明、内部类、子类字段遮蔽超类字段、访问控制（#raw("public")、#raw("private") 等）以及异常。]

#bi[The features of Java that FJ does model include mutually recursive class definitions, object creation, field access, method invocation, method override, method recursion through #raw("this"), subtyping, and casting.][FJ 确实建模的 Java 特性包括：互递归的类定义、对象创建、字段访问、方法调用、方法覆盖、经由 #raw("this") 的方法递归、子类型化以及造型。]

#p2[A key simplification in FJ is the omission of assignment.][FJ 的一项关键简化是略去赋值。]

#bi[We assume that an object's fields are initialized by its constructor and never changed afterwards.][我们假定对象的字段由其构造函数初始化，此后永不改变。]

#bi[This restricts FJ to a “functional” fragment of Java, in which many common Java idioms, such as use of enumerations, cannot be represented.][这使 FJ 局限于 Java 的一个「函数式」片段，其中许多常见的 Java 惯用法（例如枚举的使用）无法表示。]

#bi[Nonetheless, this fragment is computationally complete (it is easy to encode the lambda-calculus into it), and is large enough to include useful programs—for example, many of the programs in Felleisen and Friedman's Java text (1998) use a purely functional style.][尽管如此，这个片段是计算完备的（很容易把 lambda 演算编码进去），而且大到足以容纳有用的程序——例如 Felleisen 与 Friedman 的 Java 教材（1998）中的许多程序都采用纯函数式风格。]

#sec("19.2", [Overview], [概览])

#p2[In FJ, a program consists of a collection of class definitions plus a term to be evaluated, corresponding to the body of the #raw("main") method in full Java.][在 FJ 中，一个程序由一组类定义加上一个待求值的项组成，后者对应于完整 Java 中 #raw("main") 方法的方法体。]

#bi[Here are some typical class definitions in FJ.][下面是 FJ 中一些典型的类定义。]

#code((
  "class A extends Object { A() { super(); } }",
  "class B extends Object { B() { super(); } }",
  "class Pair extends Object {",
  "  Object fst;",
  "  Object snd;",
  "  // Constructor:",
  "  Pair(Object fst, Object snd) {",
  "    super(); this.fst=fst; this.snd=snd;",
  "  }",
  "  // Method definition:",
  "  Pair setfst(Object newfst) {",
  "    return new Pair(newfst, this.snd);",
  "  }",
  "}",
).join("\n"))

#p2[For the sake of syntactic regularity, we always include the superclass (even when it is #raw("Object")), we always write out the constructor (even for the trivial classes #raw("A") and #raw("B")), and we always name the receiver in a field access or a method invocation (as in #raw("this.snd")), even when the receiver is #raw("this").][为了语法的规整，我们总是写出超类（即使它是 #raw("Object")），总是写出构造函数（即使是对 #raw("A") 与 #raw("B") 这样的平凡类），并且在字段访问或方法调用中总是给接收者命名（如 #raw("this.snd")），即使接收者就是 #raw("this")。]

#bi[Constructors always take the same stylized form: there is one parameter for each field, with the same name as the field; the super constructor is invoked to initialize the fields of the superclass; and then the remaining fields are initialized to the corresponding parameters.][构造函数总是采取同一种程式化的形式：每个字段对应一个参数，参数与字段同名；调用超类构造函数以初始化超类的字段；然后其余字段被初始化为相应的参数。]

#bi[In this example, the superclass of all three classes is #raw("Object"), which has no fields, so the invocations of #raw("super") have no arguments.][在此例中，三个类的超类都是 #raw("Object")，它没有字段，因此对 #raw("super") 的调用没有参数。]

#bi[Constructors are the only place where #raw("super") or #raw("=") appears in an FJ program.][构造函数是 FJ 程序中唯一出现 #raw("super") 或 #raw("=") 的地方。]

#bi[Since FJ provides no side-effecting operations, a method body always consists of #raw("return") followed by a term, as in the body of #raw("setfst()").][由于 FJ 不提供有副作用的操作，方法体总是由 #raw("return") 后接一个项构成，如 #raw("setfst()") 的方法体。]

#p2[There are five forms of term in FJ.][FJ 中有五种形式的项。]

#bi[In the example, #raw("new A()"), #raw("new B()"), and #raw("new Pair( . . . , . . . )") are object constructors, and #raw(". . . .setfst( . . . )") is a method invocation.][在此例中，#raw("new A()")、#raw("new B()") 与 #raw("new Pair( . . . , . . . )") 是对象构造子，而 #raw(". . . .setfst( . . . )") 是一次方法调用。]

#bi[In the body of #raw("setfst"), the term #raw("this.snd") is a field access, and the occurrences of #raw("newfst") and #raw("this") are variables.][在 #raw("setfst") 的方法体中，项 #raw("this.snd") 是一次字段访问，而 #raw("newfst") 与 #raw("this") 的出现是变量。]

#bi[In the context of the above definitions, the term][在上述定义的语境中，项]

#code("new Pair(new A(), new B()).setfst(new B())")

#bi[evaluates to #raw("new Pair(new B(), new B())").][求值为 #raw("new Pair(new B(), new B())")。]

#p2[The remaining form of term is a cast (see §15.5).][余下的一种项是造型（见 §15.5）。]

#bi[The term][项]

#code((
  "((Pair)new Pair(new Pair(new A(), new B()),",
  "        new A()).fst).snd",
).join("\n"))

#bi[evaluates to #raw("new B()").][求值为 #raw("new B()")。]

#bi[The subterm #raw("(Pair)t"), where #raw("t") is #raw("new Pair( . . . ).fst"), is a cast.][子项 #raw("(Pair)t")（其中 #raw("t") 是 #raw("new Pair( . . . ).fst")）是一个造型。]

#bi[The cast is required, because #raw("t") is a field access to #raw("fst"), which is declared to contain an #raw("Object"), whereas the next field access, to #raw("snd"), is valid only on a #raw("Pair").][这个造型是必需的，因为 #raw("t") 是对 #raw("fst") 的字段访问，而 #raw("fst") 声明为存放一个 #raw("Object")；接下来对 #raw("snd") 的字段访问则只在 #raw("Pair") 上有效。]

#bi[At run time, the evaluation rules check whether the #raw("Object") stored in the #raw("fst") field is a #raw("Pair") (in this case the check succeeds).][在运行时，求值规则检查存放在 #raw("fst") 字段中的那个 #raw("Object") 是否为 #raw("Pair")（在此例中检查成功）。]

#p2[Dropping side effects has a pleasant side effect: evaluation can easily be formalized entirely within the syntax of FJ, with no additional mechanisms for modeling the heap (see Chapter 13).][去掉副作用带来一个令人愉快的副作用：求值可以完全在 FJ 的语法内部轻易地形式化，无需任何建模堆的额外机制（见第 13 章）。]

#bi[There are three basic computation rules: one for field access, one for method invocation, and one for casts.][基本的计算规则有三条：一条用于字段访问，一条用于方法调用，一条用于造型。]

#bi[Recall that, in the lambda-calculus, the evaluation rule for applications assumes that the function is first simplified to a lambda abstraction.][回忆一下，在 lambda 演算中，应用的求值规则假定函数先被化简为一个 lambda 抽象。]

#bi[Similarly, in FJ the evaluation rules assume the object operated upon is first simplified to a #raw("new") term.][类似地，在 FJ 中，求值规则假定被操作的对象先被化简为一个 #raw("new") 项。]

#bi[The slogan in the lambda-calculus is “everything is a function”; here, “everything is an object.”][lambda 演算的口号是「一切都是函数」；在这里则是「一切都是对象」。]

#p2[The next example shows the rule for field access (E-ProjNew) in action:][下一个例子展示字段访问规则（E-ProjNew）的实际运作：]

#code("new Pair(new A(), new B()).snd → new B()")

#bi[Because of the stylized syntax of object constructors, we know that the constructor has one parameter for each field, in the same order that the fields are declared.][由于对象构造子的语法是程式化的，我们知道构造函数为每个字段各有一个参数，且顺序与字段声明的顺序相同。]

#bi[Here the fields are #raw("fst") and #raw("snd"), and an access to the #raw("snd") field selects the second parameter.][这里字段是 #raw("fst") 与 #raw("snd")，对 #raw("snd") 字段的访问选取第二个参数。]

#p2[Here is the rule for method invocation (E-InvkNew) in action:][下面是方法调用规则（E-InvkNew）的实际运作：]

#code((
  "new Pair(new A(), new B()).setfst(new B())",
  "  [newfst ↦ new B(), this ↦ new Pair(new A(),new B())]",
  "→ new Pair(newfst, this.snd)",
  "i.e., new Pair(new B(), new Pair(new A(), new B()).snd)",
).join("\n"))

#bi[The receiver of the invocation is the object #raw("new Pair(new A(),new B())"), so we look up the #raw("setfst") method in the #raw("Pair") class, where we find that it has formal parameter #raw("newfst") and body #raw("new Pair(newfst, this.snd)").][调用的接收者是对象 #raw("new Pair(new A(),new B())")，于是我们在 #raw("Pair") 类中查找 #raw("setfst") 方法，发现它的形式参数是 #raw("newfst")，方法体是 #raw("new Pair(newfst, this.snd)")。]

#bi[The invocation reduces to the body with the formal parameter replaced by the actual, and the special variable #raw("this") replaced by the receiver object.][这次调用归约为该方法体，其中形式参数被实际参数替换，特殊变量 #raw("this") 被接收者对象替换。]

#bi[This is similar to the beta-reduction rule (E-AppAbs) of the lambda-calculus.][这类似于 lambda 演算的 beta 归约规则（E-AppAbs）。]

#bi[The key differences are the fact that the class of the receiver determines where to look for the body (supporting method override), and the substitution of the receiver for #raw("this") (supporting “open recursion through self”).][关键区别在于：接收者的类决定了到何处查找方法体（这支持方法覆盖），以及用接收者替换 #raw("this")（这支持「经由自身的开放递归」）。]

#bi[In FJ, as in the lambda-calculus, if the formal parameter appears more than once in the body this may lead to duplication of the argument value, but since there are no side effects this difference from the standard Java semantics cannot be observed.][与 lambda 演算一样，在 FJ 中若形式参数在方法体中出现不止一次，就可能导致参数值被复制，但由于没有副作用，这一与标准 Java 语义的差异无法被观察到。]

#p2[Here is the rule for casts (E-CastNew) in action:][下面是造型规则（E-CastNew）的实际运作：]

#code("(Pair)new Pair(new A(), new B()) → new Pair(new A(), new B())")

#bi[Once the subject of the cast is reduced to an object, it is easy to check that the class of the constructor is a subclass of the target of the cast.][一旦造型的主体被归约为一个对象，就很容易检查构造子的类是否为造型目标的子类。]

#bi[If so (as is the case here), the reduction removes the cast.][若是（如本例），该归约就去掉造型。]

#bi[If not, as in the term #raw("(A)new B()"), then no rule applies and the computation is stuck, denoting a run-time error.][若不是，如项 #raw("(A)new B()")，则没有规则适用，计算停滞，表示一个运行时错误。]

#p2[There are three ways in which a computation may get stuck: an attempt to access a field not declared for the class, an attempt to invoke a method not declared for the class (“message not understood”), or an attempt to cast to something other than a superclass of an object's run-time class.][计算可能以三种方式停滞：试图访问该类未声明的字段；试图调用该类未声明的方法（「消息未被理解」）；或者试图造型为某个并非该对象运行时类的超类的东西。]

#bi[We will prove that the first two of these never happen in well-typed programs, and that the third never happens in well-typed programs that contain no downcasts (and no “stupid casts”—a technicality explained below).][我们将证明：前两种在良类型的程序中绝不会发生；而第三种在良类型且不含向下造型（也不含「愚蠢造型」——这一技术细节下文解释）的程序中绝不会发生。]

#p2[We adopt a standard call-by-value evaluation strategy.][我们采用标准的按值调用求值策略。]

#bi[Here are the steps of evaluation for the second example term above, where the next subterm to be reduced is underlined at each step.][下面是上面第二个例子项的求值步骤，每步中下一个待归约的子项以下划线标出。]

#block(width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em))[
  #set text(font: mono-font, size: 8.2pt)
  #set par(leading: 0.5em, justify: false)
    ((Pair)#underline[new Pair(new Pair(new A(), new B()), new A())]#text(".fst).snd") \
    → ((Pair)#underline[new Pair(new A(), new B())]#text(").snd") \
    → #underline[new Pair(new A(), new B()).snd] \
    → new B()
]

#sec("19.3", [Nominal and Structural Type Systems], [名义类型系统与结构类型系统])

#p2[Before proceeding with the formal definition of FJ, we should pause to examine one fundamental stylistic difference between FJ (and Java) and the typed lambda-calculi that are the main focus in this book.][在进入 FJ 的形式定义之前，我们应先停下来考察 FJ（以及 Java）与本书主要关注的带类型 lambda 演算之间的一个根本性的风格差异。]

#bi[This difference concerns the status of type names.][这一差异关系到类型名的地位。]

#p2[In previous chapters, we have often defined short names for long or complex compound types to improve the readability of examples, e.g.:][在前几章中，我们常常为冗长或复杂的复合类型定义简短的名字，以提高例子的可读性，例如：]

#code("NatPair = {fst:Nat, snd:Nat};")

#bi[Such definitions are purely cosmetic: the name #raw("NatPair") is a simple abbreviation for #raw("{fst:Nat,snd:Nat}"), and the two are interchangeable in every context.][这类定义纯粹是装饰性的：名字 #raw("NatPair") 只是 #raw("{fst:Nat,snd:Nat}") 的简单缩写，二者在任何上下文中都可以互换。]

#bi[Our formal presentations of the calculi have ignored abbreviations.][我们对各演算的形式化表述都忽略了缩写。]

#p2[By contrast, in Java, as in many widely used programming languages, type definitions play a much more significant role.][相比之下，在 Java 中（如同在许多广泛使用的程序设计语言中），类型定义扮演的角色重要得多。]

#bi[Every compound type used in a Java program has a name, and, when we declare the type of a local variable, a field, or a method parameter, we always do so by giving the name.][Java 程序中用到的每个复合类型都有一个名字；当我们声明局部变量、字段或方法参数的类型时，总是通过给出这个名字来完成。]

#bi[“Bare” types like #raw("{fst:Nat,snd:Nat}") simply cannot appear in these positions.][像 #raw("{fst:Nat,snd:Nat}") 这样的「裸」类型根本无法出现在这些位置上。]

#p2[These type names play a crucial role in Java's subtype relation.][这些类型名在 Java 的子类型关系中起着关键作用。]

#bi[Whenever a new name is introduced (in a class or interface definition), the programmer explicitly declares which classes and interfaces the new one extends (or, in the case of a new class and an existing interface, “implements”).][每当引入一个新名字（在类定义或接口定义中），程序员都要显式声明这个新名字扩展了哪些类和接口（或者，对于新类与已有接口的情形，声明它「实现」了哪些接口）。]

#bi[The compiler checks these declarations to make sure that the facilities provided by the new class or interface really extend those of each super-class or super-interface—this check corresponds to record subtyping in a typed lambda-calculus.][编译器检查这些声明，以确保新类或新接口所提供的设施确实扩展了每个超类或超接口的设施——这一检查对应于带类型 lambda 演算中的记录子类型化。]

#bi[The subtype relation is now defined between type names as the reflexive and transitive closure of the declared immediate-subtype relation.][此时子类型关系定义在类型名之间，即所声明的直接子类型关系的自反传递闭包。]

#bi[If one name has not been declared to be a subtype of another, then it is not.][如果一个名字未被声明为另一个名字的子类型，那么它就不是。]

#p2[Type systems like Java's, in which names are significant and subtyping is explicitly declared, are called nominal.][像 Java 这样名字具有意义、且子类型化被显式声明的类型系统，称为名义的（nominal）。]

#bi[Type systems like most of the ones in this book, in which names are inessential and subtyping is defined directly on the structures of types are called structural.][而像本书中大多数类型系统那样，名字无关紧要、子类型化直接定义在类型结构之上的类型系统，称为结构的（structural）。]

#p2[Nominal type systems have both advantages and disadvantages over structural presentations.][相对于结构的表述方式，名义类型系统既有优点也有缺点。]

#bi[Probably the most important advantage is that the type names in nominal systems are useful not only during typechecking, but at run time as well.][也许最重要的优点是：名义系统中的类型名不仅在类型检查时有用，在运行时也有用。]

#bi[Most nominal languages tag each run-time object with a header word containing its type name, represented concretely as a pointer to a run-time data structure describing the type and giving pointers to its immediate supertypes.][多数名义语言为每个运行时对象附加一个包含其类型名的头部字，具体表示为一个指针，指向描述该类型、并给出其直接超类型指针的运行时数据结构。]

#bi[These type tags are handy for a variety of purposes, including run-time type testing (e.g., Java's #raw("instanceof") test and downcasting operation), printing, marshaling data structures into binary forms for storage in files or transmission over networks, and reflective facilities that permit a program to dynamically investigate the fields and methods of an object that it has been given.][这些类型标签在许多场合都很方便，包括运行时类型检查（例如 Java 的 #raw("instanceof") 测试与向下造型操作）、打印、把数据结构编组为二进制形式以便存入文件或在网络上传输，以及允许程序动态考察所收到对象的字段与方法的反射机制。]

#bi[Run-time type tags can also be supported in structural systems (see Glew, 1999; League, Shao, and Trifonov, 1999; League, Trifonov, and Shao, 2001; and the citations given there), but they constitute an additional, separate mechanism; in nominal systems, the run-time tags are identified with the compile-time types.][运行时类型标签在结构系统中也可以支持（见 Glew，1999；League、Shao 与 Trifonov，1999；League、Trifonov 与 Shao，2001；以及那里给出的引文），但它们构成一种额外的、独立的机制；而在名义系统中，运行时标签与编译期类型是同一回事。]

#p2[A less essential, but pleasant, property of nominal systems is that they offer a natural and intuitive account of recursive types—types whose definition mentions the type itself.][名义系统还有一个不那么本质但令人愉快的性质：它们为递归类型——定义中提及自身的类型——提供了自然而直观的处理。]

#bi[(We will discuss recursive types in detail in Chapter 20.)][（我们将在第 20 章详细讨论递归类型。）]

#bi[Such types are ubiquitous in serious programming, being required to describe such common structures as lists and trees, and nominal type systems support them in the most straightforward possible way: referring to #raw("List") in the body of its own declaration is just as easy as referring to any other type.][这类类型在严肃的程序设计中无处不在，描述链表与树这类常见结构时必不可少，而名义类型系统以最直截了当的方式支持它们：在自己的声明体中引用 #raw("List")，与引用任何其他类型一样容易。]

#bi[Indeed, even mutually recursive types are straightforward.][事实上，甚至互递归的类型也是直截了当的。]

#bi[We view the set of type names as being given from the beginning, so that, if the definition of type $A$ involves the name $B$ and the definition of $B$ refers to $A$, there is no issue about “which is defined first.”][我们把类型名的集合视为从一开始就已给定，因此，若类型 $A$ 的定义涉及名字 $B$，而 $B$ 的定义又引用 $A$，就不存在「哪个先定义」的问题。]

#bi[Of course, recursive types can also be handled in structural type systems.][当然，递归类型在结构类型系统中也能处理。]

#bi[Indeed, high-level languages with structural typing, such as ML, generally “bundle” recursive types with other features, so that, for the programmer, they are just as natural and easy to use as in nominal languages.][事实上，像 ML 这样采用结构定型的高级语言，一般把递归类型与其他特性「捆绑」在一起，因此对程序员来说，它们与名义语言中一样自然易用。]

#bi[But in calculi intended for more foundational purposes, such as type safety proofs, the mechanisms required to deal rigorously with recursive types can become rather heavy, especially if mutually recursive types are allowed.][但在用于更基础性目的（如类型安全证明）的演算中，严格处理递归类型所需的机制可能变得相当笨重，尤其是在允许互递归类型时。]

#bi[The fact that recursive types come essentially for free in nominal systems is a decided benefit.][递归类型在名义系统中基本上是免费获得的，这无疑是一大优点。]

#p2[Another advantage of nominal systems is that checking whether one type is a subtype of another becomes almost trivial.][名义系统的另一个优点是：检查一个类型是否为另一个类型的子类型变得几乎平凡。]

#bi[Of course, the compiler must still do the work of verifying that the declared subtype relations are safe, which essentially duplicates the structural subtype relation, but this work needs to be done only once per type, at the point where it is defined, rather than during every subtype check.][当然，编译器仍须完成验证所声明的子类型关系是安全的工作，这实质上重复了结构子类型关系；但这项工作对每个类型只需在其定义处做一次，而不必在每次子类型检查时都做。]

#bi[This makes it somewhat easier to achieve good performance in typecheckers for nominal type systems.][这使名义类型系统的类型检查器在性能上较易达到良好水平。]

#bi[In more serious compilers, though, it is not clear that the difference between nominal and structural styles has much effect on performance, since well-engineered typecheckers for structural systems incorporate representation techniques that reduce most subtype checks to a single comparison—see page 222.][不过在更严肃的编译器中，名义风格与结构风格之间的差异对性能有多大影响并不清楚，因为精心构造的结构系统类型检查器会采用某些表示技术，把大多数子类型检查化简为一次比较——见第 222 页。]

#p2[A final advantage often cited for explicit subtype declarations is that they prevent “spurious subsumption,” where the typechecker fails to reject a program that uses a value of one type where a completely different, but structurally compatible, type is expected.][为显式子类型声明常被援引的最后一项优点是：它们能防止「虚假包含」，即类型检查器未能拒绝这样的程序——它在期望某个完全不同但结构上兼容的类型之处，使用了一个另一类型的值。]

#bi[This point is more contentious than the ones above, since there are other—arguably better—ways of preventing spurious subsumption, for example using single-constructor datatypes (page 138) or abstract data types (Chapter 24).][这一点比上面几点更有争议，因为还有别的（可以说更好的）办法防止虚假包含，例如使用单构造子数据类型（第 138 页）或抽象数据类型（第 24 章）。]

#p2[Given all these advantages—especially the general usefulness of type tags and the simple treatment of recursive types—it is no surprise to find that nominal type systems are the norm in mainstream programming languages.][鉴于上述种种优点——尤其是类型标签的普遍用处与递归类型的简单处理——名义类型系统成为主流程序设计语言的常规，并不令人意外。]

#bi[The research literature on programming languages, on the other hand, is almost completely concerned with structural type systems.][另一方面，程序设计语言的研究文献却几乎完全关注结构类型系统。]

#p2[One immediate reason for this is that, at least in the absence of recursive types, structural systems are somewhat tidier and more elegant.][一个直接的原因是：至少在没有递归类型时，结构系统更为整洁、优雅。]

#bi[In a structural setting, a type expression is a closed entity: it carries with it all the information that is needed to understand its meaning.][在结构式的环境中，类型表达式是一个封闭的实体：它自身携带理解其含义所需的全部信息。]

#bi[In a nominal system, we are always working with respect to some global collection of type names and associated definitions.][而在名义系统中，我们总是相对于某个全局的类型名集合及其关联定义来工作。]

#bi[This tends to make both definitions and proofs more verbose.][这往往使定义与证明都更加冗长。]

#p2[A more interesting reason is that the research literature tends to focus on more advanced features—in particular, on powerful mechanisms for type abstraction (parametric polymorphism, abstract data types, user-defined type operators, functors, etc.)—and on languages such as ML and Haskell that embody these features.][一个更有意思的原因是：研究文献往往聚焦于更高级的特性——特别是强大的类型抽象机制（参数多态、抽象数据类型、用户定义的类型算子、函子等）——以及 ML、Haskell 这类体现这些特性的语言。]

#bi[Unfortunately, such features do not fit very comfortably into nominal systems.][不幸的是，这类特性并不太容易融入名义系统。]

#bi[A type like #raw("List(T)"), for example, seems irreducibly compound—there will be just one definition somewhere in the program for the constructor #raw("List"), and we need to refer to this definition to see how #raw("List(T)") behaves, so we cannot treat #raw("List(T)") as an atomic name.][例如，像 #raw("List(T)") 这样的类型似乎是不可化归的复合类型——程序中某处只有一个关于构造子 #raw("List") 的定义，我们需要参照这个定义才能知道 #raw("List(T)") 的行为，因此不能把 #raw("List(T)") 当作一个原子名字。]

#bi[A few nominal languages have been extended with such “generic” features (Myers, Bank, and Liskov, 1997; Agesen, Freund, and Mitchell, 1997; Bracha, Odersky, Stoutamire, and Wadler, 1998; Cartwright and Steele, 1998; Stroustrup, 1997), but the results of such extensions are no longer pure nominal systems, but somewhat complex hybrids of the two approaches.][有少数名义语言被扩展以支持这类「泛型」特性（Myers、Bank 与 Liskov，1997；Agesen、Freund 与 Mitchell，1997；Bracha、Odersky、Stoutamire 与 Wadler，1998；Cartwright 与 Steele，1998；Stroustrup，1997），但这类扩展的结果已不再是纯粹的名义系统，而是两种途径的某种复杂混合体。]

#bi[Designers of languages with advanced typing features thus tend to favor the structural approach.][因此，设计带高级定型特性之语言的人往往偏爱结构途径。]

#p2[A full account of the relation between nominal and structural type systems remains a topic of ongoing research.][关于名义类型系统与结构类型系统之间关系的完整说明，仍是一个持续研究中的课题。]

#sec("19.4", [Definitions], [定义])

#p2[We now turn to the formal definition of FJ.][现在转向 FJ 的形式定义。]

#subsec("", [Syntax], [语法])

#p2[The syntax of FJ is given in Figure 19-1.][FJ 的语法由图 19-1 给出。]

#bi[The metavariables $A$, $B$, $C$, $D$, and $E$ range over class names; $f$ and $g$ range over field names; $m$ ranges over method names; $x$ ranges over parameter names; $s$ and $t$ range over terms; $u$ and $v$ range over values; $"CL"$ ranges over class declarations; $K$ ranges over constructor declarations; $M$ ranges over method declarations.][元变量 $A$、$B$、$C$、$D$、$E$ 取遍类名；$f$ 与 $g$ 取遍字段名；$m$ 取遍方法名；$x$ 取遍参数名；$s$ 与 $t$ 取遍项；$u$ 与 $v$ 取遍值；$"CL"$ 取遍类声明；$K$ 取遍构造函数声明；$M$ 取遍方法声明。]

#bi[We assume that the set of variables includes the special variable #raw("this"), but that #raw("this") is never used as the name of an argument to a method.][我们假定变量集合包含特殊变量 #raw("this")，但 #raw("this") 从不被用作方法参数的名字。]

#bi[Instead, it is considered to be implicitly bound in every method declaration.][相反，它被视为在每个方法声明中被隐式约束。]

#bi[The evaluation rule for method invocation (rule E-InvkNew in Figure 19-3) will substitute an appropriate object for #raw("this") in addition to substituting argument values for parameters.][方法调用的求值规则（图 19-3 中的规则 E-InvkNew）除了用参数值替换参数之外，还会用一个适当的对象替换 #raw("this")。]

#p2[We write $overline(f)$ as shorthand for $f_1, dots, f_n$ (similarly $overline(C)$, $overline(x)$, $overline(t)$, etc.) and write $overline(M)$ for $M_1 dots M_n$ (with no commas).][我们用 $overline(f)$ 作为 $f_1, dots, f_n$ 的简写（类似地 $overline(C)$、$overline(x)$、$overline(t)$ 等），用 $overline(M)$ 表示 $M_1 dots M_n$（不加逗号）。]

#bi[We abbreviate operations on pairs of sequences similarly, writing “$overline(C) overline(f)$” for “$C_1 f_1, dots, C_n f_n$”, where $n$ is the length of $overline(C)$ and $overline(f)$, “$overline(C) overline(f);$” for the declarations “$C_1 f_1; dots C_n f_n;$”, and “$"this".overline(f)=overline(f);$” for “$"this".f_1=f_1; dots; "this".f_n=f_n;$”.][我们类似地缩写对序列对的操作：用「$overline(C) overline(f)$」表示「$C_1 f_1, dots, C_n f_n$」（其中 $n$ 是 $overline(C)$ 与 $overline(f)$ 的长度），用「$overline(C) overline(f);$」表示声明「$C_1 f_1; dots C_n f_n;$」，用「$"this".overline(f)=overline(f);$」表示「$"this".f_1=f_1; dots; "this".f_n=f_n;$」。]

#bi[Sequences of field declarations, parameter names, and method declarations are assumed to contain no duplicate names.][字段声明序列、参数名序列与方法声明序列都假定不含重复的名字。]

#p2[The declaration][声明]

#code("class C extends D { C f; K M }")

#bi[introduces a class named $C$ with superclass $D$.][引入一个名为 $C$、超类为 $D$ 的类。]

#bi[The new class has fields $overline(f)$ with types $overline(C)$, a single constructor $K$, and a suite of methods $overline(M)$.][新类具有类型为 $overline(C)$ 的字段 $overline(f)$、一个构造函数 $K$ 以及一组方法 $overline(M)$。]

#bi[The instance variables declared by $C$ are added to the ones declared by $D$ and its superclasses, and should have names distinct from these.][$C$ 声明的实例变量被加到 $D$ 及其超类所声明的实例变量之上，且其名字应与后者不同。]

#bi[The methods of $C$, on the other hand, may either override methods with the same names that are already present in $D$ or add new functionality special to $C$.][另一方面，$C$ 的方法既可以覆盖 $D$ 中已有的同名方法，也可以添加 $C$ 特有的新功能。]

#p2[The constructor declaration][构造函数声明]

#code("C(D g, C f) { super(g); this.f=f; }")

#bi[shows how to initialize the fields of an instance of $C$.][说明如何初始化 $C$ 的一个实例的各字段。]

#bi[Its form is completely determined by the instance variable declarations of $C$ and its superclasses: it must take exactly as many parameters as there are instance variables, and its body must consist of a call to the superclass constructor to initialize its fields from the parameters $overline(g)$, followed by an assignment of the parameters $overline(f)$ to the new fields of the same names declared by $C$.][它的形式完全由 $C$ 及其超类的实例变量声明所决定：它必须恰好取与实例变量数目相同的参数，其函数体必须由一次对超类构造函数的调用（用参数 $overline(g)$ 初始化超类的字段）以及随后把参数 $overline(f)$ 赋给 $C$ 所声明的同名新字段组成。]

#bi[(These constraints are enforced by the typing rule for classes in Figure 19-4.)][（这些约束由图 19-4 中关于类的定型规则强制执行。）]

#bi[In full Java, a subclass constructor must contain a call to its superclass constructor (when the superclass constructor takes arguments); this is the reason that the constructor body here calls #raw("super") to initialize the superclass's instance variables.][在完整 Java 中，子类构造函数必须包含一次对其超类构造函数的调用（当超类构造函数接受参数时）；这就是这里构造函数体要调用 #raw("super") 以初始化超类实例变量的原因。]

#bi[If we did not care about making FJ a literal subset of Java, we could drop the call to #raw("super") and make each constructor initialize all the instance variables directly.][如果我们不在乎让 FJ 成为 Java 的字面子集，就可以去掉对 #raw("super") 的调用，让每个构造函数直接初始化全部实例变量。]

#fig("assets/fig/fig_p277_0.png", [Figure 19-1: Featherweight Java (syntax and subtyping)], [图 19-1：羽量级 Java（语法与子类型化）], 82)

#p2[The method declaration][方法声明]

#code("D m(C x) { return t; }")

#bi[introduces a method named $m$ with result type $D$ and parameters $overline(x)$ of types $overline(C)$.][引入一个名为 $m$ 的方法，其结果类型为 $D$，参数 $overline(x)$ 的类型为 $overline(C)$。]

#bi[The body of the method is the single statement #raw("return t").][该方法体是单条语句 #raw("return t")。]

#bi[The variables $overline(x)$ are bound in $t$.][变量 $overline(x)$ 在 $t$ 中被约束。]

#bi[The special variable #raw("this") is also considered bound in $t$.][特殊变量 #raw("this") 也被视为在 $t$ 中被约束。]

#p2[A class table $"CT"$ is a mapping from class names $C$ to class declarations $"CL"$.][类表 $"CT"$ 是从类名 $C$ 到类声明 $"CL"$ 的映射。]

#bi[A program is a pair $("CT", t)$ of a class table and a term.][程序是一个由类表与项构成的序对 $("CT", t)$。]

#bi[To lighten the notation in what follows, we always assume a fixed class table $"CT"$.][为减轻下文记法的负担，我们总假定一个固定的类表 $"CT"$。]

#p2[Every class has a superclass, declared with #raw("extends").][每个类都有一个用 #raw("extends") 声明的超类。]

#bi[This raises a question: what is the superclass of the #raw("Object") class?][这就引出一个问题：#raw("Object") 类的超类是什么？]

#bi[There are various ways to deal with this issue; the simplest one (which we adopt here) is to take #raw("Object") as a distinguished class name whose definition does not appear in the class table.][处理这个问题有各种办法；最简单的办法（我们在此采用）是把 #raw("Object") 当作一个特殊的类名，其定义不出现在类表中。]

#bi[The auxiliary function that looks up fields in the class table is equipped with a special case for #raw("Object") that returns the empty sequence of fields, denoted $bullet$; #raw("Object") is also assumed to have no methods.][在类表中查找字段的辅助函数对 #raw("Object") 设有一个特例，返回空字段序列，记作 $bullet$；同时假定 #raw("Object") 没有方法。]

#p2[By looking at the class table, we can read off the subtype relation between classes.][通过查看类表，我们可以读出类之间的子类型关系。]

#bi[We write $C <: D$ when $C$ is a subtype of $D$—i.e., subtyping is the reflexive and transitive closure of the immediate subclass relation given by the #raw("extends") clauses in $"CT"$.][当 $C$ 是 $D$ 的子类型时，我们写作 $C <: D$——也就是说，子类型化是由 $"CT"$ 中 #raw("extends") 子句给出的直接子类关系的自反传递闭包。]

#bi[It is defined formally in Figure 19-1.][它在图 19-1 中形式地定义。]

#fig("assets/fig/fig_p279_0.png", [Figure 19-2: Featherweight Java (auxiliary definitions)], [图 19-2：羽量级 Java（辅助定义）], 82)

#p2[The given class table is assumed to satisfy some sanity conditions: (1) $"CT"(C) = "class" C dots$ for every $C in "dom"("CT")$; (2) $"Object" in.not "dom"("CT")$; (3) for every class name $C$ (except #raw("Object")) appearing anywhere in $"CT"$, we have $C in "dom"("CT")$; and (4) there are no cycles in the subtype relation induced by $"CT"$—that is, the $<:$ relation is antisymmetric.][给定的类表假定满足若干健全性条件：（1）对每个 $C in "dom"("CT")$ 都有 $"CT"(C) = "class" C dots$；（2）$"Object" in.not "dom"("CT")$；（3）对 $"CT"$ 中任何位置出现的每个类名 $C$（#raw("Object") 除外），都有 $C in "dom"("CT")$；（4）由 $"CT"$ 导出的子类型关系中没有环——即 $<:$ 关系是反对称的。]

#p2[Note that the types defined by the class table are allowed to be recursive, in the sense that the definition of a class $A$ may use the name $A$ in the types of its methods and instance variables.][注意，类表所定义的类型允许是递归的，其意义是：类 $A$ 的定义可以在其方法与实例变量的类型中使用名字 $A$。]

#bi[Mutual recursion between class definitions is also allowed.][类定义之间的互递归也是允许的。]

#bi[#text(weight: "bold")[Exercise 19.4.1 [«]]: By analogy with the S-Top rule in our lambda-calculus with subtyping, one might expect to see a rule stating that #raw("Object") is a supertype of every class. Why don't we need it here? #h(1fr) □][#text(weight: "bold")[练习 19.4.1 [«]]：类比于带子类型化的 lambda 演算中的 S-Top 规则，人们可能期望看到一条规则，说明 #raw("Object") 是每个类的超类型。为什么我们这里不需要它？#h(1fr) □]

#subsec("", [Auxiliary Definitions], [辅助定义])

#p2[For the typing and evaluation rules, we will need a few auxiliary definitions; these are given in Figure 19-2.][为给出定型规则与求值规则，我们需要一些辅助定义；它们由图 19-2 给出。]

#bi[The fields of a class $C$, written $"fields"(C)$, is a sequence $overline(C) overline(f)$ pairing the class of each field with its name, for all the fields declared in class $C$ and all of its superclasses.][类 $C$ 的字段，写作 $"fields"(C)$，是一个序列 $overline(C) overline(f)$，把每个字段的类与其名字配对，涵盖类 $C$ 及其所有超类中声明的全部字段。]

#bi[The type of the method $m$ in class $C$, written $"mtype"(m, C)$, is a pair, written $overline(B) -> B$, of a sequence of argument types $overline(B)$ and a single result type $B$.][类 $C$ 中方法 $m$ 的类型，写作 $"mtype"(m, C)$，是一个序对，写作 $overline(B) -> B$，由参数类型序列 $overline(B)$ 与单个结果类型 $B$ 构成。]

#bi[Similarly, the body of the method $m$ in class $C$, written $"mbody"(m, C)$, is a pair, written $(overline(x), t)$, of a sequence of parameters $overline(x)$ and a term $t$.][类似地，类 $C$ 中方法 $m$ 的方法体，写作 $"mbody"(m, C)$，是一个序对，写作 $(overline(x), t)$，由参数序列 $overline(x)$ 与项 $t$ 构成。]

#bi[The predicate $"override"(m, D, overline(C) -> C_0)$ judges whether a method $m$ with argument types $overline(C)$ and a result type $C_0$ may be defined in a subclass of $D$.][谓词 $"override"(m, D, overline(C) -> C_0)$ 判定：一个参数类型为 $overline(C)$、结果类型为 $C_0$ 的方法 $m$，是否可以在 $D$ 的某个子类中定义。]

#bi[In case of overriding, if a method with the same name is declared in the superclass then it must have the same type.][在覆盖的情形下，若超类中声明了同名方法，则其类型必须相同。]

#subsec("", [Evaluation], [求值])

#p2[We use a standard call-by-value operational semantics (Figure 19-3).][我们采用标准的按值调用操作语义（图 19-3）。]

#bi[The three computation rules—for field access, method invocation, and casting—were explained in §19.2.][三条计算规则——分别用于字段访问、方法调用与造型——已在 §19.2 中解释。]

#bi[The rest of the rules formalize the call-by-value strategy.][其余规则把按值调用策略形式化。]

#bi[The values that can result from normal termination of the evaluator are fully evaluated object creation terms of the form $"new" C(overline(v))$.][求值器正常终止时可能得到的值，是形如 $"new" C(overline(v))$ 的完全求值的对象创建项。]

#block(width: 100%, breakable: false)[
#block(width: 100%, above: 0.7em, below: 0.3em)[
  #grid(columns: (1fr, 1fr), column-gutter: 20pt,
    text(size: 8pt)[Figure 19-3: Featherweight Java (evaluation)],
    text(font: cjk-font, size: 8.4pt)[图 19-3：羽量级 Java（求值）],
  )
]

#rule-box(
  label: "E-ProjNew",
  premises: ([$"fields"(C_0) = overline(C) overline(f)$],),
  conclusion: ([$"new" C_0(overline(v)).f_i -> v_i$],),
)

#rule-box(
  label: "E-InvkNew",
  premises: ([$"mbody"(m, C_0) = (overline(x), t_0)$],),
  conclusion: ([$"new" C_0(overline(v)).m(overline(u)) -> [overline(x) |-> overline(u), "this" |-> "new" C_0(overline(v))] t_0$],),
)

#rule-box(
  label: "E-CastNew",
  premises: ([$C_0 <: C$],),
  conclusion: ([$(C) "new" C_0(overline(v)) -> "new" C_0(overline(v))$],),
)

#rule-box(
  label: "E-Field",
  premises: ([$t_0 -> t'_0$],),
  conclusion: ([$t_0.f -> t'_0.f$],),
)

#rule-box(
  label: text(size: 7pt)[E-Invk-Recv],
  premises: ([$t_0 -> t'_0$],),
  conclusion: ([$t_0.m(overline(t)) -> t'_0.m(overline(t))$],),
)

#rule-box(
  label: "E-Invk-Arg",
  premises: ([$t_i -> t'_i$],),
  conclusion: ([$v_0.m(v_1, dots, v_i, dots, v_n) -> v_0.m(v_1, dots, t'_i, dots, v_n)$],),
)

#rule-box(
  label: "E-New-Arg",
  premises: ([$t_i -> t'_i$],),
  conclusion: ([$"new" C(v_1, dots, v_i, dots, v_n) -> "new" C(v_1, dots, t'_i, dots, v_n)$],),
)

#rule-box(
  label: "E-Cast",
  premises: ([$t_0 -> t'_0$],),
  conclusion: ([$(C) t_0 -> (C) t'_0$],),
)
]

#p2[Note that the run-time behavior of the cast operation is to test whether the actual type of the object being cast is a subtype of the type declared in the cast.][注意，造型操作的运行时行为是：检查被造型对象的实际类型是否为造型中所声明类型的子类型。]

#bi[If it is, then the cast operation is thrown away and the result is the object itself.][若是，则造型操作被丢弃，结果就是该对象本身。]

#bi[This corresponds exactly to the semantics of Java: a run-time cast does not change an object in any way—it simply either succeeds or else fails and raises an exception.][这恰好对应于 Java 的语义：运行时造型完全不改变对象——它要么成功，要么失败并抛出异常。]

#bi[In FJ, instead of raising an exception a failing cast will just get stuck, since there will be no evaluation rule that applies.][在 FJ 中，失败的造型不会抛出异常，而只是停滞，因为没有任何求值规则适用。]

#subsec("", [Typing], [定型])

#p2[The typing rules for terms, method declarations, and class declarations are given in Figure 19-4.][项、方法声明与类声明的定型规则由图 19-4 给出。]

#bi[An environment $Gamma$ is a finite mapping from variables to types, written $x : C$.][类型环境 $Gamma$ 是从变量到类型的有穷映射，写作 $x : C$。]

#bi[Typing statements for terms have the form $Gamma tack t : C$, read “in the environment $Gamma$, term $t$ has type $C$.”][项的定型陈述形如 $Gamma tack t : C$，读作「在环境 $Gamma$ 中，项 $t$ 具有类型 $C$」。]

#bi[The typing rules are syntax directed, with one rule for each form of term, save that there are three rules for casts (discussed below).][定型规则是语法导向的，每种形式的项各有一条规则，只是造型有三条规则（下文讨论）。]

#bi[The typing rules for constructors and method invocations check that each argument has a type that is a subtype of the one declared for the corresponding formal parameter.][构造函数与方法调用的定型规则检查每个参数的类型是否为相应形式参数所声明类型的子类型。]

#bi[We abbreviate typing statements on sequences in the obvious way, writing $Gamma tack overline(t) : overline(C)$ as shorthand for $Gamma tack t_1 : C_1, dots, Gamma tack t_n : C_n$ and $overline(C) <: overline(D)$ as shorthand for $C_1 <: D_1, dots, C_n <: D_n$.][我们以显然的方式缩写关于序列的定型陈述：用 $Gamma tack overline(t) : overline(C)$ 作为 $Gamma tack t_1 : C_1, dots, Gamma tack t_n : C_n$ 的简写，用 $overline(C) <: overline(D)$ 作为 $C_1 <: D_1, dots, C_n <: D_n$ 的简写。]

#block(width: 100%, breakable: false)[
#block(width: 100%, above: 0.7em, below: 0.3em)[
  #grid(columns: (1fr, 1fr), column-gutter: 20pt,
    text(size: 8pt)[Figure 19-4: Featherweight Java (typing)],
    text(font: cjk-font, size: 8.4pt)[图 19-4：羽量级 Java（定型）],
  )
]

#rule-box(
  label: "T-Var",
  premises: ([$x : C in Gamma$],),
  conclusion: ([$Gamma tack x : C$],),
)

#rule-box(
  label: "T-Field",
  premises: (([$Gamma tack t_0 : C_0$], [$"fields"(C_0) = overline(C) overline(f)$]),),
  conclusion: ([$Gamma tack t_0.f_i : C_i$],),
)

#rule-box(
  label: "T-Invk",
  premises: (
    ([$Gamma tack t_0 : C_0$], [$"mtype"(m, C_0) = overline(D) -> C$]),
    ([$Gamma tack overline(t) : overline(C)$], [$overline(C) <: overline(D)$]),
  ),
  conclusion: ([$Gamma tack t_0.m(overline(t)) : C$],),
)

#rule-box(
  label: "T-New",
  premises: (([$"fields"(C) = overline(D) overline(f)$], [$Gamma tack overline(t) : overline(C)$], [$overline(C) <: overline(D)$]),),
  conclusion: ([$Gamma tack "new" C(overline(t)) : C$],),
)
]

#rule-box(
  label: "T-UCast",
  premises: (([$Gamma tack t_0 : D$], [$D <: C$]),),
  conclusion: ([$Gamma tack (C) t_0 : C$],),
)

#rule-box(
  label: "T-DCast",
  premises: (([$Gamma tack t_0 : D$], [$C <: D$], [$C != D$]),),
  conclusion: ([$Gamma tack (C) t_0 : C$],),
)

#rule-box(
  label: "T-SCast",
  premises: (([$Gamma tack t_0 : D$], [$not (C <: D)$], [$not (D <: C)$], [stupid warning]),),
  conclusion: ([$Gamma tack (C) t_0 : C$],),
)

#rule-box(
  label: "T-Method",
  premises: (
    ([$overline(x) : overline(C), "this" : C_0 tack t_0 : C_0$], [$"CT"(C_0) = "class" C_0 "extends" D { dots }$]),
    ([$"override"(m, D, overline(C) -> C_0)$],),
  ),
  conclusion: ([$C_0 m(overline(C) overline(x)) { "return" t_0; } quad "OK in" C_0$],),
)

#rule-box(
  label: "T-Class",
  premises: (
    ([$K = C(D overline(g), overline(C) overline(f)) { "super"(overline(g)); "this".overline(f)=overline(f); }$],),
    ([$"fields"(D) = overline(D) overline(g)$], [$overline(M) "OK in" C$]),
  ),
  conclusion: ([$"class" C "extends" D { overline(C) overline(f); K overline(M) } quad "OK"$],),
)

#p2[One minor technical innovation in FJ is the introduction of “stupid” casts.][FJ 中的一项小小的技术革新是引入「愚蠢」造型。]

#bi[There are three rules for type casts: in an upcast the subject is a subclass of the target, in a downcast the target is a subclass of the subject, and in a stupid cast the target is unrelated to the subject.][类型造型有三条规则：在向上造型中，主体是目标的子类；在向下造型中，目标是主体的子类；而在愚蠢造型中，目标与主体毫不相关。]

#bi[The Java compiler rejects as ill typed a term containing a stupid cast, but we must allow stupid casts in FJ if we are to formulate type safety as a type preservation theorem for a small-step semantics.][Java 编译器会把含有愚蠢造型的项判为不良类型而拒绝，但若要把类型安全表述为小步语义的维型性定理，我们在 FJ 中就必须允许愚蠢造型。]

#bi[This is because a sensible term may be reduced to one containing a stupid cast.][这是因为一个合理的项可能被归约为含有愚蠢造型的项。]

#bi[For example, consider the following, which uses classes #raw("A") and #raw("B") as defined in §19.2:][例如，考虑下面这个例子，它使用 §19.2 中定义的类 #raw("A") 与 #raw("B")：]

#code("(A)(Object)new B() → (A)new B()")

#p2[We indicate the special nature of stupid casts by including the hypothesis #raw("stupid warning") in the type rule for stupid casts (T-SCast); an FJ typing corresponds to a legal Java typing only if it does not contain this rule.][我们通过在愚蠢造型的定型规则（T-SCast）中包含假设 #raw("stupid warning")，来标示愚蠢造型的特殊性质；一个 FJ 定型只有不含这条规则时，才对应于合法的 Java 定型。]

#p2[Typing statements for method declarations have the form $M "OK in" C$, read “method declaration $M$ is well formed if it occurs in class $C$.”][方法声明的定型陈述形如 $M "OK in" C$，读作「方法声明 $M$ 出现在类 $C$ 中时是良构的」。]

#bi[It uses the term typing relation on the body of the method, where the free variables are the parameters of the method with their declared types, plus the special variable #raw("this") with type $C$.][它对方法体使用项的定型关系，其中自由变量是该方法的各参数（带其声明类型），再加上类型为 $C$ 的特殊变量 #raw("this")。]

#p2[Typing statements for class declarations have the form $"CL" "OK"$, read “class declaration $"CL"$ is well formed.”][类声明的定型陈述形如 $"CL" "OK"$，读作「类声明 $"CL"$ 是良构的」。]

#bi[It checks that the constructor applies #raw("super") to the fields of the superclass and initializes the fields declared in this class, and that each method declaration in the class is ok.][它检查构造函数是否把 #raw("super") 应用于超类的字段并初始化本类所声明的字段，以及类中每个方法声明是否 ok。]

#p2[The type of a term may depend on the type of any methods it invokes, and the type of a method depends on the type of a term (its body), so it behooves us to check that there is no ill-defined circularity here.][项的类型可能依赖于它所调用的任何方法的类型，而方法的类型又依赖于一个项（其方法体）的类型，因此我们有必要检查这里不存在不良定义的循环。]

#bi[Indeed there is none: the circle is broken because the type of each method is explicitly declared.][确实不存在：由于每个方法的类型都被显式声明，这个循环被打断了。]

#bi[It is possible to load the class table and use it for typechecking before all the classes in it have been checked, so long as each class is eventually checked.][可以先把类表装入并用于类型检查，而不必等其中所有类都已检查完毕，只要每个类最终都被检查即可。]

#bi[#text(weight: "bold")[Exercise 19.4.2 [««]]: A number of design decisions in FJ are dictated by the desire to make it a subset of Java, in the sense that every well- or ill-typed FJ program is well- or ill-typed as a Java program, and the well-typed programs behave the same.][#text(weight: "bold")[练习 19.4.2 [««]]：FJ 中的若干设计决策是出于把它做成 Java 之子集的愿望：每个良类型或不良类型的 FJ 程序，作为 Java 程序也相应地是良类型或不良类型的，且良类型程序的行为相同。]

#bi[Suppose this requirement were dropped—i.e., suppose all we wanted was a Java-like core calculus. How would you change the design of FJ to make it simpler or more elegant? #h(1fr) □][假设放弃这一要求——即假设我们只想要一个类似 Java 的核心演算。你会如何改变 FJ 的设计，使其更简单或更优雅？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 19.4.3 [Recommended, ««« 3]]: The operation of assigning a new value to the field of an object is omitted from FJ to simplify its presentation, but it can be added without changing the basic character of the calculus very much.][#text(weight: "bold")[练习 19.4.3［推荐，««« 3］]：为简化表述，FJ 略去了给对象字段赋新值的操作，但加入它并不会在很大程度上改变演算的基本性格。]

#bi[Do this, using the treatment of references in Chapter 13 as a model. #h(1fr) □][请以第 13 章对引用的处理为范本完成此事。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 19.4.4 [««« 3]]: Extend FJ with analogs of Java's #raw("raise") and #raw("try") forms, using the treatment of exceptions in Chapter 14 as a model. #h(1fr) □][#text(weight: "bold")[练习 19.4.4 [««« 3]]：以第 14 章对异常的处理为范本，用 Java 的 #raw("raise") 与 #raw("try") 形式的类似物扩展 FJ。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 19.4.5 [«« 3]]: FJ, like full Java, presents the typing relation in algorithmic form. There is no subsumption rule; instead, several of the other rules include subtyping checks among their premises.][#text(weight: "bold")[练习 19.4.5 [«« 3]]：与完整 Java 一样，FJ 以算法形式给出定型关系。它没有包含规则；相反，其他若干规则在前提中包含了子类型检查。]

#bi[Can the system be reformulated in a more declarative style, dropping most or all of these premises in favor of a single subsumption rule? #h(1fr) □][能否以更具声明性的风格重新表述该系统：去掉其中大部分或全部此类前提，改用单条包含规则？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 19.4.6 [«««]]: Full Java provides both classes and interfaces, which specify the types of methods, but not their implementations.][#text(weight: "bold")[练习 19.4.6 [«««]]：完整 Java 同时提供类与接口，接口规定方法的类型，但不规定其实现。]

#bi[Interfaces are useful because they permit a richer, non-tree-structured, subtype relation: each class has a single superclass (from which it inherits instance variables and method bodies), but may additionally implement any number of interfaces.][接口之所以有用，是因为它们允许更丰富、非树状的子类型关系：每个类只有一个超类（从它继承实例变量与方法体），但可以额外实现任意多个接口。]

#bi[The presence of interfaces in Java actually forces the choice of an algorithmic presentation of the typing relation, which gives each typable term a unique (minimal) type.][Java 中接口的存在实际上迫使我们选择定型关系的算法表述，使每个可定型的项具有唯一（最小）的类型。]

#bi[The reason is an interaction between conditional expressions (written #raw("t1 ? t2 : t3") in Java) and interfaces.][原因在于条件表达式（在 Java 中写作 #raw("t1 ? t2 : t3")）与接口之间的相互作用。]

#bi[1. Show how to extend FJ with interfaces in the style of Java.][1. 说明如何以 Java 风格用接口扩展 FJ。]

#bi[2. Show that, in the presence of interfaces, the subtype relation is not necessarily closed under joins.][2. 证明在存在接口时，子类型关系未必对并（join）封闭。]

#bi[(Recall from §16.3 that the existence of joins played a critical role in the minimal typing property for conditionals.)][（回忆 §16.3：并的存在对条件表达式的最小定型性质起了关键作用。）]

#bi[3. What is Java's typing rule for conditional expressions? Is it reasonable? #h(1fr) □][3. Java 对条件表达式的定型规则是什么？它合理吗？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 19.4.7 [«««]]: FJ includes Java's #raw("this") keyword, but omits #raw("super"). Show how to add it. #h(1fr) □][#text(weight: "bold")[练习 19.4.7 [«««]]：FJ 包含 Java 的 #raw("this") 关键字，但略去了 #raw("super")。请说明如何加入它。#h(1fr) □]

#sec("19.5", [Properties], [性质])

#p2[We can prove a standard type-preservation theorem for FJ.][我们可以为 FJ 证明一个标准的维型性定理。]

#thm("Theorem", "定理", "19.5.1", [Preservation], [维型性])

#bi[If $Gamma tack t : C$ and $t -> t'$, then $Gamma tack t' : C'$ for some $C' <: C$. #h(1fr) □][若 $Gamma tack t : C$ 且 $t -> t'$，则对某个 $C' <: C$ 有 $Gamma tack t' : C'$。#h(1fr) □]

#bi[*Proof:* Exercise [«««]. #h(1fr) □][*证明：*练习 [«««]。#h(1fr) □]

#p2[We can also show a variant of the standard progress theorem: if a program is well typed, then the only way it can get stuck is if it reaches a point where it cannot perform a downcast.][我们还能证明标准可进性定理的一个变体：若程序是良类型的，那么它停滞的唯一方式，就是到达某一点而无法执行向下造型。]

#bi[We use the mechanism of evaluation contexts to identify the failing downcast in the latter case.][在后一种情形中，我们用求值上下文的机制来定位那个失败的向下造型。]

#thm("Lemma", "引理", "19.5.2", "", "")

#bi[Suppose $t$ is a well-typed term.][设 $t$ 是良类型的项。]

#bi[1. If $t = "new" C_0(overline(t)).f$, then $"fields"(C_0) = overline(C) overline(f)$ and $f in overline(f)$.][1. 若 $t = "new" C_0(overline(t)).f$，则 $"fields"(C_0) = overline(C) overline(f)$ 且 $f in overline(f)$。]

#bi[2. If $t = "new" C_0(overline(t)).m(overline(s))$, then $"mbody"(m, C_0) = (overline(x), t_0)$ and $|overline(x)| = |overline(s)|$. #h(1fr) □][2. 若 $t = "new" C_0(overline(t)).m(overline(s))$，则 $"mbody"(m, C_0) = (overline(x), t_0)$ 且 $|overline(x)| = |overline(s)|$。#h(1fr) □]

#bi[*Proof:* Straightforward. #h(1fr) □][*证明：*直接可得。#h(1fr) □]

#thm("Definition", "定义", "19.5.3", "", "")

#bi[The set of evaluation contexts for FJ is defined as follows:][FJ 的求值上下文集合定义如下：]

#grammar(((
  [$E$],
  [#align(left)[#stack(spacing: 5pt,
    [$[thin] quad "evaluation contexts:" quad "hole"$],
    [$E.f quad "field access"$],
    [$E.m(overline(t)) quad "method invocation (receiver)"$],
    [$overline(v).m(overline(v), E, overline(t)) quad "method invocation (arg)"$],
    [$"new" C(overline(v), E, overline(t)) quad "object creation (arg)"$],
    [$(C) E quad "cast"$],
  )]],
),))

#bi[Each evaluation context is a term with a hole (written #raw("[ ]")) somewhere inside it.][每个求值上下文都是一个内部某处带有洞（写作 #raw("[ ]")）的项。]

#bi[We write $E[t]$ for the ordinary term obtained by replacing the hole in $E$ with $t$. #h(1fr) □][我们用 $E[t]$ 表示把 $E$ 中的洞替换为 $t$ 所得的普通项。#h(1fr) □]

#p2[Evaluation contexts capture the notion of the “next subterm to be reduced,” in the sense that, if $t -> t'$, then we can express $t$ and $t'$ as $t = E[r]$ and $t' = E[r']$ for a unique $E$, $r$, and $r'$, with $r -> r'$ by one of the computation rules E-ProjNew, E-InvkNew, or E-CastNew.][求值上下文抓住了「下一个待归约子项」这一概念，其意义是：若 $t -> t'$，则可将 $t$ 与 $t'$ 表示为 $t = E[r]$ 与 $t' = E[r']$，其中 $E$、$r$、$r'$ 唯一，且 $r -> r'$ 由计算规则 E-ProjNew、E-InvkNew 或 E-CastNew 之一给出。]

#thm("Theorem", "定理", "19.5.4", [Progress], [可进性])

#bi[Suppose $t$ is a closed, well-typed normal form.][设 $t$ 是封闭的良类型范式。]

#bi[Then either (1) $t$ is a value, or (2) for some evaluation context $E$, we can express $t$ as $t = E[(C)("new" D(overline(v)))]$, with $D <: C$ not holding. #h(1fr) □][那么要么（1）$t$ 是值，要么（2）对某个求值上下文 $E$，可将 $t$ 表示为 $t = E[(C)("new" D(overline(v)))]$，其中 $D <: C$ 不成立。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations. #h(1fr) □][*证明：*对定型推导作直接归纳。#h(1fr) □]

#p2[The progress property can be sharpened a little: if $t$ contains only upcasts, then it cannot get stuck (and, if the original program contains only upcasts, then evaluation will never produce any casts that are not upcasts).][可进性性质可以再精确一点：若 $t$ 只含向上造型，则它不会停滞（而且，若原程序只含向上造型，那么求值绝不会产生任何非向上造型的造型）。]

#bi[But, in general, we want to use casting to lower the static types of objects, and so we must live with the possibility that casts can fail at run time.][但一般而言，我们希望用造型来降低对象的静态类型，因此必须接受造型在运行时可能失败这一可能性。]

#bi[In full Java, of course, a cast failure does not stop the whole program: it generates an exception that can be caught by a surrounding exception handler.][当然，在完整 Java 中，造型失败并不会使整个程序停止：它会产生一个异常，可由外围的异常处理器捕获。]

#bi[#text(weight: "bold")[Exercise 19.5.5 [««« 3]]: Starting from one of the lambda-calculus typecheckers, build a typechecker and interpreter for Featherweight Java. #h(1fr) □][#text(weight: "bold")[练习 19.5.5 [««« 3]]：从某个 lambda 演算类型检查器出发，为羽量级 Java 构造一个类型检查器与解释器。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 19.5.6 [«««« 3]]: The original FJ paper (Igarashi, Pierce, and Wadler, 1999) also formalizes polymorphic types in the style of GJ.][#text(weight: "bold")[练习 19.5.6 [«««« 3]]：最初的 FJ 论文（Igarashi、Pierce 与 Wadler，1999）还以 GJ 的风格形式化了多态类型。]

#bi[Extend the typechecker and interpreter from Exercise 19.5.5 to include these features.][请扩展练习 19.5.5 的类型检查器与解释器，以包含这些特性。]

#bi[(You will need to read Chapters 23, 25, 26, and 28 before attempting this exercise.) #h(1fr) □][（在尝试本练习之前，你需要先读第 23、25、26 与 28 章。）#h(1fr) □]

#sec("19.6", [Encodings vs. Primitive Objects], [编码与原生对象])

#p2[We have seen two contrasting approaches to the semantics and typing of simple object-oriented languages.][我们已经看到处理简单面向对象语言之语义与定型的两种截然不同的途径。]

#bi[In Chapter 18, we used combinations of features from the simply typed lambda-calculus with records, references, and subtyping to encode objects, classes, and inheritance.][在第 18 章，我们用简单类型 lambda 演算中记录、引用与子类型化等特性的组合，来编码对象、类与继承。]

#bi[In the present chapter, we gave a direct account of a simple language in which objects and classes are primitive mechanisms.][在本章，我们直接处理了一门把对象与类当作原生机制的简单语言。]

#p2[Each of these approaches has its uses.][这两种途径各有其用处。]

#bi[Studying object encodings lays bare the fundamental mechanisms of encapsulation and reuse and allows us to compare them to other mechanisms with related aims.][研究对象编码揭示了封装与复用的基本机制，并使我们能把它们与目标相近的其他机制相比较。]

#bi[These encodings also help in understanding the way objects are translated into yet lower-level languages by compilers, and in understanding the interactions between objects and other language features.][这些编码还有助于理解编译器把对象翻译为更低层语言的方式，以及对象与其他语言特性之间的相互作用。]

#bi[Treating objects as primitive, on the other hand, allows us to talk about their operational semantics and typing behavior directly; this kind of presentation is a better tool for high-level language design and documentation.][另一方面，把对象视为原生的，则使我们能直接谈论其操作语义与定型行为；这种表述方式是高层语言设计与文档化的更好工具。]

#p2[Ultimately, of course, we would like to have both views—a high-level language including primitive features for objects, classes, etc., with its own typing rules and operational semantics, plus a translation from this language to some lower-level language with just records and functions (or, indeed, an even lower-level language with nothing but registers, pointers, and instruction sequences), and finally a proof that this translation is a correct implementation of the high-level language, in the sense that the translation preserves the evaluation and typing properties of the high-level language.][当然，我们最终希望同时拥有这两种视角——一门包含对象、类等原生特性的高层语言，带有自己的定型规则与操作语义；再加上从这门语言到某个只有记录与函数的低层语言（或者甚至是只有寄存器、指针与指令序列的更低层语言）的翻译；最后还要证明该翻译是高层语言的正确实现，即该翻译保持高层语言的求值与定型性质。]

#bi[Many variants of this exercise have been carried out—for FJ itself by League, Trifonov, and Shao (2001), and for other object-oriented core calculi by Hofmann and Pierce (1995b), Bruce (1994, 2002), Abadi, Cardelli, and Viswanathan (1996), and others.][这项工作的许多变体已被完成——对 FJ 本身由 League、Trifonov 与 Shao（2001）完成，对其他面向对象核心演算则由 Hofmann 与 Pierce（1995b）、Bruce（1994，2002）、Abadi、Cardelli 与 Viswanathan（1996）等人完成。]

#sec("19.7", [Notes], [注释])

#p2[This chapter is adapted from the original FJ article by Igarashi, Pierce, and Wadler (1999).][本章改编自 Igarashi、Pierce 与 Wadler（1999）的最初 FJ 论文。]

#bi[The main difference in presentation is that we have used a call-by-value operational semantics, for consistency with the rest of the book, while the original used a nondeterministic beta-reduction relation.][表述上的主要差异在于：为与全书其余部分一致，我们采用了按值调用的操作语义，而原文采用的是非确定的 beta 归约关系。]

#p2[There have been several proofs of type safety for subsets of Java.][关于 Java 子集的类型安全，已有若干证明。]

#bi[In the earliest, Drossopoulou, Eisenbach, and Khurshid (1999), using a technique later mechanically checked by Syme (1997), prove safety for a substantial subset of sequential Java.][最早的一个由 Drossopoulou、Eisenbach 与 Khurshid（1999）给出，他们用了一种后来由 Syme（1997）作机器检验的技术，证明了顺序 Java 一个相当大子集的安全性。]

#bi[Like FJ, they use a small-step operational semantics, but they avoid the subtleties of “stupid casts” by omitting casting entirely.][与 FJ 一样，他们使用小步操作语义，但通过完全略去造型，避开了「愚蠢造型」的微妙之处。]

#bi[Nipkow and Oheimb (1998) give a mechanically checked proof of safety for a somewhat larger core language.][Nipkow 与 Oheimb（1998）为一个稍大的核心语言给出了机器检验的安全性证明。]

#bi[Their language does include casts, but it is formulated using a “big-step” operational semantics, which sidesteps the stupid cast problem.][他们的语言确实包含造型，但用「大步」操作语义表述，从而绕开了愚蠢造型问题。]

#bi[Flatt, Krishnamurthi, and Felleisen (1998a, 1998b) use a small-step semantics and formalize a language with both assignment and casting, treating stupid casts as in FJ.][Flatt、Krishnamurthi 与 Felleisen（1998a，1998b）使用小步语义，形式化了一门同时含赋值与造型的语言，对愚蠢造型的处理与 FJ 相同。]

#bi[Their system is somewhat larger than FJ (the syntax, typing, and operational semantics rules take perhaps three times the space), and its safety proof, though correspondingly longer, is of similar complexity.][他们的系统比 FJ 稍大（语法、定型与操作语义规则所占篇幅约为三倍），其安全性证明虽然相应地更长，复杂度却相近。]

#p2[Of these three studies, Flatt, Krishnamurthi, and Felleisen's is closest to FJ in an important sense: the goal there, as here, is to choose a core calculus that is as small as possible, capturing just the features of Java that are relevant to some particular task.][在这三项研究中，Flatt、Krishnamurthi 与 Felleisen 的工作在一种重要意义上最接近 FJ：那里与这里的目标一样，都是选取一个尽可能小的核心演算，只抓住与某个特定任务相关的 Java 特性。]

#bi[In their case, the task is analyzing an extension of Java with Common Lisp style mixins.][在他们那里，任务是分析用 Common Lisp 风格混入（mixin）对 Java 所作的扩展。]

#bi[The goal of the other two systems mentioned above, on the other hand, is to include as large a subset of Java as possible, since their primary interest is proving the safety of Java itself.][另一方面，上面提到的另外两个系统的目标，是包含尽可能大的 Java 子集，因为它们的主要兴趣在于证明 Java 本身的安全性。]

#p2[The literature on foundations of object-oriented languages contains many papers on formalizing class-based object-oriented languages, either taking classes as primitive (e.g., Wand, 1989a, Bruce, 1994, Bono, Patel, Shmatikov, and Mitchell, 1999b, Bono, Patel, and Shmatikov, 1999a) or translating classes into lower-level mechanisms (e.g., Fisher and Mitchell, 1998, Bono and Fisher, 1998, Abadi and Cardelli, 1996, Pierce and Turner, 1994).][面向对象语言基础方面的文献中，有许多论文对基于类的面向对象语言作形式化：或者把类当作原生的（例如 Wand，1989a；Bruce，1994；Bono、Patel、Shmatikov 与 Mitchell，1999b；Bono、Patel 与 Shmatikov，1999a），或者把类翻译为更低层的机制（例如 Fisher 与 Mitchell，1998；Bono 与 Fisher，1998；Abadi 与 Cardelli，1996；Pierce 与 Turner，1994）。]

#p2[A related thread of work considers models of object-oriented languages in which classes are replaced by some form of method override or delegation (Ungar and Smith, 1987), where individual objects may inherit behaviors from other objects.][一条相关的研究线索考虑这样的面向对象语言模型：其中类被某种形式的方法覆盖或委托所取代（Ungar 与 Smith，1987），单个对象可以从其他对象继承行为。]

#bi[The resulting calculi tend to be somewhat simpler than those for class-based languages, since they deal with a smaller set of concepts.][所得演算往往比基于类的语言之演算稍简单，因为它们处理的概念集合更小。]

#bi[The most highly developed and best known of these is Abadi and Cardelli's object calculus (1996).][其中发展得最完善、最著名的是 Abadi 与 Cardelli 的对象演算（1996）。]

#bi[Another popular one was developed by Fisher, Honsell, and Mitchell (1994).][另一个流行的演算由 Fisher、Honsell 与 Mitchell（1994）提出。]

#p2[A rather different approach to objects, classes, and inheritance, known as multi-methods, has been formalized by Castagna, Ghelli, and Longo (1995).][另一种相当不同的处理对象、类与继承的途径称为多方法（multi-methods），由 Castagna、Ghelli 与 Longo（1995）形式化。]

#bi[The footnote on page 226 gives additional citations.][第 226 页的脚注给出了更多引文。]

#epigraph[Inside every large language is a small language struggling to get out. . . . —Igarashi, Pierce, and Wadler (1999)][每个大语言内部都有一门小语言在挣扎着要出来……——Igarashi、Pierce 与 Wadler（1999）]

#epigraph[Inside every large program is a small program struggling to get out. . . . —Tony Hoare, Efficient Production of Large Programs (1970)][每个大程序内部都有一个小程序在挣扎着要出来……——Tony Hoare，《大程序的高效生产》（1970）]

#epigraph[I'm fat, but I'm thin inside. Has it ever struck you that there's a thin man inside every fat man? —George Orwell, Coming Up For Air (1939)][我胖，但我内里是瘦的。你可曾想过，每个胖男人体内都有一个瘦男人？——George Orwell，《上来透口气》（1939）]


