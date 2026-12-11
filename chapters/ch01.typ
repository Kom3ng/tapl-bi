#import "../template.typ": *

#chapter("1", [Introduction], [引言])

#sec("1.1", [Types in Computer Science], [计算机科学中的类型])

#p2[Modern software engineering recognizes a broad range of formal methods for helping ensure that a system behaves correctly with respect to some specification, implicit or explicit, of its desired behavior.][现代软件工程认可多种多样的形式化方法，用以帮助确保系统相对于其期望行为的某种规约——无论是隐式的还是显式的——正确地运行。]

#bi[On one end of the spectrum are powerful frameworks such as Hoare logic, algebraic specification languages, modal logics, and denotational semantics.][在这个谱系的一端，是霍尔逻辑、代数规约语言、模态逻辑与指称语义这类强有力的框架。]

#bi[These can be used to express very general correctness properties but are often cumbersome to use and demand a good deal of sophistication on the part of programmers.][它们可以用来表达非常一般的正确性性质，但使用起来往往很笨重，并且要求程序员具备相当高的素养。]

#bi[At the other end are techniques of much more modest power—modest enough that automatic checkers can be built into compilers, linkers, or program analyzers and thus be applied even by programmers unfamiliar with the underlying theories.][另一端则是能力温和得多的技术——温和到可以把自动检查器直接做进编译器、链接器或程序分析器，从而让不熟悉其背后理论的程序员也能用上。]

#bi[One well-known instance of this sort of lightweight formal methods is model checkers, tools that search for errors in finite-state systems such as chip designs or communication protocols.][这类轻量级形式化方法中一个著名的实例是模型检验器：这类工具在芯片设计或通信协议这样的有限状态系统中搜索错误。]

#bi[Another that is growing in popularity is run-time monitoring, a collection of techniques that allow a system to detect, dynamically, when one of its components is not behaving according to specification.][另一个日益流行的是运行时监控：它是一组技术，使系统能在动态运行中检测出自己的某个组件何时未按规约行事。]

#bi[But by far the most popular and best established lightweight formal methods are type systems, the central focus of this book.][但迄今为止最流行、也最成熟的轻量级形式化方法，是类型系统——本书的核心主题。]

#p2[As with many terms shared by large communities, it is difficult to define “type system” in a way that covers its informal usage by programming language designers and implementors but is still specific enough to have any bite.][与许多在庞大共同体中共享的术语一样，很难给「类型系统」下一个定义，既能涵盖程序设计语言的设计者与实现者对其的非正式用法，又足够具体而真正有约束力。]

#bi[One plausible definition is this:][一个说得过去的定义是这样的：]

#block(above: 0.55em, below: 0.65em, inset: (x: 2.4em))[
  #bi[A type system is a tractable syntactic method for proving the absence of certain program behaviors by classifying phrases according to the kinds of values they compute.][类型系统是一种可行的语法方法，它通过按短语所计算出的值的种类对短语进行分类，来证明某些程序行为不会发生。]
]

#p2[A number of points deserve comment.][有几点值得说明。]

#bi[First, this definition identifies type systems as tools for reasoning about programs.][首先，这个定义把类型系统视为推理程序的工具。]

#bi[This wording reflects the orientation of this book toward the type systems found in programming languages.][这种措辞反映了本书的取向：关注程序设计语言中的类型系统。]

#bi[More generally, the term type systems (or type theory) refers to a much broader field of study in logic, mathematics, and philosophy.][更一般地说，「类型系统」（或「类型论」）一词指的是逻辑学、数学与哲学中一个宽广得多的研究领域。]

#bi[Type systems in this sense were first formalized in the early 1900s as ways of avoiding the logical paradoxes, such as Russell’s (Russell, 1902), that threatened the foundations of mathematics.][这个意义上的类型系统最早在 20 世纪初被形式化，用来避免那些威胁数学基础的逻辑悖论，例如罗素悖论（Russell, 1902）。]

#bi[During the twentieth century, types have become standard tools in logic, especially in proof theory (see Gandy, 1976 and Hindley, 1997), and have permeated the language of philosophy and science.][在 20 世纪，类型已成为逻辑学——尤其是证明论——中的标准工具（见 Gandy, 1976 与 Hindley, 1997），并渗透进了哲学与科学的语言之中。]

#bi[Major landmarks in this area include Russell’s original ramified theory of types (Whitehead and Russell, 1910), Ramsey’s simple theory of types (1925)—the basis of Church’s simply typed lambda-calculus (1940)—Martin-Löf’s constructive type theory (1973, 1984), and Berardi, Terlouw, and Barendregt’s pure type systems (Berardi, 1988; Terlouw, 1989; Barendregt, 1992).][这一领域的主要里程碑包括：罗素最初的分支类型论（Whitehead and Russell, 1910）、拉姆齐的简单类型论（1925）——邱奇的简单类型 λ 演算（1940）的基础——马丁-洛夫的构造类型论（1973, 1984），以及 Berardi、Terlouw 与 Barendregt 的纯类型系统（Berardi, 1988; Terlouw, 1989; Barendregt, 1992）。]

#p2[Even within computer science, there are two major branches to the study of type systems.][即使在计算机科学内部，类型系统的研究也有两大分支。]

#bi[The more practical, which concerns applications to programming languages, is the main focus of this book.][较实用的一支涉及在程序设计语言中的应用，是本书的主要关注点。]

#bi[The more abstract focuses on connections between various “pure typed lambda-calculi” and varieties of logic, via the Curry-Howard correspondence (§9.4).][较抽象的一支则关注各种「纯类型化 λ 演算」与各类逻辑之间的联系，其桥梁是 Curry–Howard 对应（§9.4）。]

#bi[Similar concepts, notations, and techniques are used by both communities, but with some important differences in orientation.][两个共同体使用相似的概念、记号与技术，但在取向上有一些重要差别。]

#bi[For example, research on typed lambda-calculi is usually concerned with systems in which every well-typed computation is guaranteed to terminate, whereas most programming languages sacrifice this property for the sake of features like recursive function definitions.][例如，类型化 λ 演算的研究通常关心的是每个良类型计算都保证终止的系统，而大多数程序设计语言为了递归函数定义之类的特性宁可牺牲这一性质。]

#p2[Another important element in the above definition is its emphasis on classification of terms—syntactic phrases—according to the properties of the values that they will compute when executed.][上述定义中另一个重要之处，是它强调按项——语法短语——在执行时所计算出的值的性质来对它们分类。]

#bi[A type system can be regarded as calculating a kind of static approximation to the run-time behaviors of the terms in a program.][可以把类型系统看作是在计算程序中各项运行时行为的一种静态近似。]

#bi[(Moreover, the types assigned to terms are generally calculated compositionally, with the type of an expression depending only on the types of its subexpressions.)][（此外，赋给项的类型通常是按组合方式计算的：一个表达式的类型只依赖于其子表达式的类型。）]

#p2[The word “static” is sometimes added explicitly—we speak of a “statically typed programming language,” for example—to distinguish the sorts of compile-time analyses we are considering here from the dynamic or latent typing found in languages such as Scheme (Sussman and Steele, 1975; Kelsey, Clinger, and Rees, 1998; Dybvig, 1996), where run-time type tags are used to distinguish different kinds of structures in the heap.][有时会明确加上「静态」二字——例如我们说「静态类型化的程序设计语言」——以区别于 Scheme（Sussman and Steele, 1975; Kelsey, Clinger, and Rees, 1998; Dybvig, 1996）这类语言中的动态定型或潜在定型：在那里，运行时类型标记被用来区分堆中不同种类的结构。]

#bi[Terms like “dynamically typed” are arguably misnomers and should probably be replaced by “dynamically checked,” but the usage is standard.][像「动态类型化」这样的说法可以说是个误称，或许应当换成「动态检查」，但这种用法已成惯例。]

#p2[Being static, type systems are necessarily also conservative: they can categorically prove the absence of some bad program behaviors, but they cannot prove their presence, and hence they must also sometimes reject programs that actually behave well at run time.][由于是静态的，类型系统也必然是保守的：它们能断然证明某些不良程序行为不会发生，却不能证明这些行为会出现，因此有时不得不拒绝那些在运行时实际上表现良好的程序。]

#bi[For example, a program like][例如，像下面这样的程序]

// 说明：template.typ 的 #code 宏用了 text(leading: ...)，该参数在 Typst 0.13 中不存在，
// 一调用即报错；此处不改模板，改用同样的版式（通栏 + 等宽 + 左缩进）直接排。
#block(width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em))[
  #set text(font: mono-font, size: 8.2pt)
  if #"<complex test>" then 5 else #"<type error>"
]

#bi[will be rejected as ill-typed, even if it happens that the #"<complex test>" will always evaluate to true, because a static analysis cannot determine that this is the case.][会被当作类型不合格而拒绝，即使 #"<complex test>" 恰好总是求值为 $"true"$，因为静态分析无法判定确实如此。]

#bi[The tension between conservativity and expressiveness is a fundamental fact of life in the design of type systems.][保守性与表达力之间的张力，是类型系统设计中一个无法回避的基本事实。]

#bi[The desire to allow more programs to be typed—by assigning more accurate types to their parts—is the main force driving research in the field.][希望让更多程序可定型——办法是给它们的各部分赋予更精确的类型——是推动这一领域研究的主要动力。]

#p2[A related point is that the relatively straightforward analyses embodied in most type systems are not capable of proscribing arbitrary undesired program behaviors; they can only guarantee that well-typed programs are free from certain kinds of misbehavior.][与此相关的一点是：大多数类型系统所体现的分析相对直接，无法禁止任意的不期望程序行为；它们只能保证良类型程序不会出现某些特定的不当行为。]

#bi[For example, most type systems can check statically that the arguments to primitive arithmetic operations are always numbers, that the receiver object in a method invocation always provides the requested method, etc., but not that the second argument to the division operation is non-zero, or that array accesses are always within bounds.][例如，大多数类型系统能静态地检查：基本算术运算的参数总是数值，方法调用中的接收者对象总是提供所请求的方法，等等；但不能检查除法运算的第二个参数非零，或数组访问总在界内。]

#p2[The bad behaviors that can be eliminated by the type system in a given language are often called run-time type errors.][在某一语言中能被类型系统排除的不良行为，通常称为运行时类型错误。]

#bi[It is important to keep in mind that this set of behaviors is a per-language choice: although there is substantial overlap between the behaviors considered to be run-time type errors in different languages, in principle each type system comes with a definition of the behaviors it aims to prevent.][要记住：这组行为是逐语言选定的——尽管不同语言视为运行时类型错误的行为有相当大的重叠，原则上每个类型系统都附带一份它旨在防止的行为的定义。]

#bi[The safety (or soundness) of each type system must be judged with respect to its own set of run-time errors.][每个类型系统的安全性（或可靠性）都必须相对于它自己的那组运行时错误来评判。]

#p2[The sorts of bad behaviors detected by type analysis are not restricted to low-level faults like invoking non-existent methods: type systems are also used to enforce higher-level modularity properties and to protect the integrity of user-defined abstractions.][类型分析所检出的不良行为并不局限于调用不存在的方法这类低级故障：类型系统还被用来强制实施更高层的模块化性质，并保护用户定义抽象的完整性。]

#bi[Violations of information hiding, such as directly accessing the fields of a data value whose representation is supposed to be abstract, are run-time type errors in exactly the same way as, for example, treating an integer as a pointer and using it to crash the machine.][对信息隐藏的破坏——例如直接访问某个表示本应抽象的数据值的字段——与比如把整数当作指针使用、借此使机器崩溃，是完全同等意义上的运行时类型错误。]

#p2[Typecheckers are typically built into compilers or linkers.][类型检查器通常内置于编译器或链接器中。]

#bi[This implies that they must be able to do their job automatically, with no manual intervention or interaction with the programmer—i.e., they must embody computationally tractable analyses.][这意味着它们必须能自动完成本职工作，无需人工干预或与程序员交互——也就是说，它们必须体现计算上可行的分析。]

#bi[However, there is still plenty of room for requiring guidance from the programmer, in the form of explicit type annotations in programs.][不过，以程序中显式类型标注的形式要求程序员提供指引，仍有很大余地。]

#bi[Usually, these annotations are kept fairly light, to make programs easier to write and read.][通常这些标注保持得相当轻量，以便程序更易写、易读。]

#bi[But, in principle, a full proof that the program meets some arbitrary specification could be encoded in type annotations; in this case, the typechecker would effectively become a proof checker.][但原则上，程序满足某个任意规约的完整证明可以编码进类型标注；此时类型检查器实际上就成了证明检查器。]

#bi[Technologies like Extended Static Checking (Detlefs, Leino, Nelson, and Saxe, 1998) are working to settle this territory between type systems and full-scale program verification methods, implementing fully automatic checks for some broad classes of correctness properties that rely only on “reasonably light” program annotations to guide their work.][像扩展静态检查（Detlefs, Leino, Nelson, and Saxe, 1998）这样的技术正致力于开拓类型系统与全规模程序验证方法之间的这片地带，为若干大类正确性性质实现全自动检查，而只需依赖「相当轻量」的程序标注来指引其工作。]

#p2[By the same token, we are most interested in methods that are not just automatable in principle, but that actually come with efficient algorithms for checking types.][同理，我们最感兴趣的是那些不仅在原则上可自动化、而且确实配有高效类型检查算法的方法。]

#bi[However, exactly what counts as efficient is a matter of debate.][然而，究竟什么算高效，仍有争议。]

#bi[Even widely used type systems like that of ML (Damas and Milner, 1982) may exhibit huge typechecking times in pathological cases (Henglein and Mairson, 1991).][即便是 ML（Damas and Milner, 1982）这样广泛使用的类型系统，在病态情形下也可能表现出极其漫长的类型检查时间（Henglein and Mairson, 1991）。]

#bi[There are even languages with typechecking or type reconstruction problems that are undecidable, but for which algorithms are available that halt quickly “in most cases of practical interest” (e.g. Pierce and Turner, 2000; Nadathur and Miller, 1988; Pfenning, 1994).][甚至有些语言，其类型检查或类型重构问题是不可判定的，但仍存在「在大多数实际感兴趣的情形下」能快速停机的算法（例如 Pierce and Turner, 2000; Nadathur and Miller, 1988; Pfenning, 1994）。]

#sec("1.2", [What Type Systems Are Good For], [类型系统的用途])

#subsec("", [Detecting Errors], [检测错误])

#p2[The most obvious benefit of static typechecking is that it allows early detection of some programming errors.][静态类型检查最明显的好处，是能及早发现某些程序设计错误。]

#bi[Errors that are detected early can be fixed immediately, rather than lurking in the code to be discovered much later, when the programmer is in the middle of something else—or even after the program has been deployed.][及早发现的错误可以立即修正，而不是潜伏在代码里，直到很久以后才被发现——那时程序员正忙着别的事，甚至可能程序已经部署了。]

#bi[Moreover, errors can often be pinpointed more accurately during typechecking than at run time, when their effects may not become visible until some time after things begin to go wrong.][此外，错误在类型检查期间往往能比在运行时被更精确地定位：运行时，错误的影响可能要等到出了问题之后一段时间才显现出来。]

#p2[In practice, static typechecking exposes a surprisingly broad range of errors.][在实践中，静态类型检查揭示出的错误范围之广出人意料。]

#bi[Programmers working in richly typed languages often remark that their programs tend to “just work” once they pass the typechecker, much more often than they feel they have a right to expect.][使用类型丰富的语言的程序员常说，程序一旦通过类型检查器，往往就「直接能跑」，其频率远超出他们觉得自己有权期望的程度。]

#bi[One possible explanation for this is that not only trivial mental slips (e.g., forgetting to convert a string to a number before taking its square root), but also deeper conceptual errors (e.g., neglecting a boundary condition in a complex case analysis, or confusing units in a scientific calculation), will often manifest as inconsistencies at the level of types.][一种可能的解释是：不仅琐碎的一时疏忽（例如取平方根之前忘了把字符串转换成数值），而且更深层的概念错误（例如在复杂的情形分析中忽略了边界条件，或在科学计算中混淆了单位），往往都会在类型层面表现为不一致。]

#bi[The strength of this effect depends on the expressiveness of the type system and on the programming task in question: programs that manipulate a variety of data structures (e.g., symbol processing applications such as compilers) offer more purchase for the typechecker than programs involving just a few simple types, such as numerical calculations in scientific applications (though, even here, refined type systems supporting dimension analysis [Kennedy, 1994] can be quite useful).][这种效应的强弱取决于类型系统的表达力以及所涉及的编程任务：操作多种数据结构的程序（例如编译器这类符号处理应用）给类型检查器提供的着力点，多于只涉及少数几种简单类型的程序，例如科学应用中的数值计算（不过即便在这里，支持量纲分析的精细类型系统 [Kennedy, 1994] 也相当有用）。]

#p2[Obtaining maximum benefit from the type system generally involves some attention on the part of the programmer, as well as a willingness to make good use of the facilities provided by the language; for example, a complex program that encodes all its data structures as lists will not get as much help from the compiler as one that defines a different datatype or abstract type for each.][要从类型系统获得最大收益，通常需要程序员投入一些心思，并愿意善用语言提供的设施；例如，一个把所有数据结构都编码为列表的复杂程序，从编译器得到的帮助就不如一个为每种结构分别定义数据类型或抽象类型的程序多。]

#bi[Expressive type systems offer numerous “tricks” for encoding information about structure in terms of types.][表达力强的类型系统提供了许多「技巧」，用类型来编码关于结构的信息。]

#p2[For some sorts of programs, a typechecker can also be an invaluable maintenance tool.][对某些类型的程序而言，类型检查器还是无价的维护工具。]

#bi[For example, a programmer who needs to change the definition of a complex data structure need not search by hand to find all the places in a large program where code involving this structure needs to be fixed.][例如，需要修改某个复杂数据结构定义的程序员，不必手工搜索大型程序中所有涉及该结构、需要修改的代码位置。]

#bi[Once the declaration of the datatype has been changed, all of these sites become type-inconsistent, and they can be enumerated simply by running the compiler and examining the points where typechecking fails.][一旦数据类型声明被修改，所有这些位置都会变得类型不一致，只要运行编译器并查看类型检查失败之处，就能把它们逐一列出。]

#subsec("", [Abstraction], [抽象])

#p2[Another important way in which type systems support the programming process is by enforcing disciplined programming.][类型系统支持编程过程的另一个重要方式，是强制推行有纪律的编程。]

#bi[In particular, in the context of large-scale software composition, type systems form the backbone of the module languages used to package and tie together the components of large systems.][特别是在大规模软件组合的背景下，类型系统构成了模块语言的骨干，这些模块语言用于打包并连接大型系统的各个组件。]

#bi[Types show up in the interfaces of modules (and related structures such as classes); indeed, an interface itself can be viewed as “the type of a module,” providing a summary of the facilities provided by the module—a kind of partial contract between implementors and users.][类型出现在模块（以及类等相关结构）的接口中；事实上，接口本身可以看作「模块的类型」，它概括了该模块所提供的设施——是实现者与使用者之间的一种部分契约。]

#p2[Structuring large systems in terms of modules with clear interfaces leads to a more abstract style of design, where interfaces are designed and discussed independently from their eventual implementations.][用具有清晰接口的模块来构造大型系统，会带来更抽象的设计风格：接口的设计与讨论独立于其最终实现。]

#bi[More abstract thinking about interfaces generally leads to better design.][对接口作更抽象的思考，通常会带来更好的设计。]

#subsec("", [Documentation], [文档])

#p2[Types are also useful when reading programs.][在阅读程序时，类型也有用。]

#bi[The type declarations in procedure headers and module interfaces constitute a form of documentation, giving useful hints about behavior.][过程头部与模块接口中的类型声明构成了一种文档，就行为给出有用的提示。]

#bi[Moreover, unlike descriptions embedded in comments, this form of documentation cannot become outdated, since it is checked during every run of the compiler.][此外，与写在注释里的描述不同，这种文档不会过时，因为它在每次运行编译器时都会被检查。]

#bi[This role of types is particularly important in module signatures.][类型的这一作用在模块签名中尤为重要。]

#subsec("", [Language Safety], [语言安全性])

#p2[The term “safe language” is, unfortunately, even more contentious than “type system.”][遗憾的是，「安全语言」这个说法比「类型系统」争议更大。]

#bi[Although people generally feel they know one when they see it, their notions of exactly what constitutes language safety are strongly influenced by the language community to which they belong.][尽管人们一般觉得自己见到就能认出来，但他们对究竟什么构成语言安全性的看法，深受自己所属语言共同体的影响。]

#p2[Informally, though, safe languages can be defined as ones that make it impossible to shoot yourself in the foot while programming.][不过，非正式地说，安全语言可以定义为这样的语言：用它编程时不可能搬起石头砸自己的脚。]

#p2[Refining this intuition a little, we could say that a safe language is one that protects its own abstractions.][把这个直觉稍加细化，我们可以说：安全语言是保护自身抽象的语言。]

#bi[Every high-level language provides abstractions of machine services.][每种高级语言都提供对机器服务的抽象。]

#bi[Safety refers to the language’s ability to guarantee the integrity of these abstractions and of higher-level abstractions introduced by the programmer using the definitional facilities of the language.][安全性指的是语言保证这些抽象、以及程序员用语言的定义设施引入的更高层抽象之完整性的能力。]

#bi[For example, a language may provide arrays, with access and update operations, as an abstraction of the underlying memory.][例如，语言可以提供带访问与更新操作的数组，作为对底层内存的抽象。]

#bi[A programmer using this language then expects that an array can be changed only by using the update operation on it explicitly—and not, for example, by writing past the end of some other data structure.][使用这种语言的程序员于是期望：数组只能通过显式地对它使用更新操作来改变——而不能比如通过写到某个其他数据结构的末尾之外来改变。]

#bi[Similarly, one expects that lexically scoped variables can be accessed only from within their scopes, that the call stack truly behaves like a stack, etc.][同样，人们期望词法作用域的变量只能从其作用域内部访问，期望调用栈真正像栈一样运作，等等。]

#bi[In a safe language, such abstractions can be used abstractly; in an unsafe language, they cannot: in order to completely understand how a program may (mis)behave, it is necessary to keep in mind all sorts of low-level details such as the layout of data structures in memory and the order in which they will be allocated by the compiler.][在安全语言中，这类抽象可以被抽象地使用；在不安全语言中则不行：要完全理解一个程序可能如何（错误地）行为，必须把各种底层细节都记在脑中，例如数据结构在内存中的布局，以及编译器分配它们的顺序。]

#bi[In the limit, programs in unsafe languages may disrupt not only their own data structures but even those of the run-time system; the results in this case can be completely arbitrary.][极端情况下，不安全语言中的程序不仅可能破坏自己的数据结构，甚至可能破坏运行时系统的数据结构；此时结果可以完全是任意的。]

#p2[Language safety is not the same thing as static type safety.][语言安全性并不等同于静态类型安全。]

#bi[Language safety can be achieved by static checking, but also by run-time checks that trap nonsensical operations just at the moment when they are attempted and stop the program or raise an exception.][语言安全性可以通过静态检查实现，也可以通过运行时检查实现：后者在无意义的操作被尝试的那一刻将其捕获，并停止程序或抛出异常。]

#bi[For example, Scheme is a safe language, even though it has no static type system.][例如，Scheme 是一种安全语言，尽管它没有静态类型系统。]

#p2[Conversely, unsafe languages often provide “best effort” static type checkers that help programmers eliminate at least the most obvious sorts of slips, but such languages do not qualify as type-safe either, according to our definition, since they are generally not capable of offering any sort of guarantees that well-typed programs are well behaved—typecheckers for these languages can suggest the presence of run-time type errors (which is certainly better than nothing) but not prove their absence.][反过来，不安全语言常常提供「尽力而为」的静态类型检查器，帮助程序员至少消除最明显的那类疏忽；但按我们的定义，这样的语言仍算不上类型安全的，因为它们一般无法给出任何保证，说良类型的程序行为良好——这些语言的类型检查器可以提示运行时类型错误的存在（这当然聊胜于无），却不能证明它们不存在。]

#block(above: 0.8em, below: 0.8em, width: 100%)[
  #set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 8.3pt)
  #table(
    columns: (auto, 1fr, 1fr),
    stroke: 0.5pt,
    inset: (x: 8pt, y: 5pt),
    align: center + horizon,
    table.header(
      [],
      [Statically checked#linebreak()静态检查],
      [Dynamically checked#linebreak()动态检查],
    ),
    [Safe#linebreak()安全],
    [ML, Haskell, Java, etc.],
    [Lisp, Scheme, Perl, Postscript, etc.],
    [Unsafe#linebreak()不安全],
    [C, C++, etc.],
    [],
  )
]

#p2[The emptiness of the bottom-right entry in the preceding table is explained by the fact that, once facilities are in place for enforcing the safety of most operations at run time, there is little additional cost to checking all operations.][上表中右下角一项之所以为空，是因为：一旦有了在运行时强制大多数操作安全性的设施，再检查所有操作的额外代价就很小了。]

#bi[(Actually, there are a few dynamically checked languages, e.g., some dialects of Basic for microcomputers with minimal operating systems, that do offer low-level primitives for reading and writing arbitrary memory locations, which can be misused to destroy the integrity of the run-time system.)][（实际上，确有少数动态检查的语言——例如为仅有极简操作系统的微机设计的某些 Basic 方言——确实提供读写任意内存地址的底层原语，这些原语可能被滥用来破坏运行时系统的完整性。）]

#p2[Run-time safety is not normally achievable by static typing alone.][运行时安全性通常无法仅靠静态定型达成。]

#bi[For example, all of the languages listed as safe in the table above actually perform array-bounds checking dynamically.][例如，上表中列为安全的所有语言，实际上都在动态地进行数组边界检查。]

#bi[Similarly, statically checked languages sometimes choose to provide operations (e.g., the down-cast operator in Java—see §15.5) whose typechecking rules are actually unsound—language safety is obtained by checking each use of such a construct dynamically.][同样，静态检查的语言有时会选择提供一些操作（例如 Java 中的向下强制转换运算符——见 §15.5），其类型检查规则实际上并不可靠——语言安全性是通过动态地检查此类构造的每次使用而获得的。]

#p2[Language safety is seldom absolute.][语言安全性很少是绝对的。]

#bi[Safe languages often offer programmers “escape hatches,” such as foreign function calls to code written in other, possibly unsafe, languages.][安全语言常常给程序员提供「逃生口」，例如对用其他（可能不安全的）语言编写的代码的外部函数调用。]

#bi[Indeed, such escape hatches are sometimes provided in a controlled form within the language itself—Obj.magic in OCaml (Leroy, 2000), Unsafe.cast in the New Jersey implementation of Standard ML, etc.][事实上，这类逃生口有时以受控的形式提供在语言自身之中——OCaml 中的 Obj.magic（Leroy, 2000）、Standard ML 的 New Jersey 实现中的 Unsafe.cast，等等。]

#bi[Modula-3 (Cardelli et al., 1989; Nelson, 1991) and C♯ (Wille, 2000) go yet further, offering an “unsafe sublanguage” intended for implementing low-level run-time facilities such as garbage collectors.][Modula-3（Cardelli et al., 1989; Nelson, 1991）与 C♯（Wille, 2000）走得更远，提供了一种「不安全子语言」，用于实现垃圾回收器之类的底层运行时设施。]

#bi[The special features of this sublanguage may be used only in modules explicitly marked unsafe.][这种子语言的特性只可在显式标记为 unsafe 的模块中使用。]

#p2[Cardelli (1996) articulates a somewhat different perspective on language safety, distinguishing between so-called trapped and untrapped run-time errors.][Cardelli（1996）阐述了关于语言安全性的一种略有不同的视角，区分所谓「捕获型」与「非捕获型」运行时错误。]

#bi[A trapped error causes a computation to stop immediately (or to raise an exception that can be handled cleanly within the program), while untrapped errors may allow the computation to continue (at least for a while).][捕获型错误使计算立即停止（或抛出可在程序内干净处理的异常），而非捕获型错误则可能让计算继续下去（至少再继续一阵）。]

#bi[An example of an untrapped error might be accessing data beyond the end of an array in a language like C.][非捕获型错误的一个例子，可能是在 C 这样的语言中访问数组末尾之外的数据。]

#bi[A safe language, in this view, is one that prevents untrapped errors at run time.][按这种观点，安全语言就是在运行时防止非捕获型错误的语言。]

#p2[Yet another point of view focuses on portability; it can be expressed by the slogan, “A safe language is completely defined by its programmer’s manual.”][还有一种观点关注可移植性，可以用一句口号表达：「安全语言完全由它的程序员手册所定义。」]

#bi[Let the definition of a language be the set of things the programmer needs to understand in order to predict the behavior of every program in the language.][我们把一种语言的定义取为：程序员为了预测该语言中每个程序的行为而需要理解的全部内容。]

#bi[Then the manual for a language like C does not constitute a definition, since the behavior of some programs (e.g., ones involving unchecked array accesses or pointer arithmetic) cannot be predicted without knowing the details of how a particular C compiler lays out structures in memory, etc., and the same program may have quite different behaviors when executed by different compilers.][那么，像 C 这样的语言的手册并不构成一个定义，因为某些程序（例如涉及未检查的数组访问或指针算术的程序）的行为，若不了解某个具体 C 编译器如何在内存中布局结构等细节，就无法预测；而且同一个程序由不同编译器执行时可能有相当不同的行为。]

#bi[By contrast, the manuals for [three language names missing in the source] specify (with varying degrees of rigor) the exact behavior of all programs in the language.][相比之下，〔原文此处缺失三个语言名，待核对〕的手册（以不同程度的严格性）规定了该语言中所有程序的确切行为。]

#bi[A well-typed program will yield the same results under any correct implementation of these languages.][一个良类型的程序，在这些语言的任何正确实现下都会产生相同的结果。]

#subsec("", [Efficiency], [效率])

#p2[The first type systems in computer science, beginning in the 1950s in languages such as Fortran (Backus, 1981), were introduced to improve the efficiency of numerical calculations by distinguishing between integer-valued arithmetic expressions and real-valued ones; this allowed the compiler to use different representations and generate appropriate machine instructions for primitive operations.][计算机科学中最早的类型系统于 20 世纪 50 年代出现在 Fortran（Backus, 1981）这类语言中，其引入是为了通过区分整数值算术表达式与实数值算术表达式来提高数值计算的效率；这使编译器能为基本操作采用不同的表示并生成合适的机器指令。]

#bi[In safe languages, further efficiency improvements are gained by eliminating many of the dynamic checks that would be needed to guarantee safety (by proving statically that they will always be satisfied).][在安全语言中，还能通过消除许多为保障安全性本会需要的动态检查（办法是静态地证明这些检查总会满足）来进一步提高效率。]

#bi[Today, most high-performance compilers rely heavily on information gathered by the typechecker during optimization and code-generation phases.][如今，大多数高性能编译器在优化与代码生成阶段都严重依赖类型检查器收集的信息。]

#bi[Even compilers for languages without type systems per se work hard to recover approximations to this typing information.][即便是为本身没有类型系统的语言编写的编译器，也努力设法恢复出这类定型信息的近似。]

#p2[Efficiency improvements relying on type information can come from some surprising places.][依赖类型信息的效率改进，可能来自一些出人意料的地方。]

#bi[For example, it has recently been shown that not only code generation decisions but also pointer representation in parallel scientific programs can be improved using the information generated by type analysis.][例如，最近有研究表明，不仅代码生成决策，连并行科学程序中的指针表示，都可以借助类型分析产生的信息加以改进。]

#bi[The Titanium language (Yelick et al., 1998) uses type inference techniques to analyze the scopes of pointers and is able to make measurably better decisions on this basis than programmers explicitly hand-tuning their programs.][Titanium 语言（Yelick et al., 1998）用类型推断技术分析指针的作用域，并在此基础上能做出可测量地优于程序员手工调优的决定。]

#bi[The ML Kit Compiler uses a powerful region inference algorithm (Gifford, Jouvelot, Lucassen, and Sheldon, 1987; Jouvelot and Gifford, 1991; Talpin and Jouvelot, 1992; Tofte and Talpin, 1994, 1997; Tofte and Birkedal, 1998) to replace most (in some programs, all) of the need for garbage collection by stack-based memory management.][ML Kit 编译器使用强大的区域推断算法（Gifford, Jouvelot, Lucassen, and Sheldon, 1987; Jouvelot and Gifford, 1991; Talpin and Jouvelot, 1992; Tofte and Talpin, 1994, 1997; Tofte and Birkedal, 1998），以基于栈的内存管理取代了大部分（在某些程序中是全部）垃圾回收需求。]

#subsec("", [Further Applications], [更多应用])

#p2[Beyond their traditional uses in programming and language design, type systems are now being applied in many more specific ways in computer science and related disciplines.][除了在程序设计与语言设计中的传统用途之外，类型系统如今在计算机科学及相关学科中以许多更具体的方式得到应用。]

#bi[We sketch just a few here.][这里只略述少数几项。]

#p2[An increasingly important application area for type systems is computer and network security.][类型系统日益重要的一个应用领域是计算机与网络安全。]

#bi[Static typing lies at the core of the security model of Java and of the JINI “plug and play” architecture for network devices (Arnold et al., 1999), for example, and is a critical enabling technology for Proof-Carrying Code (Necula and Lee, 1996, 1998; Necula, 1997).][例如，静态定型位于 Java 以及面向网络设备的 JINI「即插即用」架构（Arnold et al., 1999）安全模型的核心，并且是携带证明的代码（Proof-Carrying Code；Necula and Lee, 1996, 1998; Necula, 1997）的关键使能技术。]

#bi[At the same time, many fundamental ideas developed in the security community are being re-explored in the context of programming languages, where they often appear as type analyses (e.g., Abadi, Banerjee, Heintze, and Riecke, 1999; Abadi, 1999; Leroy and Rouaix, 1998; etc.).][与此同时，安全共同体中发展出的许多基本思想正在程序设计语言的语境下被重新探讨，在那里它们常常以类型分析的形式出现（例如 Abadi, Banerjee, Heintze, and Riecke, 1999; Abadi, 1999; Leroy and Rouaix, 1998; 等）。]

#bi[Conversely, there is growing interest in applying programming language theory directly to problems in the security domain (e.g., Abadi, 1999; Sumii and Pierce, 2001).][反过来，把程序设计语言理论直接应用于安全领域问题的兴趣也在增长（例如 Abadi, 1999; Sumii and Pierce, 2001）。]

#p2[Typechecking and inference algorithms can be found in many program analysis tools other than compilers.][类型检查与推断算法出现在编译器之外的许多程序分析工具中。]

#bi[For example, AnnoDomini, a Year 2000 conversion utility for Cobol programs, is based on an ML-style type inference engine (Eidorff et al., 1999).][例如，AnnoDomini——一个用于 Cobol 程序的「千年虫」转换工具——就基于一个 ML 风格的类型推断引擎（Eidorff et al., 1999）。]

#bi[Type inference techniques have also been used in tools for alias analysis (O’Callahan and Jackson, 1997) and exception analysis (Leroy and Pessaux, 2000).][类型推断技术也被用于别名分析（O’Callahan and Jackson, 1997）与异常分析（Leroy and Pessaux, 2000）的工具中。]

#p2[In automated theorem proving, type systems—usually very powerful ones based on dependent types—are used to represent logical propositions and proofs.][在自动定理证明中，类型系统——通常是很强大的、基于依赖类型的系统——被用来表示逻辑命题与证明。]

#bi[Several popular proof assistants, including Nuprl (Constable et al., 1986), Lego (Luo and Pollack, 1992; Pollack, 1994), Coq (Barras et al., 1997), and Alf (Magnusson and Nordström, 1994), are based directly on type theory.][几个流行的证明助手，包括 Nuprl（Constable et al., 1986）、Lego（Luo and Pollack, 1992; Pollack, 1994）、Coq（Barras et al., 1997）与 Alf（Magnusson and Nordström, 1994），直接以类型论为基础。]

#bi[Constable (1998) and Pfenning (1999) discuss the history of these systems.][Constable（1998）与 Pfenning（1999）讨论了这些系统的历史。]

#p2[Interest in type systems is also on the increase in the database community, with the explosion of “web metadata” in the form of Document Type Definitions (XML 1998) and other kinds of schemas (such as the new XML-Schema standard [XS 2000]) for describing structured data in XML.][在数据库共同体中，对类型系统的兴趣也在上升，其背景是「Web 元数据」的爆炸式增长——以文档类型定义（XML 1998）以及其他各类模式（例如新的 XML-Schema 标准 [XS 2000]）的形式出现，用于描述 XML 中的结构化数据。]

#bi[New languages for querying and manipulating XML provide powerful static type systems based directly on these schema languages (Hosoya and Pierce, 2000; Hosoya, Vouillon, and Pierce, 2001; Hosoya and Pierce, 2001; Relax, 2000; Shields, 2001).][用于查询与操作 XML 的新语言提供了强大的静态类型系统，直接以这些模式语言为基础（Hosoya and Pierce, 2000; Hosoya, Vouillon, and Pierce, 2001; Hosoya and Pierce, 2001; Relax, 2000; Shields, 2001）。]

#p2[A quite different application of type systems appears in the field of computational linguistics, where typed lambda-calculi form the basis for formalisms such as categorial grammar (van Benthem, 1995; van Benthem and Meulen, 1997; Ranta, 1995; etc.).][类型系统的一个颇为不同的应用出现在计算语言学领域：在那里，类型化 λ 演算构成了范畴语法（categorial grammar；van Benthem, 1995; van Benthem and Meulen, 1997; Ranta, 1995; 等）等形式体系的基础。]

#sec("1.3", [Type Systems and Language Design], [类型系统与语言设计])

#p2[Retrofitting a type system onto a language not designed with typechecking in mind can be tricky; ideally, language design should go hand-in-hand with type system design.][把类型系统加装到一个并非为类型检查而设计的语言上，可能很棘手；理想情况下，语言设计应当与类型系统设计携手并进。]

#p2[One reason for this is that languages without type systems—even safe, dynamically checked languages—tend to offer features or encourage programming idioms that make typechecking difficult or infeasible.][原因之一在于：没有类型系统的语言——即便是安全的、动态检查的语言——往往提供某些特性，或鼓励某些编程惯用法，使得类型检查困难甚至不可行。]

#bi[Indeed, in typed languages the type system itself is often taken as the foundation of the design and the organizing principle in light of which every other aspect of the design is considered.][事实上，在有类型的语言中，类型系统本身常被视为设计的基础，以及据以审视设计其他各个方面的组织原则。]

#p2[Another factor is that the concrete syntax of typed languages tends to be more complicated than that of untyped languages, since type annotations must be taken into account.][另一个因素是：有类型语言的具体语法往往比无类型语言更复杂，因为必须把类型标注考虑进去。]

#bi[It is easier to do a good job of designing a clean and comprehensible syntax when all the issues can be addressed together.][当所有问题可以一并处理时，设计出干净且易理解的语法更容易做好。]

#p2[The assertion that types should be an integral part of a programming language is separate from the question of where the programmer must physically write down type annotations and where they can instead be inferred by the compiler.][「类型应当是程序设计语言不可分割的一部分」这一主张，与另一个问题无关：哪些地方的标注必须由程序员实际写出来，哪些地方可以由编译器推断。]

#bi[A well-designed statically typed language will never require huge amounts of type information to be explicitly and tediously maintained by the programmer.][设计良好的静态类型语言绝不会要求程序员显式而繁琐地维护大量类型信息。]

#bi[There is some disagreement, though, about how much explicit type information is too much.][不过，关于多少显式类型信息算太多，尚有分歧。]

#bi[The designers of languages in the ML family have worked hard to keep annotations to a bare minimum, using type inference methods to recover the necessary information.][ML 家族语言的设计者极力把标注保持在最低限度，用类型推断方法来恢复必要的信息。]

#bi[Languages in the C family, including Java, have chosen a somewhat more verbose style.][C 家族的语言（包括 Java）则选择了较为冗长的风格。]

#sec("1.4", [Capsule History], [简史])

#p2[In computer science, the earliest type systems were used to make very simple distinctions between integer and floating point representations of numbers (e.g., in Fortran).][在计算机科学中，最早的类型系统用于对数值的整数表示与浮点表示作非常简单的区分（例如在 Fortran 中）。]

#bi[In the late 1950s and early 1960s, this classification was extended to structured data (arrays of records, etc.) and higher-order functions.][20 世纪 50 年代末与 60 年代初，这种分类被推广到结构化数据（记录数组等）与高阶函数。]

#bi[In the 1970s, a number of even richer concepts (parametric polymorphism, abstract data types, module systems, and subtyping) were introduced, and type systems emerged as a field in its own right.][20 世纪 70 年代，引入了若干更丰富的概念（参数多态、抽象数据类型、模块系统与子类型化），类型系统也成为一个独立的研究领域。]

#bi[At the same time, computer scientists began to be aware of the connections between the type systems found in programming languages and those studied in mathematical logic, leading to a rich interplay that continues to the present.][与此同时，计算机科学家开始意识到程序设计语言中的类型系统与数理逻辑中所研究的类型系统之间的联系，由此产生了延续至今的丰富互动。]

#p2[Figure 1-1 presents a brief (and scandalously incomplete!) chronology of some high points in the history of type systems in computer science.][图 1-1 给出了计算机科学中类型系统历史上一些高峰的简要（而且简略得不像话！）年表。]

#bi[Related developments in logic are included, in italics, to show the importance of this field’s contributions.][其中以斜体收入了逻辑学中的相关进展，以显示该领域贡献的重要性。]

#bi[Citations in the right-hand column can be found in the bibliography.][右栏中的引文可在参考文献中找到。]

#fig("assets/fig/fig_p033_0.png", [Figure 1-1: Capsule history of types in computer science and logic], [图 1-1：计算机科学与逻辑学中类型的简史], 100)

#sec("1.5", [Related Reading], [相关阅读])

#p2[While this book attempts to be self contained, it is far from comprehensive; the area is too large, and can be approached from too many angles, to do it justice in one book.][本书力求自足，但远谈不上全面；这个领域太大，可以从太多角度切入，一本书无法尽善。]

#bi[This section lists a few other good entry points.][本节列出另外几个好的入口。]

#p2[Handbook articles by Cardelli (1996) and Mitchell (1990b) offer quick introductions to the area.][Cardelli（1996）与 Mitchell（1990b）的手册文章提供了对这一领域的快速入门。]

#bi[Barendregt’s article (1992) is for the more mathematically inclined.][Barendregt 的文章（1992）面向数学倾向更强的读者。]

#bi[Mitchell’s massive textbook on Foundations for Programming Languages (1996) covers basic lambda-calculus, a range of type systems, and many aspects of semantics.][Mitchell 那本厚重的教科书《Foundations for Programming Languages》（1996）涵盖了基本 λ 演算、一系列类型系统以及语义的许多方面。]

#bi[The focus is on semantic rather than implementation issues.][其重点在语义问题而非实现问题。]

#bi[Reynolds’s Theories of Programming Languages (1998b), a graduate-level survey of the theory of programming languages, includes beautiful expositions of polymorphism, subtyping, and intersection types.][Reynolds 的《Theories of Programming Languages》（1998b）是一本研究生层次的语言理论综述，其中对多态、子类型化与交类型有精彩的阐述。]

#bi[The Structure of Typed Programming Languages, by Schmidt (1994), develops core concepts of type systems in the context of language design, including several chapters on conventional imperative languages.][Schmidt（1994）的《The Structure of Typed Programming Languages》在语言设计的语境下展开类型系统的核心概念，其中有好几章讨论传统的命令式语言。]

#bi[Hindley’s monograph Basic Simple Type Theory (1997) is a wonderful compendium of results about the simply typed lambda-calculus and closely related systems.][Hindley 的专著《Basic Simple Type Theory》（1997）是关于简单类型 λ 演算及密切相关系统的出色成果汇编。]

#bi[Its coverage is deep rather than broad.][其覆盖是深而非广。]

#p2[Abadi and Cardelli’s A Theory of Objects (1996) develops much of the same material as the present book, de-emphasizing implementation aspects and concentrating instead on the application of these ideas in a foundation treatment of object-oriented programming.][Abadi 与 Cardelli 的《A Theory of Objects》（1996）展开了与本书大致相同的材料，但不那么强调实现方面，而把重点放在把这些思想应用于面向对象程序设计的基础性处理。]

#bi[Kim Bruce’s Foundations of Object-Oriented Languages: Types and Semantics (2002) covers similar ground.][Kim Bruce 的《Foundations of Object-Oriented Languages: Types and Semantics》（2002）覆盖了类似的范围。]

#bi[Introductory material on object-oriented type systems can also be found in Palsberg and Schwartzbach (1994) and Castagna (1997).][关于面向对象类型系统的入门材料，还可以在 Palsberg and Schwartzbach（1994）与 Castagna（1997）中找到。]

#p2[Semantic foundations for both untyped and typed languages are covered in depth in the textbooks of Gunter (1992), Winskel (1993), and Mitchell (1996).][Gunter（1992）、Winskel（1993）与 Mitchell（1996）的教科书深入讨论了无类型语言与有类型语言的语义基础。]

#bi[Operational semantics is also covered in detail by Hennessy (1990).][操作语义在 Hennessy（1990）中也有详细讨论。]

#bi[Foundations for the semantics of types in the mathematical framework of category theory can also be found in many sources, including the books by Jacobs (1999), Asperti and Longo (1991), and Crole (1994); a brief primer can be found in Basic Category Theory for Computer Scientists (Pierce, 1991a).][在范畴论这一数学框架下讨论类型语义基础的材料也有许多来源，包括 Jacobs（1999）、Asperti and Longo（1991）与 Crole（1994）的书；一份简短的入门可参见《Basic Category Theory for Computer Scientists》（Pierce, 1991a）。]

#p2[Girard, Lafont, and Taylor’s Proofs and Types (1989) treats logical aspects of type systems (the Curry-Howard correspondence, etc.).][Girard、Lafont 与 Taylor 的《Proofs and Types》（1989）讨论类型系统的逻辑方面（Curry–Howard 对应等）。]

#bi[It also includes a description of System F from its creator, and an appendix introducing linear logic.][书中还包含 System F 的创立者对它的描述，以及一个介绍线性逻辑的附录。]

#bi[Connections between types and logic are further explored in Pfenning’s Computation and Deduction (2001).][类型与逻辑之间的联系在 Pfenning 的《Computation and Deduction》（2001）中得到进一步探讨。]

#bi[Thompson’s Type Theory and Functional Programming (1991) and Turner’s Constructive Foundations for Functional Languages (1991) focus on connections between functional programming (in the “pure functional programming” sense of Haskell or Miranda) and constructive type theory, viewed from a logical perspective.][Thompson 的《Type Theory and Functional Programming》（1991）与 Turner 的《Constructive Foundations for Functional Languages》（1991）关注函数式程序设计（Haskell 或 Miranda 意义上的「纯函数式程序设计」）与构造类型论之间的联系，并从逻辑视角加以审视。]

#bi[A number of relevant topics from proof theory are developed in Goubault-Larrecq and Mackie’s Proof Theory and Automated Deduction (1997).][Goubault-Larrecq 与 Mackie 的《Proof Theory and Automated Deduction》（1997）展开了证明论中若干相关主题。]

#bi[The history of types in logic and philosophy is described in more detail in articles by Constable (1998), Wadler (2000), Huet (1990), and Pfenning (1999), in Laan’s doctoral thesis (1997), and in books by Grattan-Guinness (2001) and Sommaruga (2000).][类型在逻辑学与哲学中的历史，在 Constable（1998）、Wadler（2000）、Huet（1990）与 Pfenning（1999）的文章、Laan 的博士论文（1997），以及 Grattan-Guinness（2001）与 Sommaruga（2000）的书中，有更详细的叙述。]

#epigraph[It turns out that a fair amount of careful analysis is required to avoid false and embarrassing claims of type soundness for programming languages. As a consequence, the classification, description, and study of type systems has emerged as a formal discipline. — Luca Cardelli (1996)][事实证明，要避免对程序设计语言作出虚假而令人尴尬的类型可靠性断言，需要相当多的细致分析。因此，类型系统的分类、描述与研究已成为一门形式化的学科。—— Luca Cardelli（1996）]
