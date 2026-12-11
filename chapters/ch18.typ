#import "../template.typ": *

#chapter("18", [Case Study: Imperative Objects], [案例研究：命令式对象])

// Typst 0.13 把 leading 从 text 移到了 par；模板 #code 仍向 text 传入 leading，
// 这里提供一个版式完全相同的本地替代，保证本章可独立编译（template.typ 未改动）。
#let code(lines) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em), breakable: false,
  text(font: mono-font, size: 8.2pt, {
    set par(leading: 0.5em)
    lines.map(l => l).join(linebreak())
  }),
)

#bi[In this chapter we come to our first substantial programming example.][本章我们来到第一个有分量的程序设计实例。]

#bi[We will use most of the features we have defined—functions, records, general recursion, mutable references, and subtyping—to build up a collection of programming idioms supporting objects and classes similar to those found in object-oriented languages like Smalltalk and Java.][我们将动用此前已经定义的大部分特性——函数、记录、一般递归、可变引用与子类型化——逐步建立一套程序设计惯用法，用来支持对象与类，其形态类似于 Smalltalk 与 Java 这类面向对象语言中的对象与类。]

#bi[We will not introduce any new concrete syntax for objects or classes in this chapter: what we’re after here is to try to understand these rather complex language features by showing how to approximate their behavior using lower-level constructs.][本章不会为对象或类引入任何新的具体语法：我们在这里要做的是，通过展示如何用更低层的构造来近似这些特性的行为，从而理解这些相当复杂的语言特性。]

#p2[For most of the chapter, the approximation is actually quite accurate: we can obtain a satisfactory implementation of most features of objects and classes by regarding them as derived forms that are desugared into simple combinations of features we have already seen.][本章大部分内容中，这种近似实际上相当精确：只要把对象与类的大部分特性视为派生形式，把它们脱糖成我们已见过的那些特性的简单组合，就能得到令人满意的实现。]

#bi[When we get to virtual methods and self in §18.9, however, we will encounter some difficulties with evaluation order that make the desugaring a little unrealistic.][不过，到 §18.9 处理虚方法与自身（self）时，我们会遇到一些求值顺序上的困难，使这种脱糖显得不那么现实。]

#bi[A more satisfactory account of these features can be obtained by axiomatizing their syntax, operational semantics, and typing rules directly, as we do in Chapter 19.][若直接公理化这些特性的语法、操作语义与定型规则，就能得到更令人满意的处理——这正是第 19 章的做法。]

#sec("18.1", [What Is Object-Oriented Programming?], [什么是面向对象程序设计？])

#bi[Most arguments about “What is the essence of. . .?” do more to reveal the prejudices of the participants than to uncover any objective truth about the topic of discussion.][大多数关于「……的本质是什么？」的争论，与其说揭示了所讨论主题的客观真理，不如说暴露了参与者的偏见。]

#bi[Attempts to define the term “object-oriented” precisely are no exception.][试图精确定义「面向对象」一词的努力也不例外。]

#bi[Nonetheless, we can identify a few fundamental features that are found in most object-oriented languages and that, in concert, support a distinctive programming style with well-understood advantages and disadvantages.][尽管如此，我们仍能辨认出多数面向对象语言共有的几项基本特性；这些特性协同起来，支撑起一种独特的程序设计风格，其优缺点都已被充分理解。]

#bi[*1. Multiple representations.* Perhaps the most basic characteristic of the object-oriented style is that, when an operation is invoked on an object, the object itself determines what code gets executed.][*1. 多种表示。*面向对象风格也许最基本的特征是：当对某个对象调用一个操作时，由对象自身决定执行哪段代码。]

#bi[Two objects responding to the same set of operations (i.e., with the same interface) may use entirely different representations, as long as each carries with it an implementation of the operations that works with its particular representation.][两个响应同一组操作（即具有相同接口）的对象，可以采用完全不同的表示，只要各自携带一套适用于自身表示的操作实现即可。]

#bi[These implementations are called the object’s methods.][这些实现称为对象的方法。]

#bi[Invoking an operation on an object—called method invocation or, more colorfully, sending it a message—involves looking up the operation’s name at run time in a method table associated with the object, a process called dynamic dispatch.][对对象调用一个操作——称为方法调用，或者更形象地说，向它发送一条消息——需要在运行时到与该对象关联的方法表中查找该操作的名字，这个过程称为动态分派。]

#bi[By contrast, a conventional abstract data type (ADT) consists of a set of values plus a single implementation of the operations on these values. (This static definition of implementations has both advantages and disadvantages over objects; we explore these further in §24.2.)][相比之下，传统的抽象数据类型（ADT）由一组值加上这些值上的单一操作实现构成。（这种静态的实现定义相对于对象既有优点也有缺点；我们将在 §24.2 进一步探讨。）]

#bi[*2. Encapsulation.* The internal representation of an object is generally hidden from view outside of the object’s definition: only the object’s own methods can directly inspect or manipulate its fields.#footnote[In some object-oriented languages, such as Smalltalk, this encapsulation is mandatory—the internal fields of an object simply cannot be named outside of its definition. Other languages, such as Java and C++, allow fields to be marked either public or private. Conversely, all the methods of an object are publicly accessible in Smalltalk, while Java and C++ allow methods to be marked private, restricting their call sites to other methods in the same object. We will ignore such refinements here, but they have been considered in detail in the research literature (Pierce and Turner, 1993; Fisher and Mitchell, 1998; Fisher, 1996a; Fisher and Mitchell, 1996; Fisher, 1996b; Fisher and Reppy, 1999). #linebreak() #text(font: cjk-font)[在有些面向对象语言（如 Smalltalk）中，这种封装是强制的——对象的内部字段根本不能在定义之外被指名。另一些语言（如 Java 与 C++）允许把字段标记为 public 或 private。反过来，在 Smalltalk 中对象的所有方法都是公开可访问的，而 Java 与 C++ 允许把方法标记为 private，从而把调用点限制在同一对象的其他方法中。我们在此忽略这类细化，但研究文献中已详细考虑过它们（Pierce 与 Turner，1993；Fisher 与 Mitchell，1998；Fisher，1996a；Fisher 与 Mitchell，1996；Fisher，1996b；Fisher 与 Reppy，1999）。]]][
  *2. 封装。*对象的内部表示通常在对象定义之外不可见：只有对象自身的方法才能直接查看或操作它的字段。
]

#bi[This means that changes to the internal representation of an object can affect only a small, easily identifiable region of the program; this constraint greatly improves the readability and maintainability of large systems.][这意味着，改动对象的内部表示只会影响程序中一小块易于识别的区域；这一约束大大提升了大型系统的可读性与可维护性。]

#bi[Abstract data types offer a similar form of encapsulation, ensuring that the concrete representation of their values is visible only within a certain scope (e.g., a module, or an ADT definition), and that code outside of this scope can manipulate these values only by invoking operations defined within this privileged scope.#footnote[Although most object-oriented languages take encapsulation as an essential notion, there are several that do not. The multi-methods found in CLOS (Bobrow, DeMichiel, Gabriel, Keene, . . . #linebreak() #text(font: cjk-font)[尽管多数面向对象语言把封装视为本质概念，但也有几种语言并不如此。CLOS 中的多方法（multi-methods）（Bobrow、DeMichiel、Gabriel、Keene，……）……]]][抽象数据类型提供了类似形式的封装：它确保其值的具体表示只在某个特定作用域（例如一个模块，或一个 ADT 定义）内可见，而该作用域之外的代码只能通过调用在这个特权作用域内定义的操作来操作这些值。]

#bi[*3. Subtyping.* The type of an object—its interface—is just the set of names and types of its operations.][*3. 子类型化。*对象的类型——即它的接口——就是其各操作的名字与类型所构成的集合。]

#bi[The object’s internal representation does not appear in its type, since it does not affect the set of things that we can directly do with the object.][对象的内部表示不出现在它的类型中，因为它并不影响我们能用该对象直接做的事情的集合。]

#bi[Object interfaces fit naturally into the subtype relation.][对象接口自然地契合子类型关系。]

#bi[If an object satisfies an interface $I$, then it clearly also satisfies any interface $J$ that lists fewer operations than $I$, since any context that expects a $J$-object can invoke only $J$-operations on it and so providing an $I$-object should always be safe. (Thus, object subtyping is similar to record subtyping. Indeed, for the model of objects developed in this chapter, they will be the same thing.)][若一个对象满足接口 $I$，那么它显然也满足任何列出的操作比 $I$ 更少的接口 $J$：任何期望 $J$ 对象的上下文只能对它调用 $J$ 的操作，因此提供一个 $I$ 对象总是安全的。（于是，对象子类型化类似于记录子类型化。事实上，对于本章建立的对象模型，二者将是同一回事。）]

#bi[The ability to ignore parts of an object’s interface allows us to write a single piece of code that manipulates many different sorts of objects in a uniform way, demanding only a certain common set of operations.][能够忽略对象接口的某些部分，使我们能写出一段代码，以统一的方式操作许多不同种类的对象，只要求它们具备某一组共同的操作。]

#bi[*4. Inheritance.* Objects that share parts of their interfaces will also often share some behaviors, and we would like to implement these common behaviors just once.][*4. 继承。*接口有部分相同的对象，往往也共享某些行为，而我们希望这些共同行为只实现一次。]

#bi[Most object-oriented languages achieve this reuse of behaviors via structures called classes—templates from which objects can be instantiated—and a mechanism of subclassing that allows new classes to be derived from old ones by adding implementations for new methods and, when necessary, selectively overriding implementations of old methods. (Instead of classes, some object-oriented languages use a mechanism called delegation, which combines the features of objects and classes.)][多数面向对象语言通过称为类的结构——可据以实例化出对象的模板——以及子类化机制来实现这种行为复用：新类可由旧类派生，办法是添加新方法的实现，并在需要时选择性地覆盖旧方法的实现。（有些面向对象语言不用类，而用一种称为委托的机制，它把对象与类的特性结合在一起。）]

#bi[*5. Open recursion.* Another handy feature offered by most languages with objects and classes is the ability for one method body to invoke another method of the same object via a special variable called self or, in some languages, this.][*5. 开放递归。*多数带对象与类的语言还提供一项便利特性：一个方法体可以通过一个称为自身（self）的特殊变量（在某些语言中称为 this）调用同一对象的另一个方法。]

#bi[The special behavior of self is that it is late-bound, allowing a method defined in one class to invoke another method that is defined later, in some subclass of the first.][自身的特殊行为在于它是晚绑定的，这使得在一个类中定义的方法能够调用稍后在该类的某个子类中定义的另一方法。]

#bi[The remaining sections of this chapter develop these features in succession, beginning with very simple “stand-alone” objects and then considering increasingly powerful forms of classes.][本章余下的各节将依次展开这些特性，从非常简单的「独立」对象开始，然后考虑功能越来越强大的各种类形式。]

#bi[Later chapters examine different accounts of objects and classes.][后续章节将考察对对象与类的不同处理方式。]

#bi[Chapter 19 presents a direct treatment (not an encoding) of objects and classes in the style of Java.][第 19 章给出一种 Java 风格的、对对象与类的直接处理（而不是编码）。]

#bi[Chapter 27 returns to the encoding developed in the present chapter, improving the run-time efficiency of class construction using bounded quantification.][第 27 章回到本章发展的编码，利用有界量化改进类构造的运行时效率。]

#bi[Chapter 32 develops a more ambitious version of the encoding that works in a purely functional setting.][第 32 章发展该编码的一个更宏大的版本，它可在纯函数式环境中工作。]

#sec("18.2", [Objects], [对象])

#bi[In its simplest form, an object is just a data structure encapsulating some internal state and offering access to this state to clients via a collection of methods.][在最简单的形式下，对象就是一个数据结构：它封装某些内部状态，并通过一组方法向客户提供对该状态的访问。]

#bi[The internal state is typically organized as a number of mutable instance variables (or fields) that are shared among the methods and inaccessible to the rest of the program.][内部状态通常组织为若干可变的实例变量（或字段），它们在各个方法之间共享，而程序其余部分无法访问。]

#p2[Our running example throughout the chapter will be objects representing simple counters.][本章自始至终使用的例子是表示简单计数器的对象。]

#bi[Each counter object holds a single number and provides two methods (i.e., responds to two messages)—get, which causes it to return its current value; and inc, which increments the value.][每个计数器对象保存一个数，并提供两个方法（即响应两条消息）——$"get"$，使它返回当前值；以及 $"inc"$，它把该值加一。]

#p2[A straightforward way of obtaining this behavior using the features we have discussed in previous chapters is to use a reference cell for the object’s internal state and a record of functions for the methods.][用前几章讨论过的特性获得这种行为的直接办法是：用一个引用单元存放对象的内部状态，用一个函数记录存放方法。]

#bi[A counter object whose current state is 1 looks like this:][当前状态为 1 的计数器对象如下所示：]

#code((
  "c = let x = ref 1 in",
  "    {get = λ_:Unit. !x,",
  "     inc = λ_:Unit. x:=succ(!x)};",
  "  ▶ c : {get:Unit→Nat, inc:Unit→Unit}",
))

#bi[The method bodies are both written as functions with trivial parameters (written $"_"$ because we don’t need to refer to them in the bodies).][两个方法体都写成带平凡参数的函数（参数写作 $"_"$，因为方法体中不需要引用它）。]

#bi[The abstractions block evaluation of the method bodies when the object is created, allowing the bodies to be evaluated repeatedly, later, by applying them over and over to the unit argument.][这些抽象在创建对象时阻止方法体求值，使得方法体稍后可以反复应用，每次应用于 $"unit"$ 参数时求值。]

#bi[Also, note how the state of this object is shared among the methods and inaccessible to the rest of the program: the encapsulation of the state arises directly from the lexical scope of the variable x.][还要注意，该对象的状态如何在各方法之间共享、而对程序其余部分不可访问：状态的封装直接来自变量 $x$ 的词法作用域。]

#p2[To invoke a method of the object c, we just extract a field of the record and apply it to an appropriate argument.][要调用对象 $c$ 的方法，我们只需取出记录的一个字段，并将它应用于适当的参数。]

#bi[For example:][例如：]

#code((
  "c.inc unit;",
  "  ▶ unit : Unit",
  "c.get unit;",
  "  ▶ 2 : Nat",
  "(c.inc unit; c.inc unit; c.get unit);",
  "  ▶ 4 : Nat",
))

#bi[The fact that the inc method returns unit allows us to use the $";"$-notation (§11.3) for sequences of increments.][$"inc"$ 方法返回 $"unit"$ 这一事实，使我们能对一连串增量使用 $";"$ 记法（§11.3）。]

#bi[We could equivalently have written the last line above as:][上面最后一行也可以等价地写成：]

#code((
  "let _ = c.inc unit in let _ = c.inc unit in c.get unit;",
))

#p2[Since we may want to create and manipulate many counters, it is convenient to introduce an abbreviation for their type:][由于我们可能想创建并操作许多计数器，为其类型引入一个缩写会很方便：]

#code((
  "Counter = {get:Unit→Nat, inc:Unit→Unit};",
))

#p2[Our attention in this chapter is focused on how objects are built, rather than on how they are used in organizing larger programs.][本章的关注点在于对象是如何构造出来的，而不是如何用它们来组织更大的程序。]

#bi[However, we do want to see at least one function that uses objects, so that we can verify that it works on objects with different internal representations.][不过，我们确实希望至少看到一个使用对象的函数，以便验证它能用于内部表示不同的对象。]

#bi[Here is a trivial one—a function that takes a counter object and invokes its inc method three times:][下面是一个简单的例子——一个接受计数器对象并调用其 $"inc"$ 方法三次的函数：]

#code((
  "inc3 = λc:Counter. (c.inc unit; c.inc unit; c.inc unit);",
  "  ▶ inc3 : Counter → Unit",
  "(inc3 c; c.get unit);",
  "  ▶ 7 : Nat",
))

#sec("18.3", [Object Generators], [对象生成器])

#bi[We have seen how to build individual counter objects, one at a time.][我们已经看到如何一次一个地构造单个计数器对象。]

#bi[It is equally easy to write a counter generator—a function that creates and returns a new counter every time it is called.][编写一个计数器生成器同样容易——那是一个每次被调用时都创建并返回一个新计数器的函数。]

#code((
  "newCounter =",
  "  λ_:Unit. let x = ref 1 in",
  "  {get = λ_:Unit. !x,",
  "   inc = λ_:Unit. x:=succ(!x)};",
  "  ▶ newCounter : Unit → Counter",
))

#sec("18.4", [Subtyping], [子类型化])

#bi[One of the reasons for the popularity of object-oriented programming styles is that they permit objects of many shapes to be manipulated by the same client code.][面向对象程序设计风格流行的原因之一，是它允许同一段客户代码操作多种形态的对象。]

#bi[For example, suppose that, in addition to the Counter objects defined above, we also create some objects with an additional method that allows them to be reset to their initial state (say, 1) at any time.][例如，假设除上面定义的 Counter 对象外，我们还创建一些对象，它们多出一个方法，可以随时把它们重置到初始状态（比如 1）。]

#code((
  "ResetCounter = {get:Unit→Nat, inc:Unit→Unit, reset:Unit→Unit};",
  "newResetCounter =",
  "  λ_:Unit. let x = ref 1 in",
  "  {get = λ_:Unit. !x,",
  "   inc = λ_:Unit. x:=succ(!x),",
  "   reset = λ_:Unit. x:=1};",
  "  ▶ newResetCounter : Unit → ResetCounter",
))

#p2[Since ResetCounter has all the fields of Counter (plus one more), the record subtyping rule tells us that ResetCounter <: Counter.][由于 $"ResetCounter"$ 具有 $"Counter"$ 的全部字段（还多一个），记录子类型化规则告诉我们 $"ResetCounter" <: "Counter"$。]

#bi[This means that client functions like inc3 that take counters as arguments can also safely be used with reset counters:][这意味着，像 $"inc3"$ 这样以计数器为实参的客户函数，也能安全地用于可重置计数器：]

#code((
  "rc = newResetCounter unit;",
  "  ▶ rc : ResetCounter",
  "(inc3 rc; rc.reset unit; inc3 rc; rc.get unit);",
  "  ▶ 4 : Nat",
))

#sec("18.5", [Grouping Instance Variables], [把实例变量归为一组])

#bi[So far, the states of our objects have consisted of just a single reference cell.][到目前为止，我们对象的状态只由一个引用单元构成。]

#bi[Obviously, more interesting objects will often have several instance variables.][显然，更有意思的对象常常会有多个实例变量。]

#bi[In the sections that follow, it will be useful to be able to manipulate all of these instance variables as a single unit.][在接下来的几节中，能把所有这些实例变量作为单一单位来操作会很有用。]

#bi[To allow for this, let’s change the internal representation of our counters to be a record of reference cells, and refer to instance variables in method bodies by projecting fields from this record.][为此，让我们把计数器的内部表示改为由引用单元构成的记录，并在方法体中通过投射该记录的字段来引用实例变量。]

#code((
  "c = let r = {x=ref 1} in",
  "    {get = λ_:Unit. !(r.x),",
  "     inc = λ_:Unit. r.x:=succ(!(r.x))};",
  "  ▶ c : Counter",
))

#bi[The type of this record of instance variables is called the representation type of the object.][这个实例变量记录的类型称为对象的表示类型。]

#code((
  "CounterRep = {x: Ref Nat};",
))

#sec("18.6", [Simple Classes], [简单类])

#bi[The definitions of newCounter and newResetCounter are identical except for the reset method in the latter.][$"newCounter"$ 与 $"newResetCounter"$ 的定义除后者的 $"reset"$ 方法外完全相同。]

#bi[Of course, both of these definitions are so short anyway that this makes little difference, but if we imagine them stretching over many pages, as can easily happen in practice, it is clear that we would prefer to have some means for describing the common functionality in one place.][当然，这两个定义本身都很短，所以区别不大；但若设想它们绵延许多页——实践中很容易如此——显然我们会希望有某种手段，把共同功能集中在一处描述。]

#bi[The mechanism by which this is achieved in most object-oriented languages is called classes.][多数面向对象语言中实现这一点所用的机制称为类。]

#p2[The class mechanisms in real-world object-oriented languages tend to be complex and loaded with features—self, super, visibility annotations, static fields and methods, inner classes, friend classes, annotations such as final and Serializable, etc., etc.][现实世界的面向对象语言中的类机制往往复杂且功能繁多——自身、$"super"$、可见性标注、静态字段与方法、内部类、友元类、诸如 $"final"$ 与 $"Serializable"$ 之类的注解，等等，等等。]

#bi[We’ll ignore most of these here and focus our attention on the most basic aspects of classes: code reuse via inheritance, and the late binding of self.][这里我们将忽略其中大部分，而把注意力集中在类最基本的方面：通过继承实现代码复用，以及自身的晚绑定。]

#bi[For the moment, let’s consider just the former.][目前，我们只考虑前者。]

#p2[In its most primitive form, a class is simply a data structure holding a collection of methods that can either be instantiated to yield a fresh object or extended to yield another class.][在最原始的形式下，类就是一个数据结构，持有一组方法；它可以被实例化以产生一个新对象，也可以被扩展以产生另一个类。]

#p2[Why can’t we just reuse the methods from some counter object to build a reset counter?][为什么我们不能直接复用某个计数器对象的方法来构造可重置计数器呢？]

#bi[Simply because, in any particular counter object, the method bodies contain references to some particular record of instance variables.][原因很简单：在任何特定的计数器对象中，方法体都引用了某个特定的实例变量记录。]

#bi[Clearly, if we want to be able to reuse the same code with a different record of instance variables, what we need to do is to abstract the methods with respect to the instance variables.][显然，若想让同一段代码能用于不同的实例变量记录，我们需要做的是让方法相对于实例变量抽象。]

#bi[This amounts to breaking our newCounter function above into two pieces, one that defines the method bodies with respect to an arbitrary record of instance variables,][这相当于把上面的 $"newCounter"$ 函数拆成两部分：一部分针对任意的实例变量记录来定义方法体，]

#code((
  "counterClass =",
  "  λr:CounterRep.",
  "  {get = λ_:Unit. !(r.x),",
  "   inc = λ_:Unit. r.x:=succ(!(r.x))};",
  "  ▶ counterClass : CounterRep → Counter",
))

#bi[and one that allocates a record of instance variables and supplies it to the method bodies to create an object:][另一部分分配一个实例变量记录，并把它提供给方法体以创建对象：]

#code((
  "newCounter =",
  "  λ_:Unit. let r = {x=ref 1} in",
  "  counterClass r;",
  "  ▶ newCounter : Unit → Counter",
))

#p2[The method bodies from counterClass can be reused to define new classes, called subclasses.][$"counterClass"$ 中的方法体可以被复用来定义新的类，称为子类。]

#bi[For example, we can define a class of reset counters:][例如，我们可以定义可重置计数器的一个类：]

#code((
  "resetCounterClass =",
  "  λr:CounterRep.",
  "  let super = counterClass r in",
  "  {get = super.get,",
  "   inc = super.inc,",
  "   reset = λ_:Unit. r.x:=1};",
  "  ▶ resetCounterClass : CounterRep → ResetCounter",
))

#bi[Like counterClass, this function takes a record of instance variables and returns an object.][与 $"counterClass"$ 一样，该函数接受一个实例变量记录并返回一个对象。]

#bi[Internally, it works by first using counterClass to create a counter object with the same record of instance variables r; this “parent object” is bound to the variable super.][在内部，它首先用 $"counterClass"$ 以同一个实例变量记录 $r$ 创建计数器对象；这个「父对象」被绑定到变量 $"super"$。]

#bi[It then builds a new object by copying the get and inc fields from super and supplying a new function as the value for the reset field.][然后它从 $"super"$ 复制 $"get"$ 与 $"inc"$ 字段，并为 $"reset"$ 字段提供一个新函数作为值，从而构造出新对象。]

#bi[Since super was built on r, all three methods share the same instance variables.][由于 $"super"$ 建立在 $r$ 之上，三个方法共享同一组实例变量。]

#p2[To build a reset counter object, we again just allocate memory for its instance variables and call resetCounterClass, where the real work happens.][要构造一个可重置计数器对象，我们同样只需为其实例变量分配内存，然后调用 $"resetCounterClass"$——真正的工作都在那里发生。]

#code((
  "newResetCounter =",
  "  λ_:Unit. let r = {x=ref 1} in resetCounterClass r;",
  "  ▶ newResetCounter : Unit → ResetCounter",
))

#bi[#text(weight: "bold")[Exercise 18.6.1 [Recommended, ««]]: Write a subclass of resetCounterClass with an additional method dec that subtracts one from the current value stored in the counter. Use the fullref checker to test your new class. #h(1fr) □][
  #text(weight: "bold")[练习 18.6.1［推荐，««］]：为 $"resetCounterClass"$ 写一个子类，添加一个方法 $"dec"$，把计数器中存储的当前值减一。用 fullref 检查器测试你的新类。#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 18.6.2 [«« 3]]: The explicit copying of most of the superclass fields into the record of subclass methods is notationally rather clumsy—it avoids explicitly re-entering the code of superclass methods in subclasses, but it still involves a lot of typing. If we were going to develop larger object-oriented programs in this style, we would soon wish for a more compact notation like “#raw("super with {reset = λ_:Unit. r.x:=1}"),” meaning “a record just like super but with a field reset containing the function #raw("λ_:Unit. r.x:=1").” Write out syntax, operational semantics, and typing rules for this construct. #h(1fr) □][
  #text(weight: "bold")[练习 18.6.2［«« 3］]：把超类的大多数字段显式复制到子类的方法记录中，在记号上相当笨拙——它避免了在子类中显式重写超类方法的代码，但仍要打很多字。如果我们打算用这种风格开发更大的面向对象程序，很快就会希望有一种更紧凑的记号，比如 #raw("super with {reset = λ_:Unit. r.x:=1}")，意思是「一个与 super 一样、但字段 reset 含有函数 #raw("λ_:Unit. r.x:=1") 的记录」。请为这一构造写出语法、操作语义与定型规则。#h(1fr) □
]

#p2[We should emphasize that these classes are values, not types.][应当强调，这些类是值，而不是类型。]

#bi[Also we can, if we like, create many classes that generate objects of exactly the same type.][另外，只要我们愿意，可以创建许多生成完全相同类型对象的类。]

#bi[In mainstream object-oriented languages like C++ and Java, classes have a more complex status—they are used both as compile-time types and as run-time data structures.][在 C++ 与 Java 这类主流面向对象语言中，类具有更复杂的地位——它们既被用作编译期类型，又被用作运行期数据结构。]

#bi[This point is discussed further in §19.3.][这一点将在 §19.3 进一步讨论。]

#sec("18.7", [Adding Instance Variables], [添加实例变量])

#bi[It happens that our counter and reset counter objects use exactly the same internal representation.][恰好我们的计数器与可重置计数器对象使用完全相同的内部表示。]

#bi[However, in general a subclass may need to extend not only the methods but also the instance variables of the superclass from which it is derived.][然而一般来说，子类可能不仅需要扩展方法，还需要扩展它所派生自的超类的实例变量。]

#bi[For example, suppose we want to define a class of “backup counters” whose reset method resets their state to whatever value it has when we last called the method backup, instead of resetting it to a constant value:][例如，假设我们要定义一类「备份计数器」，其 $"reset"$ 方法把状态重置为上次调用 $"backup"$ 方法时所具有的值，而不是重置为一个常量：]

#code((
  "BackupCounter = {get:Unit→Nat, inc:Unit→Unit,",
  "                 reset:Unit→Unit, backup: Unit→Unit};",
))

#bi[To implement backup counters, we need an extra instance variable to store the backed-up value of the state.][要实现备份计数器，我们需要一个额外的实例变量来存储状态的备份值。]

#code((
  "BackupCounterRep = {x: Ref Nat, b: Ref Nat};",
))

#p2[Just as we derived resetCounterClass from counterClass by copying the get and inc methods and adding reset, we derive backupCounterClass from resetCounterClass by copying get and inc and providing reset and backup.][正如我们通过复制 $"get"$ 与 $"inc"$ 方法并添加 $"reset"$，从 $"counterClass"$ 派生出 $"resetCounterClass"$，我们通过复制 $"get"$ 与 $"inc"$ 并提供 $"reset"$ 与 $"backup"$，从 $"resetCounterClass"$ 派生出 $"backupCounterClass"$。]

#code((
  "backupCounterClass =",
  "  λr:BackupCounterRep.",
  "  let super = resetCounterClass r in",
  "  {get = super.get,",
  "   inc = super.inc,",
  "   reset = λ_:Unit. r.x:=!(r.b),",
  "   backup = λ_:Unit. r.b:=!(r.x)};",
  "  ▶ backupCounterClass : BackupCounterRep → BackupCounter",
))

#bi[Two things are interesting about this definition.][这个定义有两点值得注意。]

#bi[First, although the parent object super includes a method reset, we chose to write a fresh implementation because we wanted a different behavior.][第一，尽管父对象 $"super"$ 已包含方法 $"reset"$，我们还是选择写一个全新的实现，因为我们想要不同的行为。]

#bi[The new class overrides the reset method of the superclass.][新类覆盖了超类的 $"reset"$ 方法。]

#bi[Second, subtyping is used in an essential way here in typing the expression that builds super: resetCounterClass expects an argument of type CounterRep, which is a supertype of the actual type, BackupCounterRep, of the argument r.][第二，在对构造 $"super"$ 的表达式进行定型时，子类型化在这里起到了本质作用：$"resetCounterClass"$ 期望一个类型为 $"CounterRep"$ 的实参，而它是实参 $r$ 的实际类型 $"BackupCounterRep"$ 的超类型。]

#bi[In other words, we are actually providing the parent object with a larger record of instance variables than its methods require.][换句话说，我们实际上是在向父对象提供比其方法所需更大的实例变量记录。]

#bi[#text(weight: "bold")[Exercise 18.7.1 [Recommended, ««]]: Define a subclass of backupCounterClass with two new methods, reset2 and backup2, controlling a second “backup register.” This register should be completely separate from the one added by backupCounterClass: calling reset should restore the counter to its value at the time of the last call to backup (as it does now) and calling reset2 should restore the counter to its value at the time of the last call to backup2. Use the fullref checker to test your class. #h(1fr) □][
  #text(weight: "bold")[练习 18.7.1［推荐，««］]：为 $"backupCounterClass"$ 定义一个子类，添加两个新方法 $"reset2"$ 与 $"backup2"$，控制第二个「备份寄存器」。这个寄存器应当与 $"backupCounterClass"$ 添加的那个完全独立：调用 $"reset"$ 应把计数器恢复到上次调用 $"backup"$ 时的值（如它现在所为），而调用 $"reset2"$ 应把计数器恢复到上次调用 $"backup2"$ 时的值。用 fullref 检查器测试你的类。#h(1fr) □
]

#sec("18.8", [Calling Superclass Methods], [调用超类方法])

#bi[The variable super has been used to copy functionality from superclasses into new subclasses.][此前我们用变量 $"super"$ 把功能从超类复制到新的子类中。]

#bi[We can also use super in the bodies of method definitions to extend the superclass’s behavior with something extra.][我们也可以在方法定义体中使用 $"super"$，在超类行为之上追加某些额外内容。]

#bi[Suppose, for instance, that we want a variant of our backupCounter class in which every call to the inc method is automatically preceded by a call to backup.][例如，假设我们想要 $"backupCounter"$ 类的一个变体，其中每次调用 $"inc"$ 方法之前都自动先调用一次 $"backup"$。]

#bi[(Goodness knows why such a class would be useful—it’s just an example.)][（天知道这样的类有什么用——这只是一个例子。）]

#code((
  "funnyBackupCounterClass =",
  "  λr:BackupCounterRep.",
  "  let super = backupCounterClass r in",
  "  {get = super.get,",
  "   inc = λ_:Unit. (super.backup unit; super.inc unit),",
  "   reset = super.reset,",
  "   backup = super.backup};",
  "  ▶ funnyBackupCounterClass : BackupCounterRep → BackupCounter",
))

#bi[Note how the calls to super.inc and super.backup in the new definition of inc avoid repeating the superclass’s code for inc or backup here.][注意，$"inc"$ 的新定义中对 $"super"."inc"$ 与 $"super"."backup"$ 的调用，避免了在此重复超类中 $"inc"$ 或 $"backup"$ 的代码。]

#bi[In larger examples, the savings of duplicated functionality in such situations can be substantial.][在更大的例子中，这类场合下省去的重复功能可能相当可观。]

#sec("18.9", [Classes with Self], [带自身的类])

#bi[Our final extension is allowing the methods of classes to refer to each other via self.][我们最后一项扩展，是允许类的方法通过自身相互引用。]

#bi[To motivate this extension, suppose that we want to implement a class of counters with a set method that can be used from the outside to set the current count to a particular number.][为说明这项扩展的动机，假设我们想实现一类计数器，带有一个 $"set"$ 方法，可从外部把当前计数值设为某个特定的数。]

#code((
  "SetCounter = {get:Unit→Nat, set:Nat→Unit, inc:Unit→Unit};",
))

#bi[Moreover, suppose that we want the inc method in terms of set and get, rather than directly reading and assigning the instance variable x.][此外，假设我们希望 $"inc"$ 方法基于 $"set"$ 与 $"get"$ 来实现，而不是直接读取并赋值实例变量 $x$。]

#bi[(Imagine a much larger example in which the definitions of set and get each take many pages.)][（设想一个大得多的例子，其中 $"set"$ 与 $"get"$ 的定义各占许多页。）]

#bi[Since get, set, and inc are all defined in the same class, what we are asking for is essentially to make the methods of this class mutually recursive.][由于 $"get"$、$"set"$ 与 $"inc"$ 都定义在同一个类中，我们所要求的本质上是让这个类的方法相互递归。]

#p2[We saw how to build mutually recursive records of functions using the fix operator in §11.11.][我们在 §11.11 看到如何用 $"fix"$ 算子构造相互递归的函数记录。]

#bi[We simply abstract the record of methods on a parameter that is itself a record of functions (which we call self), and then use the fix operator to “tie the knot,” arranging that the very record we are constructing is the one passed as self.][我们只需让方法记录相对于一个本身是函数记录的参数（我们称之为自身）抽象，然后用 $"fix"$ 算子「系紧绳结」，安排正在构造的那个记录正是作为自身传入的记录。]

#code((
  "setCounterClass =",
  "  λr:CounterRep.",
  "  fix",
  "    (λself: SetCounter.",
  "     {get = λ_:Unit. !(r.x),",
  "      set = λi:Nat. r.x:=i,",
  "      inc = λ_:Unit. self.set (succ (self.get unit))});",
  "  ▶ setCounterClass : CounterRep → SetCounter",
))

#bi[This class has no parent class, so there is no need for a super variable.][这个类没有父类，因此不需要 $"super"$ 变量。]

#bi[Instead, the body of the inc method invokes get and then set from the record of methods passed to it as self.][取而代之，$"inc"$ 方法体从作为自身传入的方法记录中调用 $"get"$，然后调用 $"set"$。]

#bi[This use of fix is entirely internal to setCounterClass.][这里对 $"fix"$ 的使用完全内在于 $"setCounterClass"$。]

#bi[We then create set-counters in exactly the same way as usual.][随后我们以通常完全相同的方式创建可设置计数器。]

#code((
  "newSetCounter =",
  "  λ_:Unit. let r = {x=ref 1} in",
  "  setCounterClass r;",
  "  ▶ newSetCounter : Unit → SetCounter",
))

#sec("18.10", [Open Recursion through Self], [通过自身的开放递归])

#bi[Most object-oriented languages actually support a more general form of recursive call between methods, known as open recursion, or late-binding of self.][多数面向对象语言实际上支持一种更一般的方法间递归调用形式，称为开放递归，或自身的晚绑定。]

#bi[We can achieve this more general behavior by removing the use of fix from the class definition,][我们可以把 $"fix"$ 的使用从类定义中移出，从而获得这种更一般的行为：]

#code((
  "setCounterClass =",
  "  λr:CounterRep.",
  "  λself: SetCounter.",
  "  {get = λ_:Unit. !(r.x),",
  "   set = λi:Nat. r.x:=i,",
  "   inc = λ_:Unit. self.set (succ(self.get unit))};",
  "  ▶ setCounterClass : CounterRep → SetCounter → SetCounter",
))

#bi[and instead placing it in the object creation function.][而把它放到对象创建函数中。]

#code((
  "newSetCounter =",
  "  λ_:Unit. let r = {x=ref 1} in",
  "  fix (setCounterClass r);",
  "  ▶ newSetCounter : Unit → SetCounter",
))

#bi[Notice that moving the use of fix changes the type of setCounterClass: instead of being abstracted just on a record of instance variables, it is also abstracted on a “self-object”; both are supplied at instantiation time.][注意，移动 $"fix"$ 的使用改变了 $"setCounterClass"$ 的类型：它不再只相对于实例变量记录抽象，还相对于一个「自身对象」抽象；两者都在实例化时提供。]

#p2[The reason why open recursion through self is interesting is that it allows the methods of a superclass to call the methods of a subclass, even though the subclass does not exist when the superclass is being defined.][通过自身实现开放递归之所以有意思，是因为它允许超类的方法调用子类的方法，即使该子类在超类定义时还不存在。]

#bi[In effect, we have changed the interpretation of self so that, instead of “the methods of this class,” it provides access to “the methods of the class from which the current object was instantiated [which may be a subclass of this one].”][实际上，我们改变了自身的解释：它不再表示「这个类的方法」，而是提供对「当前对象被实例化时所用的那个类的方法〔它可能是本类的一个子类〕」的访问。]

#p2[For example, suppose we want to build a subclass of our set-counters that keeps track of how many times the set method has been called.][例如，假设要构造可设置计数器的一个子类，它记录 $"set"$ 方法被调用了多少次。]

#bi[The interface of this class includes one extra operation for extracting the access count,][这个类的接口多出一个用于取出访问计数的操作，]

#code((
  "InstrCounter = {get:Unit→Nat, set:Nat→Unit,",
  "                inc:Unit→Unit, accesses:Unit→Nat};",
))

#bi[and the representation includes an instance variable for the access count:][而表示中多出一个用于访问计数的实例变量：]

#code((
  "InstrCounterRep = {x: Ref Nat, a: Ref Nat};",
))

#bi[In the definition of the instrumented counter class, the inc and get methods are copied from the setCounterClass that we defined above.][在插桩计数器类的定义中，$"inc"$ 与 $"get"$ 方法复制自上面定义的 $"setCounterClass"$。]

#bi[The accesses method is written out in the ordinary way.][$"accesses"$ 方法按通常方式写出。]

#bi[In the set method, we first increment the access count and then use super to invoke the superclass’s set.][在 $"set"$ 方法中，我们先增加访问计数，然后用 $"super"$ 调用超类的 $"set"$。]

#code((
  "instrCounterClass =",
  "  λr:InstrCounterRep.",
  "  λself: InstrCounter.",
  "  let super = setCounterClass r self in",
  "  {get = super.get,",
  "   set = λi:Nat. (r.a:=succ(!(r.a)); super.set i),",
  "   inc = super.inc,",
  "   accesses = λ_:Unit. !(r.a)};",
  "  ▶ instrCounterClass : InstrCounterRep →",
  "      InstrCounter → InstrCounter",
))

#bi[Because of the open recursion through self, the call to set from the body of inc will result in the instance variable a being incremented, even though the incrementing behavior of set is defined in the subclass and the definition of inc appears in the superclass.][由于通过自身的开放递归，从 $"inc"$ 方法体中对 $"set"$ 的调用会导致实例变量 $a$ 被增加，尽管 $"set"$ 的增加行为定义在子类中，而 $"inc"$ 的定义出现在超类中。]

#sec("18.11", [Open Recursion and Evaluation Order], [开放递归与求值顺序])

#bi[There is one problem with our definition of instrCounterClass—we cannot use it to build instances!][我们对 $"instrCounterClass"$ 的定义有一个问题——无法用它构造实例！]

#bi[If we write newInstrCounter in the usual way][如果我们按通常方式写出 $"newInstrCounter"$]

#code((
  "newInstrCounter =",
  "  λ_:Unit. let r = {x=ref 1, a=ref 0} in",
  "  fix (instrCounterClass r);",
  "  ▶ newInstrCounter : Unit → InstrCounter",
))

#bi[and then attempt to create an instrumented counter by applying it to unit,][然后试图把它应用于 $"unit"$ 来创建一个插桩计数器，]

#code((
  "ic = newInstrCounter unit;",
))

#bi[the evaluator will diverge.][求值器将会发散。]

#bi[To see how this happens, consider the sequence of evaluation steps that ensue when we start from this term.][为看清这是如何发生的，考虑从该项开始所发生的一系列求值步骤。]

#bi[*1.* We first apply newInstrCounter to unit, yielding][*1.* 我们首先把 $"newInstrCounter"$ 应用于 $"unit"$，得到]

#code((
  "let r = {x=ref 1, a=ref 0} in fix (instrCounterClass r)",
))

#bi[*2.* We next allocate two ref cells, package them into a record—let’s call it #raw("<ivars>")—and substitute #raw("<ivars>") for r in the rest.][*2.* 接着我们分配两个 `ref` 单元，把它们打包成一个记录——记作 #raw("<ivars>")——并在其余部分中用 #raw("<ivars>") 替换 $r$。]

#code((
  "fix (instrCounterClass <ivars>)",
))

#bi[*3.* We pass #raw("<ivars>") to instrCounterClass. Since instrCounterClass begins with two lambda-abstractions, we immediately get back a function that is waiting for self,][*3.* 我们把 #raw("<ivars>") 传给 $"instrCounterClass"$。由于 $"instrCounterClass"$ 以两个 lambda 抽象开头，我们立刻得到一个等待自身的函数，]

#code((
  "fix (λself:InstrCounter.",
  "     let super = setCounterClass <ivars> self in <imethods>)",
))

#bi[where #raw("<imethods>") is the record of instrumented-counter methods. Let’s call this function #raw("<f>") and write the current state #raw("(fix <f>)").][其中 #raw("<imethods>") 是插桩计数器方法的记录。我们把这个函数记作 #raw("<f>")，并把当前状态写作 #raw("(fix <f>)")。]

#bi[*4.* We apply the evaluation rule for fix (E-Fix in Figure 11-12, page 144), which “unfolds” fix #raw("<f>") by substituting #raw("(fix <f>)") for self in the body of #raw("<f>"), yielding][*4.* 我们应用 $"fix"$ 的求值规则（图 11-12 中的 E-Fix，第 144 页），它把 $"fix"$ #raw("<f>")「展开」，即在 #raw("<f>") 的函数体中以 #raw("(fix <f>)") 替换自身，得到]

#code((
  "let super = setCounterClass <ivars> (fix <f>) in <imethods>",
))

#bi[*5.* We now reduce the application of setCounterClass to #raw("<ivars>"), yielding:][*5.* 现在归约 $"setCounterClass"$ 对 #raw("<ivars>") 的应用，得到：]

#code((
  "let super = (λself:SetCounter. <smethods>) (fix <f>)",
  "in <imethods>",
))

#bi[where #raw("<smethods>") is the record of set-counter methods.][其中 #raw("<smethods>") 是可设置计数器方法的记录。]

#bi[*6.* By the evaluation rules for applications, we cannot reduce the application of #raw("(λself:SetCounter. <smethods>)") to #raw("(fix <f>)") until the latter has been reduced to a value.][*6.* 根据应用的求值规则，在后一个表达式归约为值之前，我们不能归约 #raw("(λself:SetCounter. <smethods>)") 对 #raw("(fix <f>)") 的应用。]

#bi[So the next step of evaluation again unfolds fix #raw("<f>"), yielding:][于是下一步求值再次展开 $"fix"$ #raw("<f>")，得到：]

#code((
  "let super = (λself:SetCounter. <smethods>)",
  "  (let super = setCounterClass <ivars> (fix <f>)",
  "   in <imethods>)",
  "in <imethods>",
))

#bi[*7.* Since the argument to the outer lambda-abstraction is still not a value, we must continue to work on evaluating the inner one.][*7.* 由于外层 lambda 抽象的实参仍不是值，我们必须继续求值内层的那一个。]

#bi[We perform the application of setCounterClass to #raw("<ivars>"), yielding][我们执行 $"setCounterClass"$ 对 #raw("<ivars>") 的应用，得到]

#code((
  "let super = (λself:SetCounter. <smethods>)",
  "  (let super = (λself:SetCounter. <smethods>)",
  "        (fix <f>)",
  "   in <imethods>)",
  "in <imethods>",
))

#bi[*8.* Now we have created an inner application similar in form to the outer one.][*8.* 现在我们造出了一个形式上与外层应用相似的内层应用。]

#bi[Just as before, this inner application cannot be reduced until its argument, fix #raw("<f>"), has been fully evaluated.][和之前一样，这个内层应用要等它的实参 $"fix"$ #raw("<f>") 完全求值后才能归约。]

#bi[So our next step is again to unfold fix #raw("<f>"), yielding a yet more deeply nested expression of the same form as in step 6.][于是下一步又展开 $"fix"$ #raw("<f>")，得到与第 6 步形式相同但嵌套更深的表达式。]

#bi[It should be clear at this point that we are never going to get around to evaluating the outer application.][至此应当清楚，我们永远也腾不出手去求值外层应用。]

#bi[Intuitively, the problem here is that the argument to the fix operator is using its own argument, self, too early.][直观上，问题在于 $"fix"$ 算子的实参过早地使用了它自己的实参，即自身。]

#bi[The operational semantics of fix is defined with the expectation that, when we apply fix to some function $lambda x . t$, the body $t$ should refer to $x$ only in “protected” positions, such as the bodies of inner lambda-abstractions.][$"fix"$ 的操作语义在定义时假定：当我们把 $"fix"$ 应用于某个函数 $lambda x . t$ 时，函数体 $t$ 只应在「受保护的」位置引用 $x$，例如内层 lambda 抽象的函数体中。]

#bi[For example, we defined iseven on page 143 by applying fix to a function of the form $lambda "ie" . lambda x . dots$, where the recursive reference to ie in the body was protected by the abstraction on x.][例如，我们在第 143 页用 $"fix"$ 应用于形如 $lambda "ie" . lambda x . dots$ 的函数来定义 $"iseven"$，其中函数体里对 $"ie"$ 的递归引用被对 $x$ 的抽象所保护。]

#bi[By contrast, the definition of instrCounterClass tries to use self right away in calculating the value of super.][相比之下，$"instrCounterClass"$ 的定义在计算 $"super"$ 的值时就立即使用了自身。]

#bi[At this point, we can proceed in several ways:][此时，我们有几种做法：]

#bi[• We can protect the reference to self in instrCounterClass to prevent it from being evaluated too early, for example by inserting dummy lambda-abstractions. We develop this solution below.][• 我们可以保护 $"instrCounterClass"$ 中对自身的引用，防止它过早求值，例如插入哑 lambda 抽象。我们在下面发展这一方案。]

#bi[We will see that it is not completely satisfactory, but it is straightforward to describe and understand using the mechanisms we have already seen.][我们将看到它并不完全令人满意，但用我们已经见过的机制来描述和理解它是直截了当的。]

#bi[We will also find it useful later, when we consider purely functional object encodings in Chapter 32.][稍后在第 32 章考虑纯函数式对象编码时，我们也会发现它很有用。]

#bi[• We can look for different ways of using low-level language features to model the semantics of classes.][• 我们可以寻找使用低层语言特性来建模类语义的其他方式。]

#bi[For example, instead of using fix to build the method table of a class, we could build it more explicitly using references.][例如，与其用 $"fix"$ 构造类的方法表，我们可以用引用更显式地构造它。]

#bi[We develop this idea in §18.12 and further refine it in Chapter 27.][我们在 §18.12 发展这一想法，并在第 27 章进一步提炼。]

#bi[• We can forget about encoding objects and classes in terms of lambda-abstraction, records, and fix, and instead take them as language primitives, with their own evaluation (and typing) rules.][• 我们可以干脆放弃用 lambda 抽象、记录与 $"fix"$ 来编码对象与类，转而把它们当作语言原语，并赋予自己的求值（与定型）规则。]

#bi[Then we can simply choose evaluation rules that match our intentions about how objects and classes should behave, rather than trying to work around the problems with the given rules for application and fix.][这样我们就能直接选择符合我们对对象与类应有行为之意图的求值规则，而不必设法绕过现有应用规则与 $"fix"$ 规则中的问题。]

#bi[This approach will be developed in Chapter 19.][这一路线将在第 19 章展开。]

#p2[Using dummy lambda-abstractions to control evaluation order is a well-known trick in the functional programming community.][用哑 lambda 抽象来控制求值顺序，是函数式程序设计界一个众所周知的技巧。]

#bi[The idea is that an arbitrary expression t can be turned into a function $lambda _ : "Unit" . t$, called a thunk.][其思想是：任意表达式 $t$ 都能转变成一个函数 $lambda _ : "Unit" . t$，称为 thunk。]

#bi[This “thunked form” of t is a syntactic value; all the computation involved in evaluating t is postponed until the thunk is applied to unit.][$t$ 的这种「thunk 化形式」是一个语法值；求值 $t$ 所涉及的全部计算都被推迟到该 thunk 应用于 $"unit"$ 之时。]

#bi[This gives us a way to pass t around in unevaluated form and, later, ask for its result.][这给了我们一种办法，把 $t$ 以未求值的形式四处传递，稍后再索取它的结果。]

#p2[What we want to do at the moment is to delay the evaluation of self.][眼下我们想做的是延迟自身的求值。]

#bi[We can do this by changing its type from an object (e.g. SetCounter) to an object thunk (Unit→SetCounter).][我们可以把它的类型从对象（例如 $"SetCounter"$）改为对象 thunk（$"Unit" -> "SetCounter"$）。]

#bi[This involves (1) changing the type of the self parameter to the class, (2) adding a dummy abstraction before we construct the result object, and (3) changing every occurrence of self in the method bodies to (self unit).][这包括：（1）改变类中自身参数的类型；（2）在构造结果对象之前加一个哑抽象；（3）把方法体中每一处 $"self"$ 都改为 $("self" "unit")$。]

#code((
  "setCounterClass =",
  "  λr:CounterRep.",
  "  λself: Unit→SetCounter.",
  "  λ_:Unit.",
  "  {get = λ_:Unit. !(r.x),",
  "   set = λi:Nat. r.x:=i,",
  "   inc = λ_:Unit. (self unit).set(succ((self unit).get unit))};",
  "  ▶ setCounterClass : CounterRep →",
  "      (Unit→SetCounter) → Unit → SetCounter",
))

#bi[Since we do not want the type of newSetCounter to change (it should still return an object), we also need to modify its definition slightly so that it passes a unit argument to the thunk that results when we form the fixed point of setCounterClass.][由于我们不希望 $"newSetCounter"$ 的类型改变（它仍应返回一个对象），还需要稍作修改，使它向构造 $"setCounterClass"$ 不动点所得的那个 thunk 传入一个 $"unit"$ 实参。]

#code((
  "newSetCounter =",
  "  λ_:Unit. let r = {x=ref 1} in",
  "  fix (setCounterClass r) unit;",
  "  ▶ newSetCounter : Unit → SetCounter",
))

#bi[Similar changes are needed in the definition of instrCounterClass.][$"instrCounterClass"$ 的定义也需要类似的改动。]

#bi[Note that none of these modifications actually require any thinking: once we have changed the type of self, every other change is dictated by the typing rules.][注意，这些修改实际上都不需要动脑筋：一旦改变了自身的类型，其余每一处改动都由定型规则决定。]

#code((
  "instrCounterClass =",
  "  λr:InstrCounterRep.",
  "  λself: Unit→InstrCounter.",
  "  λ_:Unit.",
  "  let super = setCounterClass r self unit in",
  "  {get = super.get,",
  "   set = λi:Nat. (r.a:=succ(!(r.a)); super.set i),",
  "   inc = super.inc,",
  "   accesses = λ_:Unit. !(r.a)};",
  "  ▶ instrCounterClass : InstrCounterRep →",
  "      (Unit→InstrCounter) → Unit → InstrCounter",
))

#bi[Finally, we change newInstrCounter so that it supplies a dummy argument to the thunk constructed by fix.][最后，我们修改 $"newInstrCounter"$，使它向 $"fix"$ 构造出的 thunk 提供一个哑实参。]

#code((
  "newInstrCounter =",
  "  λ_:Unit. let r = {x=ref 1, a=ref 0} in",
  "  fix (instrCounterClass r) unit;",
  "  ▶ newInstrCounter : Unit → InstrCounter",
))

#bi[We can now use newInstrCounter to actually build an object.][现在我们可以用 $"newInstrCounter"$ 真正构造一个对象了。]

#code((
  "ic = newInstrCounter unit;",
  "  ▶ ic : InstrCounter",
))

#bi[Recall that this was the step that diverged before we added thunks.][回忆一下，在加入 thunk 之前，正是这一步发散了。]

#p2[The following tests demonstrate how the accesses method counts calls to both set and inc, as we intended.][下面的测试表明，$"accesses"$ 方法如我们所愿地统计了对 $"set"$ 与 $"inc"$ 两者的调用。]

#code((
  "ic.set 5; ic.accesses unit;",
  "  ▶ 1 : Nat",
  "ic.accesses unit;",
  "  ▶ 2 : Nat",
  "ic.inc unit; ic.get unit;",
  "  ▶ 6 : Nat",
))

#bi[#text(weight: "bold")[Exercise 18.11.1 [Recommended, «««]]: Use the fullref checker to implement the following extensions to the classes above: 1. Rewrite instrCounterClass so that it also counts calls to get. 2. Extend your modified instrCounterClass with a subclass that adds a reset method, as in §18.4. 3. Add another subclass that also supports backups, as in §18.7. #h(1fr) □][
  #text(weight: "bold")[练习 18.11.1［推荐，«««］]：用 fullref 检查器为上面的类实现以下扩展：1. 重写 $"instrCounterClass"$，使它也统计对 $"get"$ 的调用。2. 用子类扩展你修改过的 $"instrCounterClass"$，如 §18.4 那样添加一个 $"reset"$ 方法。3. 再添加一个也支持备份的子类，如 §18.7 那样。#h(1fr) □
]

#sec("18.12", [A More Efficient Implementation], [一种更高效的实现])

#bi[The tests above demonstrate that our implementation of classes matches the “open recursion” behavior of method calls through self in languages like Smalltalk, C++, and Java.][上面的测试表明，我们的类实现与 Smalltalk、C++ 和 Java 等语言中通过自身进行方法调用的「开放递归」行为相符。]

#bi[However, we should note that the implementation is not entirely satisfactory from the point of view of efficiency.][然而应当注意，从效率角度看，这个实现并不完全令人满意。]

#bi[All the thunks we have inserted to make the fix calculation converge have the effect of postponing the calculation of the method tables of classes.][我们为使 $"fix"$ 计算收敛而插入的所有 thunk，都起到了推迟计算类的方法表的作用。]

#bi[In particular, note that all the calls to self inside method bodies have become (self unit)—that is, the methods of self are being recalculated on the fly every time we make a recursive call to one of them!][特别要注意，方法体内所有对自身的调用都变成了 $("self" "unit")$——也就是说，每当我们对其中一个方法发起递归调用时，自身的方法都在被即时重新计算！]

#p2[We can avoid all this recalculation by using reference cells instead of fixed points to “tie the knot” in the class hierarchy when we build objects.][在构造对象时，我们可以用引用单元代替不动点来「系紧绳结」，从而避免所有这些重算。]

#bi[Instead of abstracting classes on a record of methods called self that will be constructed later using fix, we abstract on a reference to a record of methods, and allocate this record first.][我们不再让类相对于一个稍后用 $"fix"$ 构造、称为自身的方法记录抽象，而是相对于一个指向方法记录的引用抽象，并先分配这个记录。]

#bi[That is, we instantiate a class by first allocating a heap cell for its methods (initialized with a dummy value), then constructing the real methods (passing them a pointer to this heap cell, which they can use to make recursive calls), and finally back-patching the cell to contain the real methods.][也就是说，实例化一个类时，我们先为其方法分配一个堆单元（用哑值初始化），再构造真正的方法（把它们指向该堆单元的指针传进去，供其发起递归调用），最后回填该单元，使其包含真正的方法。]

#bi[For example, here is setCounterClass again.][例如，下面是重写的 $"setCounterClass"$。]

#code((
  "setCounterClass =",
  "  λr:CounterRep. λself: Ref SetCounter.",
  "  {get = λ_:Unit. !(r.x),",
  "   set = λi:Nat. r.x:=i,",
  "   inc = λ_:Unit. (!self).set (succ ((!self).get unit))};",
  "  ▶ setCounterClass : CounterRep → (Ref SetCounter) → SetCounter",
))

#bi[The self parameter is a pointer to the cell that contains the methods of the current object.][自身参数是一个指针，指向包含当前对象方法的单元。]

#bi[When setCounterClass is called, this cell is initialized with a dummy value:][调用 $"setCounterClass"$ 时，该单元用哑值初始化：]

#code((
  "dummySetCounter =",
  "  {get = λ_:Unit. 0,",
  "   set = λi:Nat. unit,",
  "   inc = λ_:Unit. unit};",
  "  ▶ dummySetCounter : SetCounter",
  "newSetCounter =",
  "  λ_:Unit.",
  "  let r = {x=ref 1} in",
  "  let cAux = ref dummySetCounter in",
  "  (cAux := (setCounterClass r cAux); !cAux);",
  "  ▶ newSetCounter : Unit → SetCounter",
))

#bi[However, since all of the dereference operations (!self) are protected by lambda-abstractions, the cell will not actually be dereferenced until after it has been back-patched by newSetCounter.][不过，由于所有解引用操作 $(!"self")$ 都受到 lambda 抽象的保护，该单元实际上要等到 $"newSetCounter"$ 回填之后才会被解引用。]

#p2[To support building subclasses of setCounterClass, we need to make one further refinement in its type.][为支持构造 $"setCounterClass"$ 的子类，我们需要对其类型作进一步的细化。]

#bi[Each class expects its self parameter to have the same type as the record of methods that it constructs.][每个类都期望其自身参数具有与它所构造的方法记录相同的类型。]

#bi[That is, if we define a subclass of instrumented counters, then the self parameter of this class will be a pointer to a record of instrumented counter methods.][也就是说，若我们定义插桩计数器的一个子类，则该类的自身参数将是指向插桩计数器方法记录的指针。]

#bi[But, as we saw in §15.5, the types Ref SetCounter and Ref InstrCounter are incompatible—it is unsound to promote the latter to the former.][但正如我们在 §15.5 所见，类型 $"Ref" "SetCounter"$ 与 $"Ref" "InstrCounter"$ 不相容——把后者提升为前者是不安全的。]

#bi[This will lead to trouble (i.e., a parameter type mismatch) when we try to create super in the definition of instrCounterClass.][当我们在 $"instrCounterClass"$ 的定义中创建 $"super"$ 时，这会导致麻烦（即参数类型不匹配）。]

#code((
  "instrCounterClass =",
  "  λr:InstrCounterRep. λself: Ref InstrCounter.",
  "  let super = setCounterClass r self in",
  "  {get = super.get,",
  "   set = λi:Nat. (r.a:=succ(!(r.a)); super.set i),",
  "   inc = super.inc,",
  "   accesses = λ_:Unit. !(r.a)};",
  "  ▶ Error: parameter type mismatch",
))

#p2[The way out of this difficulty is to replace the Ref constructor in the type of self by Source—i.e., to pass to the class just the capability to read from the method pointer, not the capability to write to it (which it does not need anyway).][摆脱这一困难的办法，是把自身类型中的 $"Ref"$ 构造子换成 $"Source"$——也就是说，只向类传递从方法指针读取的能力，而不传递写入它的能力（反正它也不需要写入）。]

#bi[As we saw in §15.5, Source permits covariant subtyping—i.e., we have Source InstrCounter <: Source SetCounter—so the creation of super in instrCounterClass becomes well typed.][正如 §15.5 所见，$"Source"$ 允许协变子类型化——即我们有 $"Source" "InstrCounter" <: "Source" "SetCounter"$——于是在 $"instrCounterClass"$ 中创建 $"super"$ 就变成良类型的了。]

#code((
  "setCounterClass =",
  "  λr:CounterRep. λself: Source SetCounter.",
  "  {get = λ_:Unit. !(r.x),",
  "   set = λi:Nat. r.x:=i,",
  "   inc = λ_:Unit. (!self).set (succ ((!self).get unit))};",
  "  ▶ setCounterClass : CounterRep → (Source SetCounter) → SetCounter",
  "instrCounterClass =",
  "  λr:InstrCounterRep. λself: Source InstrCounter.",
  "  let super = setCounterClass r self in",
  "  {get = super.get,",
  "   set = λi:Nat. (r.a:=succ(!(r.a)); super.set i),",
  "   inc = super.inc,",
  "   accesses = λ_:Unit. !(r.a)};",
  "  ▶ instrCounterClass : InstrCounterRep →",
  "      (Source InstrCounter) → InstrCounter",
))

#p2[To build an instrumented counter object, we first define a dummy collection of instrumented counter methods, as before, to serve as the initial value of the self pointer.][要构造一个插桩计数器对象，我们首先像之前那样定义一个哑的插桩计数器方法集合，作为自身指针的初值。]

#code((
  "dummyInstrCounter =",
  "  {get = λ_:Unit. 0,",
  "   set = λi:Nat. unit,",
  "   inc = λ_:Unit. unit,",
  "   accesses = λ_:Unit. 0};",
  "  ▶ dummyInstrCounter : InstrCounter",
))

#bi[We then create an object by allocating heap space for the instance variables and methods, calling instrCounterClass to construct the actual methods, and back-patching the reference cell.][然后我们为实例变量与方法分配堆空间，调用 $"instrCounterClass"$ 构造真正的方法，并回填该引用单元，从而创建一个对象。]

#code((
  "newInstrCounter =",
  "  λ_:Unit.",
  "  let r = {x=ref 1, a=ref 0} in",
  "  let cAux = ref dummyInstrCounter in",
  "  (cAux := (instrCounterClass r cAux); !cAux);",
  "  ▶ newInstrCounter : Unit → InstrCounter",
))

#bi[The code for constructing the method table (in instrCounterClass and counterClass) is now called once per object creation, rather than once per method invocation.][构造方法表的代码（在 $"instrCounterClass"$ 与 $"counterClass"$ 中）现在每次创建对象只调用一次，而不是每次方法调用一次。]

#bi[This achieves what we set out to do, but it is still not quite as efficient as we might wish: after all the method table that we construct for each instrumented counter object is always exactly the same, so it would seem we should be able to compute this method table just once, when the class is defined, and never again.][这实现了我们的初衷，但仍不如我们希望的那样高效：毕竟我们为每个插桩计数器对象构造的方法表总是完全相同的，所以看起来我们应当能在定义类时只计算一次该方法表，此后不再计算。]

#bi[We will see in Chapter 27 how this can be accomplished using the bounded quantification introduced in Chapter 26.][我们将在第 27 章看到，如何利用第 26 章引入的有界量化做到这一点。]

#sec("18.13", [Recap], [回顾])

#bi[The first section of this chapter listed several characteristic features of the object-oriented programming style.][本章第一节列出了面向对象程序设计风格的若干特征。]

#bi[Let us recall these features and briefly discuss how they relate to the examples developed in the chapter.][让我们回顾这些特征，并简要讨论它们与本章所发展示例的关系。]

#bi[*1. Multiple representations.* All of the objects that we have seen in this chapter are counters—i.e., they belong to the type Counter.][*1. 多种表示。*本章见到的所有对象都是计数器——即它们都属于类型 $"Counter"$。]

#bi[But their representations vary widely, from single reference cells in §18.2 to records containing several references in §18.9.][但它们的表示差别很大，从 §18.2 的单个引用单元，到 §18.9 的含多个引用的记录。]

#bi[Each object is a record of functions, providing implementations of the Counter methods (and perhaps others) appropriate to its own internal representation.][每个对象都是一个函数记录，提供适合自身内部表示的 $"Counter"$ 方法（也许还有其他方法）的实现。]

#bi[*2. Encapsulation.* The fact that the instance variables of an object are accessible only from its methods follows directly from the way we build objects, building the methods by passing the record of instance variables to a constructor function.][*2. 封装。*对象的实例变量只能从其方法访问，这一事实直接来自我们构造对象的方式：把实例变量记录传给构造函数来构造方法。]

#bi[It is obvious that the instance variables can be named only from inside the methods.][显然，实例变量只能从方法内部被指名。]

#bi[*3. Subtyping.* In this setting, subtyping between object types is just ordinary subtyping between types of records of functions.][*3. 子类型化。*在这种设定下，对象类型之间的子类型化就是函数记录类型之间的普通子类型化。]

#bi[*4. Inheritance.* We modeled inheritance by copying implementations of methods from an existing superclass to a newly defined subclass.][*4. 继承。*我们通过把方法的实现从已有超类复制到新定义的子类来建模继承。]

#bi[There were a few interesting technicalities here: strictly speaking, both the superclass and the new subclass are functions from instance variables to records of methods.][这里有几处有意思的技术细节：严格说来，超类与新子类都是从实例变量到方法记录的函数。]

#bi[The subclass waits for its instance variables, then instantiates the superclass with the instance variables it is given, forming a record of superclass methods operating on the same variables.][子类等待自己的实例变量，然后用所得到的实例变量实例化超类，形成一个作用于同一组变量的超类方法记录。]

#bi[*5. Open recursion.* The open recursion provided by self (or this) in real-world object-oriented languages is modeled here by abstracting classes not only on instance variables but also on a self parameter, which can be used in methods to refer to other methods of the same object.][*5. 开放递归。*现实面向对象语言中由自身（或 this）提供的开放递归，在这里通过让类不仅相对于实例变量抽象、还相对于一个自身参数抽象来建模；方法中可以用这个参数引用同一对象的其他方法。]

#bi[This parameter is resolved at object-creation time by using fix to “tie the knot.”][这个参数在对象创建时通过用 $"fix"$「系紧绳结」来消解。]

#bi[#text(weight: "bold")[Exercise 18.13.1 [«««]]: Another feature of objects that is useful for some purposes is a notion of object identity—an operation sameObject that yields true if its two arguments evaluate to the very same object, and false if they evaluate to objects that were created at different times (by different calls to new functions). How might the model of objects in this chapter be extended to support object identity? #h(1fr) □][
  #text(weight: "bold")[练习 18.13.1［«««］]：对象的另一项对某些用途很有用的特性是对象同一性（object identity）的概念——一个操作 $"sameObject"$，若它的两个实参求值到同一个对象则产生 $"true"$，若它们求值到在不同时刻（由对 $"new"$ 函数的不同调用）创建的对象则产生 $"false"$。本章的对象模型可以如何扩展以支持对象同一性？#h(1fr) □
]

#sec("18.14", [Notes], [注记])

#bi[Object encodings are a staple source of examples and problems for the programming languages research community.][对象编码是程序设计语言研究界取之不尽的例子与问题来源。]

#bi[An early encoding was given by Reynolds (1978); general interest in the area was sparked by an article by Cardelli (1984).][Reynolds（1978）给出了一个早期编码；该领域的普遍兴趣由 Cardelli（1984）的一篇文章引发。]

#bi[The understanding of self in terms of fixed points was developed by Cook (1989), Cook and Palsberg (1989), Kamin (1988), and Reddy (1988); relations between these models were explored by Kamin and Reddy (1994) and Bruce (1991).][用不动点理解自身的工作由 Cook（1989）、Cook 与 Palsberg（1989）、Kamin（1988）以及 Reddy（1988）发展；这些模型之间的关系由 Kamin 与 Reddy（1994）和 Bruce（1991）探讨。]

#p2[A number of important early papers in the area are collected in Gunter and Mitchell (1994).][该领域若干重要的早期论文收录于 Gunter 与 Mitchell（1994）。]

#bi[Later developments are surveyed by Bruce, Cardelli, and Pierce (1999) and by Abadi and Cardelli (1996).][后来的发展由 Bruce、Cardelli 与 Pierce（1999）以及 Abadi 与 Cardelli（1996）综述。]

#bi[Bruce (2002) gives an up-to-date picture of progress in the area.][Bruce（2002）给出了该领域进展的最新图景。]

#bi[Alternative foundational approaches to objects and their type systems can be found in Palsberg and Schwartzbach (1994) and Castagna (1997).][关于对象及其类型系统的其他基础性处理，可见 Palsberg 与 Schwartzbach（1994）以及 Castagna（1997）。]

#bi[Some additional historical notes can be found at the end of Chapter 32.][更多历史注记可在第 32 章末尾找到。]

#epigraph[Inheritance is highly overrated. —Grady Booch][继承被高度高估了。——Grady Booch]
