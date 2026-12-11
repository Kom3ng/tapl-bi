#import "../template.typ": *

#chapter("32", [Case Study: Purely Functional Objects], [案例研究：纯函数式对象])

#bi[Our final case study continues the development of the existential object model.][我们的最后一个案例研究继续发展存在类型对象模型。]

#bi[This model was introduced briefly in §24.2, which showed how existential packages could be regarded as simple objects, and compared the properties of this style of abstraction with the use of existentials to implement more conventional abstract data types.][这一模型在 §24.2 已简要介绍过：那里说明了存在类型包如何可以被看作简单对象，并把这种抽象风格的特性与用存在类型实现更常规的抽象数据类型作了比较。]

#bi[In this chapter, we use the tools developed in the past few chapters (type operators and higher-order subtyping, plus one new feature, polymorphic update, that we introduce in §32.7) to extend these simple existential objects to a set of idioms offering the flexibility of full-blown object-oriented programming, including classes and inheritance.][本章我们利用前几章发展的工具（类型算子与高阶子类型化，再加上一个新特性——我们将在 §32.7 引入的多态更新），把这些简单的存在类型对象扩展为一组惯用法，使其具备成熟面向对象程序设计的灵活性，包括类与继承。]

#sec("32.1", [Simple Objects], [简单对象])

#bi[Let us begin by recalling, from §24.2, the type of purely functional $"Counter"$ objects:][我们先回忆 §24.2 中纯函数式 $"Counter"$ 对象的类型：]

#code("Counter = {∃X, {state:X, methods:{get:X→Nat,inc:X→X}}};")

#bi[The elements of this type are packages with a hidden state type $X$, a state of type $X$, and a record of methods of type ${"get": X -> "Nat", "inc": X -> X}$.][该类型的元素是这样的包：它带有一个隐藏的状态类型 $X$、一个类型为 $X$ 的状态，以及一个类型为 ${"get": X -> "Nat", "inc": X -> X}$ 的方法记录。]

#p2[For the first few sections of this chapter, we will use the type ${x: "Nat"}$ as the representation type of all our objects.][在本章前几节中，我们将用类型 ${x: "Nat"}$ 作为所有对象的表示类型。]

#bi[(In §32.8 we will see how to define objects with multiple instance variables, as well as classes that add new instance variables.)][（在 §32.8 中我们将看到如何定义带多个实例变量的对象，以及添加新实例变量的类。）]

#bi[We will consistently use the abbreviation $"CounterR"$ when we are talking about the internal state type.][在谈到内部状态类型时，我们将一律使用缩写 $"CounterR"$。]

#code("CounterR = {x:Nat};")

#p2[A counter object is an element of the type $"Counter"$, defined according to the rule for existential introduction ($"T-Pack"$ in Figure 24-1).][计数器对象是类型 $"Counter"$ 的元素，按存在类型引入规则（图 24-1 中的 $"T-Pack"$）定义。]

#code("c = {*CounterR,
     {state = {x=5},
      methods = {get = λr:CounterR. r.x,
                 inc = λr:CounterR. {x=succ(r.x)}}}} as Counter;
  ▶ c : Counter")

#p2[Invoking the methods of a $"Counter"$ involves unpacking it, selecting the appropriate field from its methods, and applying it to the state,][调用 $"Counter"$ 的方法，需要先解包该对象，从其方法记录中选取相应的字段，并把它应用于状态，]

#code("sendget = λc:Counter.
  let {X,body} = c in
  body.methods.get(body.state);
  ▶ sendget : Counter → Nat")

#bi[and finally (in the case of $"inc"$, which must return a new object, not just a bare number) repackaging the result into a new object with the same representation type and methods as the original.][最后（对 $"inc"$ 而言，它必须返回一个新对象，而不只是一个光秃秃的数）把结果重新打包成一个新对象，其表示类型与方法都与原对象相同。]

#code("sendinc = λc:Counter.
  let {X,body} = c in
  {*X,
   {state = body.methods.inc(body.state),
    methods = body.methods}} as Counter;
  ▶ sendinc : Counter → Counter")

#bi[These basic functions can be used to build up more complex terms that manipulate $"Counter"$ objects.][利用这些基本函数，可以构造出操作 $"Counter"$ 对象的更复杂的项。]

#code("addthree = λc:Counter. sendinc (sendinc (sendinc c));
  ▶ addthree : Counter → Counter")

#sec("32.2", [Subtyping], [子类型化])

#bi[A pleasant feature of this existential encoding of objects is that the subtype inclusions that we expect between object types follow directly from the subtyping rules for existentials and records.][这种对象的存在类型编码有一个令人愉快的性质：我们所期望的对象类型之间的子类型包含关系，直接来自存在类型与记录的子类型化规则。]

#bi[To check this, recall (from 26-3) the subtyping rule for existential types.][为验证这一点，回忆（来自 26-3）存在类型的子类型化规则。]

#rule-box(
  label: "S-Some",
  premises: ([$Gamma, X <: U tack S_2 <: T_2$],),
  conclusion: ([$Gamma tack {exists X <: U, S_2} <: {exists X <: U, T_2}$],),
)

#bi[This rule tells us immediately that if we define an object type with more methods than $"Counter"$, e.g.,][这条规则立刻告诉我们：若我们定义一个方法比 $"Counter"$ 更多的对象类型，例如]

#code("ResetCounter =
  {∃X, {state:X, methods:{get: X→Nat, inc:X→X, reset:X→X}}};")

#bi[then it will be a subtype of $"Counter"$, i.e., $"ResetCounter" <: "Counter"$.][那么它将是 $"Counter"$ 的子类型，即 $"ResetCounter" <: "Counter"$。]

#bi[This means that, if we define a reset counter object,][这意味着，若我们定义一个可重置计数器对象，]

#code("rc = {*CounterR,
      {state = {x=0},
       methods = {get = λr:CounterR. r.x,
                  inc = λr:CounterR. {x=succ(r.x)},
                  reset = λr:CounterR. {x=0}}}} as ResetCounter;
  ▶ rc : ResetCounter")

#bi[we can use subsumption to pass this object to functions defined on $"Counter"$, such $"sendget"$, $"sendinc"$, and $"addthree"$:][我们就可以用包含规则把这个对象传给定义在 $"Counter"$ 上的函数，如 $"sendget"$、$"sendinc"$ 与 $"addthree"$：]

#code("rc3 = addthree rc;
  ▶ rc3 : Counter")

#bi[Notice, though, that we lose type information when we do this: the type of $"rc3"$ here is just $"Counter"$, not $"ResetCounter"$.][不过要注意，这样做会丢失类型信息：这里 $"rc3"$ 的类型只是 $"Counter"$，而不是 $"ResetCounter"$。]

#sec("32.3", [Bounded Quantification], [有界量化])

#bi[Of course, it was precisely this sort of information loss due to subsumption that motivated the introduction of bounded quantification in Chapter 26.][当然，正是这种由包含规则造成的信息丢失，促使第 26 章引入了有界量化。]

#bi[However, bounded quantification by itself is not quite enough—to be useful in addressing the problem at hand, it needs to be enriched with some additional mechanism.][然而，仅有有界量化还不够——要能用来解决手头的问题，它还需要补充某种额外的机制。]

#p2[To see why, observe that the obvious refinement of the type of $"sendinc"$ using bounded quantification is $forall C <: "Counter" . C -> C$.][要看清原因，注意用有界量化对 $"sendinc"$ 的类型作显而易见的精化，会得到 $forall C <: "Counter" . C -> C$。]

#bi[If we had a $"sendinc"$ of this type, then we could write $"addthree"$ as][如果我们有一个这种类型的 $"sendinc"$，就可以把 $"addthree"$ 写成]

#code("addthree = λC<:Counter. λc:C.
  sendinc [C] (sendinc [C] (sendinc [C] c));
  ▶ addthree : ∀C<:Counter. C → C")

#bi[and apply it to $"rc"$ to obtain a result of type $"ResetCounter"$.][并把它应用于 $"rc"$，得到一个类型为 $"ResetCounter"$ 的结果。]

#code("rc3 = addthree [ResetCounter] rc;
  ▶ rc3 : ResetCounter")

#p2[Unfortunately, there is no way to write such a function—or rather, no way to write a function that behaves the way we want and give it this type.][不幸的是，无法写出这样的函数——更确切地说，无法写出一个行为符合我们期望、又能被赋予这种类型的函数。]

#bi[We can, of course, write an identity function that belongs to this type,][当然，我们可以写出一个属于该类型的恒等函数，]

#code("wrongsendinc = λC<:Counter. λc:C. c;
  ▶ wrongsendinc : ∀C<:Counter. C → C")

#bi[but if we try to refine the real implementation of $"sendinc"$ from above by adding a bounded type abstraction at the front, we get something that fails to typecheck.][但若我们试着在前面加上一个有界类型抽象，来精化上面 $"sendinc"$ 的真正实现，得到的东西无法通过类型检查。]

#code("sendinc =
  λC<:Counter. λc:C.
  let {X,body} = c in
  {*X,
   {state = body.methods.inc(body.state),
    methods = body.methods}}
  as C;
  ▶ Error: existential type expected")

#p2[The problem here is in the last line.][问题出在最后一行。]

#bi[The annotation $"as"$ $C$ tells the typechecker “use the existential type $C$ for the package being created here.”][标注 $"as"$ $C$ 告诉类型检查器「用存在类型 $C$ 作为这里正在创建的包的类型」。]

#bi[But $C$ is not an existential type—it is a type variable.][但 $C$ 并不是存在类型——它是一个类型变量。]

#bi[This is not just a silly restriction of the typing rules that we have defined—e.g., a consequence of the fact that the rules do not “know” that every subtype of an existential type is an existential type.][这并不只是我们所定义的类型规则的一项无谓限制——比如规则「不知道」存在类型的每个子类型都是存在类型所造成的后果。]

#bi[On the contrary, it would actually be wrong to give the package][恰恰相反，把下面这个包赋予类型 $C$ 实际上会是错误的：]

#code("{*X,
 {state = body.methods.inc(body.state),
  methods = body.methods}}")

#bi[Observe, for example, that the type ${exists X, {"state": X, "methods": {"get": X -> "Nat", "inc": X -> X}, "junk": "Bool"}}$ is a subtype of $"Counter"$.][例如，注意类型 ${exists X, {"state": X, "methods": {"get": X -> "Nat", "inc": X -> X}, "junk": "Bool"}}$ 是 $"Counter"$ 的子类型。]

#bi[But the package above certainly does not have this type: it lacks the field $"junk"$.][但上面的包肯定不具有这个类型：它缺少 $"junk"$ 字段。]

#bi[So it is not the case that, for any subtype $C$ of $"Counter"$, the body of $"sendinc"$ above “really” has type $C$, if only the typing rules could see it.][因此，并非对 $"Counter"$ 的任意子类型 $C$，上面的 $"sendinc"$ 体都「真的」具有类型 $C$——只恨类型规则看不见而已。]

#p2[Indeed, it can be shown (e.g., by appealing to a denotational model for $F_<:$—see Robinson and Tennent, 1988) that, in pure $F_<:$, types of the form $forall C <: T . C -> C$ contain only identity functions.][事实上可以证明（例如借助 $F_<:$ 的指称模型——见 Robinson 与 Tennent，1988）：在纯 $F_<:$ 中，形如 $forall C <: T . C -> C$ 的类型只包含恒等函数。]

#p2[Several ways of addressing this shortcoming of $F_<:$ have been proposed.][针对 $F_<:$ 的这一缺陷，人们提出了若干办法。]

#bi[One possibility is to move from $F_<:$ to $F_omega^(<:)$ and use higher-order bounded quantification to give yet more refined types to functions like $"sendinc"$.][一种可能是从 $F_<:$ 转向 $F_omega^(<:)$，用高阶有界量化给 $"sendinc"$ 这样的函数赋予更精细的类型。]

#bi[Another possibility is to keep the type $forall C <: "Counter" . C -> C$, but to add features to the language that can be used to build interesting inhabitants of this type.][另一种可能是保留类型 $forall C <: "Counter" . C -> C$，但给语言添加一些特性，用来构造该类型的有趣居留者。]

#bi[A final possibility is simply to add references to the language.][最后一种可能，是干脆给语言加上引用。]

#bi[However, we have already gone down that path in Chapter 27; the aim in the present chapter is to experiment with what can be achieved—and how to achieve it—in a purely functional setting.][不过，第 27 章我们已经走过这条路；本章的目标是试验在纯函数式环境中能取得什么成果——以及如何取得。]

#p2[The development that follows combines two of these methods—$F_omega^(<:)$ to address the problem with quantification over object types that we noticed in the previous section, and a new primitive for polymorphic record update (defined in §32.7) to address a related problem that arises in the treatment of instance variables (§32.8).][接下来的发展结合了其中两种办法：用 $F_omega^(<:)$ 解决上一节注意到的对象类型量化问题，并用一个新的多态记录更新原语（定义于 §32.7）解决处理实例变量时出现的一个相关问题（§32.8）。]

#sec("32.4", [Interface Types], [接口类型])

#bi[Using type operators, we can express $"Counter"$ as the combination of two pieces][利用类型算子，我们可以把 $"Counter"$ 表示成两部分的组合]

#code("Counter = Object CounterM;")

#bi[where][其中]

#code("CounterM = λR. {get: R→Nat, inc:R→R};")

#bi[is a type operator of kind $* => *$ representing the specific method interface of counter objects and][是一个种类为 $* => *$ 的类型算子，表示计数器对象特有的方法接口；而]

#code("Object = λM::*⇒*. {∃X, {state:X, methods:M X}};")

#bi[is a type operator of kind $(* => *) => *$ that captures the common structure of all object types.][是一个种类为 $(* => *) => *$ 的类型算子，刻画所有对象类型的共同结构。]

#bi[What we achieve by this reformulation is a separation of the varying part (the method interface), where we want to allow subtyping, from the fixed skeleton of objects (the existential packaging, and the pair of state and methods), where we do not because it gets in the way of the repackaging.][这种重新表述所达到的，是把可变的部分（方法接口）与对象固定的骨架（存在类型的打包，以及状态与方法的配对）分离开来：对前者我们希望允许子类型化，对后者则不希望，因为子类型化会妨碍重新打包。]

#p2[We need bounded quantification over a type operator to achieve this splitting because it allows us to pull out the method interface from an object type, even though the interface mentions the existentially bound state type $X$, by abstracting the method interface itself on $X$.][要实现这种拆分，我们需要对类型算子的有界量化，因为它使我们能把方法接口从对象类型中抽出来——即便该接口提到了存在量词所约束的状态类型 $X$——办法是让方法接口本身相对于 $X$ 抽象。]

#bi[The interface thus becomes a “parametric parameter.”][于是接口本身成了一个「参数化的参数」。]

#bi[The iterated character of the parameterization here is reflected both in the kind of $"Object"$ and in the steps by which the application $"Object"$ $"CounterM"$ is simplified: first, $"CounterM"$ is substituted into the body of $"Object"$, yielding][这里参数化的迭代特征，既体现在 $"Object"$ 的种类上，也体现在应用 $"Object"$ $"CounterM"$ 的化简步骤上：首先把 $"CounterM"$ 代入 $"Object"$ 的主体，得到]

$ {exists X, {"state": X, "methods": (lambda R . {"get": R -> "Nat", "inc": R -> R}) X}} $

#bi[and then $X$ is substituted into the body of $"CounterM"$, yielding][然后把 $X$ 代入 $"CounterM"$ 的主体，得到]

$ {exists X, {"state": X, "methods": {"get": X -> "Nat", "inc": X -> X}}}. $

#p2[If we split $"ResetCounter"$ in the same way,][若我们以同样的方式拆分 $"ResetCounter"$，]

#code("ResetCounterM = λR. {get: R→Nat, inc:R→R, reset:R→R};
ResetCounter = Object ResetCounterM;")

#bi[then we have not only $"ResetCounter" <: "Counter"$ as before but also $"ResetCounterM" <: "CounterM"$][那么我们不仅有与从前一样的 $"ResetCounter" <: "Counter"$，而且还有 $"ResetCounterM" <: "CounterM"$，]

#bi[by the rules above for subtyping between type operators.][依据上面关于类型算子之间子类型化的规则。]

#bi[That is, our separation of object types into generic boilerplate plus a specific interface gives us a meaningful sense of interface subtyping that is separate from the subtype relations between complete object types.][也就是说，把对象类型分离为通用样板加特定接口，给了我们一种有意义的接口子类型化概念，它与完整对象类型之间的子类型关系相互独立。]

#p2[Interface subtyping is closely related—both conceptually and technically—to the idea of matching introduced by Bruce et al. (1997) and further studied by Abadi and Cardelli (1995; 1996).][接口子类型化在概念上和技术上都与 Bruce 等人（1997）提出、并由 Abadi 与 Cardelli（1995；1996）进一步研究的匹配（matching）思想密切相关。]

#sec("32.5", [Sending Messages to Objects], [向对象发送消息])

#bi[We can now repair the broken version of $"sendinc"$ from §32.3 by abstracting over sub-interfaces of $"CounterM"$ rather than sub-types of $"Counter"$.][现在我们可以修复 §32.3 中那个坏掉的 $"sendinc"$：改为相对于 $"CounterM"$ 的子接口（而不是 $"Counter"$ 的子类型）抽象。]

#code("sendinc =
  λM<:CounterM. λc:Object M.
  let {X, b} = c in
  {*X,
   {state = b.methods.inc(b.state),
    methods = b.methods}}
  as Object M;
  ▶ sendinc : ∀M<:CounterM. Object M → Object M")

#p2[Intuitively, the type of $"sendinc"$ can be read “give me an object interface refining the interface of counters, then give me an object with that interface, and I'll return you another object with the same interface.”][直观上，$"sendinc"$ 的类型可以读作：「给我一个精化计数器接口的对象接口，再给我一个具有该接口的对象，我就还你另一个具有同一接口的对象。」]

#bi[#text(weight: "bold")[Exercise 32.5.1 [«]]: Why is this $"sendinc"$ well typed whereas the previous one was not? #h(1fr) □][#text(weight: "bold")[练习 32.5.1［«］]：为什么这个 $"sendinc"$ 是良类型的，而前一个不是？#h(1fr) □]

#p2[To invoke the methods of counter and reset counter objects, we instantiate the polymorphic method invocation functions with the appropriate interface signature, $"CounterM"$ or $"ResetCounterM"$ (assuming $"sendget"$ and $"sendreset"$ have been defined analogously).][要调用计数器对象与可重置计数器对象的方法，我们用相应的接口签名 $"CounterM"$ 或 $"ResetCounterM"$ 来实例化这些多态的方法调用函数（假定 $"sendget"$ 与 $"sendreset"$ 已按类似方式定义）。]

#code("sendget [CounterM] (sendinc [CounterM] c);
  ▶ 6 : Nat
sendget [ResetCounterM]
  (sendreset [ResetCounterM]
    (sendinc [ResetCounterM] rc));
  ▶ 0 : Nat")

#bi[#text(weight: "bold")[Exercise 32.5.2 [Recommended, ««]]: Define $"sendget"$ and $"sendreset"$. #h(1fr) □][#text(weight: "bold")[练习 32.5.2［推荐，««］]：定义 $"sendget"$ 与 $"sendreset"$。#h(1fr) □]

#sec("32.6", [Simple Classes], [简单类])

#bi[Now let us consider classes, beginning (as we did in Chapter 18) with simple classes without $"self"$.][现在来考虑类，先从（与第 18 章一样）不带自身的简单类开始。]

#p2[In §18.6, we defined a simple class (for the imperative object encoding, where objects were records of methods) to be a function from states to objects—a way of manufacturing multiple objects with the same methods but each with a freshly allocated set of instance variables.][在 §18.6 中，我们把简单类（针对命令式对象编码，那里对象是方法记录）定义为一个从状态到对象的函数——一种制造多个对象的方式：这些对象方法相同，但各自拥有一组新分配的实例变量。]

#bi[In this chapter, an object is more than just a record of methods: it includes a representation type and a state as well.][在本章中，对象不只是方法记录：它还包括表示类型与状态。]

#bi[On the other hand, since this is a purely functional model, each of the methods takes the state as a parameter (and, if necessary, returns an object with an updated state), so we don't need to pass the state to the class at object-creation time.][另一方面，由于这是纯函数式模型，每个方法都把状态作为参数（并在必要时返回一个带更新状态的对象），因此我们不必在创建对象时把状态传给类。]

#bi[In fact, a class here—given that we are still assuming that all objects use the same representation type—can be viewed as simply a record of methods,][事实上，这里的类——鉴于我们仍假定所有对象使用同一表示类型——可以被看作只是一个方法记录，]

#code("counterClass =
  {get = λr:CounterR. r.x,
   inc = λr:CounterR. {x=succ(r.x)}}
  as {get: CounterR→Nat, inc:CounterR→CounterR};
  ▶ counterClass : {get:CounterR→Nat, inc:CounterR→CounterR}")

#bi[or, using the $"CounterM"$ operator to write the annotation more tersely:][或者，用 $"CounterM"$ 算子把标注写得更简洁：]

#code("counterClass =
  {get = λr:CounterR. r.x,
   inc = λr:CounterR. {x=succ(r.x)}}
  as CounterM CounterR;
  ▶ counterClass : CounterM CounterR")

#p2[We build instances of such classes by supplying an initial value for the state and packaging this state with the methods (i.e., the class) into an object.][我们通过为状态提供一个初始值，并把该状态与方法（即类）一起打包成对象，来构造这种类的实例。]

#code("c = {*CounterR,
     {state = {x=0},
      methods = counterClass}}
    as Counter;
  ▶ c : Counter")

#p2[Defining a subclass is simply a matter of building a new record of methods, copying some of its fields from a previously defined one.][定义子类不过就是构造一个新的方法记录，把其中一些字段从前一个记录复制过来。]

#code("resetCounterClass =
  let super = counterClass in
  {get = super.get,
   inc = super.inc,
   reset = λr:CounterR. {x=0}}
  as ResetCounterM CounterR;
  ▶ resetCounterClass : ResetCounterM CounterR")

#p2[To generalize these simple classes to handle the same sorts of examples that we closed with in Chapter 18, two more things are needed: the ability to add new instance variables in subclasses, and a treatment of $"self"$.][要把这些简单类推广到能处理第 18 章结尾那类例子，还需要两样东西：在子类中添加新实例变量的能力，以及对自身的处理。]

#bi[The next two sections address the first of these; §32.9 closes the chapter with a treatment of $"self"$.][接下来两节处理第一样；§32.9 以对自身的处理结束本章。]

#sec("32.7", [Polymorphic Update], [多态更新])

#bi[To add instance variables to classes, we need to add one new mechanism—a primitive for in-place polymorphic update of record fields and an associated refinement to record types.][要给类添加实例变量，我们需要增加一种新机制——一个用于记录字段原位多态更新的原语，以及对记录类型的相应精化。]

#bi[The need for these features arises from the fact that allowing variation in instance variables between classes means making superclasses polymorphic in the instance variables of their subclasses.][需要这些特性，是因为允许类之间的实例变量发生变化，就意味着要让超类相对于其子类的实例变量多态。]

#bi[Let us look at how this happens.][让我们看看这是如何发生的。]

#p2[Suppose that we want to define a subclass of $"resetCounterClass"$, adding a $"backup"$ method that saves the current value of the counter and changing the behavior of $"reset"$ to revert to this saved value instead of to a constant initial value.][假设我们想定义 $"resetCounterClass"$ 的一个子类，添加一个 $"backup"$ 方法，用来保存计数器的当前值，并改变 $"reset"$ 的行为，使其恢复到所保存的值，而不是恢复到一个常量初始值。]

#bi[To hold this saved value, we will need to extend our state type from ${x: "Nat"}$ to ${x: "Nat", "old": "Nat"}$.][为了存放这个保存的值，我们需要把状态类型从 ${x: "Nat"}$ 扩展为 ${x: "Nat", "old": "Nat"}$。]

#bi[This difference in representations immediately creates a technical difficulty.][表示上的这一差异立刻造成一个技术困难。]

#bi[Our ability to reuse the $"inc"$ method from $"resetCounterClass"$ when defining $"backupCounterClass"$ depends on this method behaving the same in both classes.][我们在定义 $"backupCounterClass"$ 时能否复用 $"resetCounterClass"$ 的 $"inc"$ 方法，取决于该方法在两个类中行为相同。]

#bi[However, if the sets of instance variables are different, then it does not behave quite the same: the $"inc"$ of a $"ResetCounter"$ expects a state of type ${x: "Nat"}$ and returns a new state of the same type, while the $"inc"$ of a $"BackupCounter"$ expects and produces states of type ${x: "Nat", "old": "Nat"}$.][然而，若实例变量集合不同，它的行为就不完全相同：$"ResetCounter"$ 的 $"inc"$ 期望类型为 ${x: "Nat"}$ 的状态并返回同类型的新状态，而 $"BackupCounter"$ 的 $"inc"$ 期望并产生类型为 ${x: "Nat", "old": "Nat"}$ 的状态。]

#p2[To resolve this difficulty, it suffices to observe that the $"inc"$ method does not really need to know that the state type is ${x: "Nat"}$ or ${x: "Nat", "old": "Nat"}$, but only that the state contains an instance variable $x$.][要解决这一困难，只需注意到：$"inc"$ 方法其实不需要知道状态类型是 ${x: "Nat"}$ 还是 ${x: "Nat", "old": "Nat"}$，只需要知道状态含有实例变量 $x$。]

#bi[In other words, we can unify these two methods by giving them both type $forall S <: {x: "Nat"} . S -> S$.][换句话说，我们可以给这两个方法都赋予类型 $forall S <: {x: "Nat"} . S -> S$，从而把它们统一起来。]

#p2[Now the same difficulty arises with states as with whole objects in §32.3: the type $forall S <: {x: "Nat"} . S -> S$ in our present language is inhabited only by the identity function.][现在，状态上出现了与 §32.3 中整个对象上相同的困难：在我们目前的语言中，类型 $forall S <: {x: "Nat"} . S -> S$ 只有恒等函数作为居留者。]

#bi[Again, to address this difficulty, we need some mechanism that permits a more precise form of bounded quantification; here, the most direct mechanism is to add a primitive for polymorphic update of record fields.][同样，为解决这一困难，我们需要某种允许更精确形式的有界量化的机制；在这里，最直接的机制是添加一个用于记录字段多态更新的原语。]

#bi[If $r$ is a record with a field $x$ of type $T$ and $t$ is a term of type $T$, then we write $r <- x = t$ to mean “a record that is just like $r$ except that its $x$ field has the value $t$.”][若 $r$ 是一个含有类型为 $T$ 的字段 $x$ 的记录，$t$ 是一个类型为 $T$ 的项，我们就写 $r <- x = t$，意思是「一个与 $r$ 完全相同、只是其 $x$ 字段的值为 $t$ 的记录」。]

#bi[Note that this is a purely functional form of update operation—it does not change $r$, but instead makes a clone with a different $x$ field.][注意，这是一种纯函数式的更新操作——它并不改变 $r$，而是制造一个 $x$ 字段不同的克隆。]

#p2[Using this record update primitive, a function that captures the intended behavior of the $"inc"$ method body can be written roughly as follows:][利用这个记录更新原语，一个刻画 $"inc"$ 方法体预期行为的函数大致可以写成：]

#code("f = λX<:{a:Nat}. λr:X. r←a = succ(r.a);")

#bi[However, we have to be a little careful.][不过，我们得小心一点。]

#bi[A naive typing rule for the update operator would be:][更新算子的一条朴素类型规则会是：]

#rule-box(
  premises: (([$Gamma tack r : R$], [$Gamma tack R <: {l_j : T_j}$], [$Gamma tack t : T_j$]),),
  conclusion: ([$Gamma tack r <- l_j = t : R$],),
)

#bi[But this rule is unsound.][但这条规则是不可靠的。]

#bi[For example, suppose we have:][例如，假设我们有：]

#code("s = {x={a=5,b=6},y=true};")

#bi[Since $s : {x: {a: "Nat", b: "Nat"}, y: "Bool"}$, and ${x: {a: "Nat", b: "Nat"}, y: "Bool"} <: {x: {a: "Nat"}}$, the above rule would allow us to derive][由于 $s : {x: {a: "Nat", b: "Nat"}, y: "Bool"}$，且 ${x: {a: "Nat", b: "Nat"}, y: "Bool"} <: {x: {a: "Nat"}}$，上面的规则会允许我们导出]

#code("s←x={a=8} : {x:{a:Nat,b:Nat},y:Bool},")

#bi[which would be wrong, since $s <- x = {a = 8}$ reduces to ${x = {a = 8}, y = "true"}$.][而这是错误的，因为 $s <- x = {a = 8}$ 归约为 ${x = {a = 8}, y = "true"}$。]

#p2[This problem was caused by the use of depth subtyping on the field $x$ to derive ${x: {a: "Nat", b: "Nat"}, y: "Bool"} <: {x: {a: "Nat"}}$.][这个问题是由于对字段 $x$ 使用深度子类型化来导出 ${x: {a: "Nat", b: "Nat"}, y: "Bool"} <: {x: {a: "Nat"}}$ 而造成的。]

#bi[Depth subtyping should not be allowed in fields that might be updated.][在可能被更新的字段上，不应允许深度子类型化。]

#bi[We can achieve this by the simple expedient of annotating such fields with a special mark, written $\#$.][我们可以用简单的办法做到这一点：给这类字段标上一个特殊记号，写作 $\#$。]

#fig("assets/fig/fig_p506_0.png", [Figure 32-1: Polymorphic update (→∀<:, {}←, based on $F_<:$ (26-1) with records (11-7))], [图 32-1：多态更新（→∀<:，{}←，基于 $F_<:$（26-1）与记录（11-7））], 100)

#p2[The rules for these “updatable records” and for the update operation itself are given in Figure 32-1.][这些「可更新记录」的规则以及更新操作本身的规则，见图 32-1。]

#bi[We refine the syntax of record types so that every field is annotated with a variance tag that indicates whether depth subtyping is allowed—$\#$ to forbid subtyping in this field and the empty string to permit it (choosing the empty string here means that unmarked records will behave as they always have).][我们精化记录类型的语法，使每个字段都带有一个变性标记，用来说明是否允许深度子类型化——$\#$ 表示禁止对该字段作子类型化，空串表示允许（这里选择空串，意味着未标记的记录与以往行为相同）。]

#bi[The depth subtyping rule $"S-RcdDepth"$ is refined to allow subtyping only in unmarked fields.][深度子类型化规则 $"S-RcdDepth"$ 被精化为只允许在未标记的字段上作子类型化。]

#bi[Finally, we add a subtyping rule $"S-RcdVariance"$ that permits marks on fields to be changed from $\#$ to the empty string—in other words, to “forget” that a given field is updatable.][最后，我们添加一条子类型化规则 $"S-RcdVariance"$，允许把字段上的标记从 $\#$ 改为空串——换句话说，就是「忘记」某个给定字段是可更新的。]

#bi[The typing rule for the update primitive demands that the field being replaced is marked $\#$.][更新原语的类型规则要求被替换的字段标记为 $\#$。]

#bi[The $"E-Update"$ rule implements the update operation.][规则 $"E-Update"$ 实现更新操作。]

#p2[The function $f$ above is now written like this,][上面的函数 $f$ 现在这样写，]

#code("f = λX<:{#a:Nat}. λr:X. r←a = succ(r.a);
  ▶ f : ∀X<:{#a:Nat}. X → X")

#bi[and used like this:][并这样使用：]

#code("r = {#a=0, b=true};
  f [{#a:Nat,b:Bool}] r;
  ▶ {#a=1, b=true} : {#a:Nat, b:Bool}")

#bi[The soundness of the update operation rests on the following observation about the refined subtype relation:][更新操作的可靠性基于关于精化后子类型关系的下述观察：]

#thm("Fact", "事实", "32.7.1", "", "")

#bi[If $tack R <: {\#l : T_1}$, then $R = {\... \#l : R_1 \...}$ with $tack R_1 <: T_1$ and $tack T_1 <: R_1$. #h(1fr) □][若 $tack R <: {\#l : T_1}$，则 $R = {\... \#l : R_1 \...}$，且 $tack R_1 <: T_1$、$tack T_1 <: R_1$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 32.7.2 [Recommended, «««]]: Does the minimal typing property hold for this calculus? If so, prove it. If not, find a way to repair it. #h(1fr) □][#text(weight: "bold")[练习 32.7.2［推荐，«««］]：最小定型性质对这个演算成立吗？若成立，请证明；若不成立，请找到修补办法。#h(1fr) □]

#sec("32.8", [Adding Instance Variables], [添加实例变量])

#bi[Using the features from the previous section, we can write a $"counterClass"$ that is polymorphic in the type of the internal state.][利用上一节的特性，我们可以写出一个对内部状态类型多态的 $"counterClass"$。]

#code("CounterR = {#x:Nat};
counterClass =
  λR<:CounterR.
  {get = λs:R. s.x,
   inc = λs:R. s←x=succ(s.x)}
  as CounterM R;
  ▶ counterClass : ∀R<:CounterR. CounterM R")

#bi[To build an object from the new $"counterClass"$, we simply supply $"CounterR"$ as the representation type:][要从新的 $"counterClass"$ 构造对象，我们只需提供 $"CounterR"$ 作为表示类型：]

#code("c = {*CounterR,
     {state = {#x=0},
      methods = counterClass [CounterR]}}
    as Object CounterM;
  ▶ c : Counter")

#bi[Note that objects built from the new class have the same type $"Counter" = "Object" "CounterM"$ as the ones above: the changes to the treatment of instance variables are entirely internal to the classes.][注意，用新类构造的对象与上面那些对象具有相同的类型 $"Counter" = "Object" "CounterM"$：对实例变量处理方式的改变完全在类的内部。]

#bi[The method invocation functions above can also be used with objects instantiated from the new classes.][上面的方法调用函数也可用于从新类实例化出的对象。]

#p2[We can write $"resetCounterClass"$ in the same style.][我们可以用同样的风格写 $"resetCounterClass"$。]

#code("resetCounterClass =
  λR<:CounterR.
  let super = counterClass [R] in
  {get = super.get,
   inc = super.inc,
   reset = λs:R. s←x=0}
  as ResetCounterM R;
  ▶ resetCounterClass : ∀R<:CounterR. ResetCounterM R")

#p2[Finally, we can write a $"backupCounterClass"$, this time abstracting over a subtype of $"BackupCounterR"$ (which was the point of the whole exercise).][最后，我们可以写出 $"backupCounterClass"$，这一次是相对于 $"BackupCounterR"$ 的一个子类型抽象（这正是整个练习的目的）。]

#code("BackupCounterM = λR. {get:R→Nat,inc:R→R,reset:R→R,backup:R→R};
BackupCounterR = {#x:Nat,#old:Nat};
backupCounterClass =
  λR<:BackupCounterR.
  let super = resetCounterClass [R] in
  {get = super.get,
   inc = super.inc,
   reset = λs:R. s←x=s.old,
   backup = λs:R. s←old=s.x}
  as BackupCounterM R;
  ▶ backupCounterClass : ∀R<:BackupCounterR. BackupCounterM R")

#sec("32.9", [Classes with “Self”], [带「自身」的类])

#bi[In §18.9, we saw how to extend imperative classes with a mechanism allowing the methods of a class to refer to each other recursively.][在 §18.9 中，我们看到如何扩展命令式类，加入一种使一个类的方法可以相互递归引用的机制。]

#bi[This extension also makes sense in the purely functional setting.][这一扩展在纯函数式环境中同样有意义。]

#p2[We begin by abstracting $"counterClass"$ on a collection of methods $"self"$ appropriate for the same representation type $R$.][我们首先让 $"counterClass"$ 相对于一组适合同一表示类型 $R$ 的方法 $"self"$ 抽象。]

#code("counterClass =
  λR<:CounterR.
  λself: Unit→CounterM R.
  λ_:Unit.
  {get = λs:R. s.x,
   inc = λs:R. s←x=succ(s.x)}
  as CounterM R;")

#bi[As in §18.9, the $"Unit"$ argument to the class is used to postpone evaluation during the $"fix"$ operation that creates the methods of an object.][与 §18.9 一样，类的 $"Unit"$ 参数用来在创建对象方法的 $"fix"$ 操作期间推迟求值。]

#bi[The type of $"self"$ includes a matching $"Unit"$ abstraction.][$"self"$ 的类型包含一个与之匹配的 $"Unit"$ 抽象。]

#p2[To build an object from this class, we take the fixed point of the function $"counterClass"$ and apply it to $"unit"$.][要从这个类构造对象，我们取函数 $"counterClass"$ 的不动点，并把它应用于 $"unit"$。]

#code("c = {*CounterR,
     {state = {#x=0},
      methods = fix (counterClass [CounterR]) unit}}
    as Object CounterM;
  ▶ c : Counter")

#p2[We next define a subclass offering a $"set"$ operation, with the following interface:][接下来我们定义一个提供 $"set"$ 操作的子类，其接口如下：]

#code("SetCounterM = λR. {get: R→Nat, set:R→Nat→R, inc:R→R};")

#bi[The implementation of $"setCounterClass"$ defines a $"set"$ method and uses the $"set"$ and $"get"$ methods from $"self"$ in the implementation of its $"inc"$ method:][$"setCounterClass"$ 的实现定义了一个 $"set"$ 方法，并在其 $"inc"$ 方法的实现中使用了 $"self"$ 的 $"set"$ 与 $"get"$ 方法：]

#code("setCounterClass =
  λR<:CounterR.
  λself: Unit→SetCounterM R.
  λ_:Unit.
  let super = counterClass [R] self unit in
  {get = super.get,
   set = λs:R. λn:Nat. s←x=n,
   inc = λs:R. (self unit).set s (succ((self unit).get s))}
  as SetCounterM R;")

#p2[Finally, bringing together all the mechanisms from the chapter, we can build a subclass of instrumented counters whose $"set"$ operation counts the number of times that it has been called.][最后，把本章的所有机制汇集起来，我们可以构造一个插桩计数器的子类，其 $"set"$ 操作会统计自己被调用的次数。]

#code("InstrCounterM =
  λR. {get: R→Nat, set:R→Nat→R, inc:R→R, accesses:R→Nat};
InstrCounterR = {#x:Nat,#count:Nat};
instrCounterClass =
  λR<:InstrCounterR.
  λself: Unit→InstrCounterM R.
  λ_:Unit.
  let super = setCounterClass [R] self unit in
  {get = super.get,
   set = λs:R. λn:Nat.
     let r = super.set s n in
     r←count=succ(r.count),
   inc = super.inc,
   accesses = λs:R. s.count}
  as InstrCounterM R;")

#bi[Note that calls to $"inc"$ are included in the access count, since $"inc"$ is implemented in terms of the $"set"$ method from $"self"$.][注意，对 $"inc"$ 的调用也计入访问次数，因为 $"inc"$ 是借助 $"self"$ 的 $"set"$ 方法实现的。]

#p2[To wrap up, let's build an instrumented counter object and send it some messages.][作为收尾，我们来构造一个插桩计数器对象，并给它发送一些消息。]

#code("ic = {*InstrCounterR,
      {state = {#x=0,#count=0},
       methods = fix (instrCounterClass [InstrCounterR]) unit}}
     as Object InstrCounterM;
  ▶ ic : Object InstrCounterM
  sendaccesses [InstrCounterM] (sendinc [InstrCounterM] ic);
  ▶ 1 : Nat")

#bi[#text(weight: "bold")[Exercise 32.9.1 [Recommended, «««]]: Define a subclass of $"instrCounterClass"$ that adds $"backup"$ and $"reset"$ methods. #h(1fr) □][#text(weight: "bold")[练习 32.9.1［推荐，«««］]：定义 $"instrCounterClass"$ 的一个子类，添加 $"backup"$ 与 $"reset"$ 方法。#h(1fr) □]

#sec("32.10", [Notes], [注记])

#bi[The first “purely functional” interpretation of objects in a typed lambdacalculus was based on recursively-defined records; it introduced by Cardelli (1984) and studied in many variations by Kamin and Reddy (Reddy, 1988; Kamin and Reddy, 1994), Cook and Palsberg (1989), and Mitchell (1990a).][在带类型 lambda 演算中对对象的最早「纯函数式」解释基于递归定义的记录；它由 Cardelli（1984）提出，并由 Kamin 与 Reddy（Reddy，1988；Kamin 与 Reddy，1994）、Cook 与 Palsberg（1989）以及 Mitchell（1990a）以多种变体加以研究。]

#bi[In its untyped form, this model was used rather effectively for the denotational semantics of untyped object-oriented languages.][在其无类型形式下，这一模型相当有效地用于无类型面向对象语言的指称语义。]

#bi[In its typed form, it was used to encode individual object-oriented examples, but it caused difficulties with uniform interpretations of typed object-oriented languages.][在其带类型形式下，它被用来编码个别的面向对象例子，但在带类型面向对象语言的统一解释上造成了困难。]

#bi[The most successful effort in this direction was carried out by Cook and his co-workers (Cook, Hill, and Canning, 1990; Canning, Cook, Hill, and Olthoff, 1989a; Canning, Cook, Hill, Olthoff, and Mitchell, 1989b).][这一方向上最成功的努力由 Cook 及其合作者完成（Cook、Hill 与 Canning，1990；Canning、Cook、Hill 与 Olthoff，1989a；Canning、Cook、Hill、Olthoff 与 Mitchell，1989b）。]

#p2[Pierce and Turner (1994) introduced an encoding that relied only on a type system with existential types, but no recursive types.][Pierce 与 Turner（1994）提出了一种只依赖带存在类型、但不含递归类型的类型系统的编码。]

#bi[This led Hofmann and Pierce (1995b) to the first uniform, type-driven interpretation of objects in a functional calculus.][这引导 Hofmann 与 Pierce（1995b）给出了函数式演算中第一个统一的、由类型驱动的对象解释。]

#bi[At the same conference, Bruce presented a paper (1994) on the semantics of a functional object-oriented language.][在同一次会议上，Bruce 发表了一篇关于函数式面向对象语言语义的论文（1994）。]

#bi[This semantics was originally presented as a direct mapping into a denotational model of $F_omega^(<:)$, but has recently been reformulated as an object encoding that depends on both existential and recursive types.][这一语义最初被表述为到 $F_omega^(<:)$ 的指称模型的直接映射，但最近被重新表述为一种同时依赖存在类型与递归类型的对象编码。]

#bi[Meanwhile, frustrated by the difficulties of encoding objects in lambda calculi, Abadi and Cardelli introduced a calculus of primitive objects (1996).][与此同时，由于对在 lambda 演算中编码对象的困难感到不满，Abadi 与 Cardelli 提出了一个原始对象演算（1996）。]

#bi[Later, however, Abadi, Cardelli, and Viswanathan (1996) discovered a faithful encoding of that object calculus in terms of bounded existentials and recursive types.][不过后来，Abadi、Cardelli 与 Viswanathan（1996）发现了该对象演算在有界存在类型与递归类型下的一种忠实编码。]

#bi[These developments are surveyed by Bruce et al. (1999) and Abadi and Cardelli (1996).][这些发展由 Bruce 等人（1999）以及 Abadi 与 Cardelli（1996）综述。]

#p2[The object encoding in this chapter has been extended to include multiple inheritance—classes with more than one superclass—by Compagnoni and Pierce (1996).][本章的对象编码已由 Compagnoni 与 Pierce（1996）扩展到包含多继承——即具有一个以上超类的类。]

#bi[The key technical idea is the extension of $F_omega^(<:)$ with intersection types (§15.7).][关键的技术思想是用交类型（§15.7）扩展 $F_omega^(<:)$。]

#p2[There have been numerous proposals for addressing the shortcomings of pure second-order bounded quantification that we observed in §32.3.][针对我们在 §32.3 观察到的纯二阶有界量化的缺陷，已有许多提议。]

#bi[Besides the two that we saw in this chapter—higher-order bounded quantification and a polymorphic record update primitive—there are several other styles of polymorphic record update (Cardelli and Mitchell, 1991; Cardelli, 1992; Fisher and Mitchell, 1996; Poll, 1996), as well as structural unfolding for recursive types (Abadi and Cardelli, 1996), positive subtyping (Hofmann and Pierce, 1995a), polymorphic repacking for existential types (Pierce, 1996), and type destructors (Hofmann and Pierce, 1998).][除了本章看到的两种——高阶有界量化与多态记录更新原语——还有其他几种多态记录更新风格（Cardelli 与 Mitchell，1991；Cardelli，1992；Fisher 与 Mitchell，1996；Poll，1996），以及递归类型的结构展开（Abadi 与 Cardelli，1996）、正子类型化（Hofmann 与 Pierce，1995a）、存在类型的多态重新打包（Pierce，1996）与类型解构子（Hofmann 与 Pierce，1998）。]

#p2[A different line of attack based on row-variable polymorphism has been developed by Wand (1987, 1988, 1989b), Rémy (1990, 1989, 1992), Vouillon (2000, 2001) and others, and forms the basis for the object-oriented features of OCaml (Rémy and Vouillon, 1998).][另一条基于行变量多态的路线由 Wand（1987，1988，1989b）、Rémy（1990，1989，1992）、Vouillon（2000，2001）等人发展，并构成了 OCaml 面向对象特性的基础（Rémy 与 Vouillon，1998）。]

#epigraph[“Begin at the beginning,” the King said, very gravely, “and go on till you come to the end: then stop.” —Lewis Carroll][「从头开始，」国王非常严肃地说，「一直读到末尾：然后停下。」——Lewis Carroll]
