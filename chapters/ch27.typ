#import "../template.typ": *

#chapter("27", [Case Study: Imperative Objects, Redux], [案例研究：命令式对象（续）])

#p2[Chapter 18 developed a collection of idioms in a simply typed calculus with records, references, and subtyping, modeling the core of an imperative object-oriented programming style.][第 18 章在一个带记录、引用与子类型化的简单类型演算中发展了一组惯用法，为命令式面向对象程序设计风格的核心建立了模型。]

#bi[At the end of that chapter (in §18.12) we spent some effort in improving the run-time efficiency of our objects by moving the work of building an object’s method table from method invocation time to object creation time.][在该章末尾（§18.12），我们花了一些功夫来改进对象的运行时效率：把构造对象方法表的工作从方法调用时移到对象创建时。]

#bi[In this chapter, we use bounded quantification to further improve the efficiency of the model.][在本章中，我们利用有界量化来进一步提高这个模型的效率。]

#p2[The key idea in §18.12 was to pass a reference to the “self method table” to a class when we call it.][§18.12 的关键思想是：在调用一个类时，把一个指向「自身方法表」的引用传给该类。]

#bi[The class uses this reference in defining its own methods, and we later back-patch the reference to point to the completed method table returned by the class.][该类在定义自己的方法时使用这个引用；随后我们再回填这个引用，使其指向该类返回的已完成的方法表。]

#bi[For example, if SetCounter and SetCounterRep are the public interface and the internal representation type of a class of counter objects with get, set, and inc methods,][例如，若 $"SetCounter"$ 与 $"SetCounterRep"$ 分别是具有 $"get"$、$"set"$ 与 $"inc"$ 方法的计数器对象类的公共接口与内部表示类型，]

#code("SetCounter = {get:Unit→Nat, set:Nat→Unit, inc:Unit→Unit};\n  CounterRep = {x: Ref Nat};")

#bi[then we can implement a class of set counters like this:][那么我们可以像这样实现一个可设置计数器类：]

#code("setCounterClass =\n    λr:CounterRep. λself: Source SetCounter.\n      {get = λ_:Unit. !(r.x),\n       set = λi:Nat. r.x:=i,\n       inc = λ_:Unit. (!self).set\n                       (succ ((!self).get unit))};\n  ▶ setCounterClass : CounterRep → (Source SetCounter) → SetCounter")

#p2[We use the type Source SetCounter instead of Ref SetCounter for the self parameter because, when we define a subclass of setCounterClass, this new class’s self will have a different type.][我们对自身参数使用类型 $"Source" "SetCounter"$ 而不是 $"Ref" "SetCounter"$，因为当我们定义 $"setCounterClass"$ 的子类时，这个新类的自身将具有不同的类型。]

#bi[For example, if InstrCounter and InstrCounterRep are the interface and representation types for a class of instrumented counter objects,#footnote[The examples in this chapter are terms of $F_(<:)$ with records (Figure 15-3), and references (13-1). The associated OCaml implementation is fullfsubref. #linebreak() #text(font: cjk-font)[本章的例子是带记录（图 15-3）与引用（图 13-1）的 $F_(<:)$ 项。相应的 OCaml 实现是 fullfsubref。]]][例如，若 $"InstrCounter"$ 与 $"InstrCounterRep"$ 是一个插桩计数器对象类的接口类型与表示类型，]

#code("InstrCounter = {get:Unit→Nat, set:Nat→Unit,\n                inc:Unit→Unit, accesses:Unit→Nat};\n  InstrCounterRep = {x: Ref Nat, a: Ref Nat};")

#bi[then we can define the class itself as follows:][那么我们可以如下定义这个类本身：]

#code("instrCounterClass =\n    λr:InstrCounterRep. λself: Source InstrCounter.\n    let super = setCounterClass r self in\n    {get = super.get,\n     set = λi:Nat. (r.a:=succ(!(r.a)); super.set i),\n     inc = super.inc,\n     accesses = λ_:Unit.\n                  !(r.a)};\n  ▶ instrCounterClass : InstrCounterRep →\n                        (Source InstrCounter) → InstrCounter")

#p2[The type of the self parameter here is Source InstrCounter, and we need to be able coerce from Source InstrCounter to Source SetCounter in order to pass this self as the self argument of setCounterClass when we build super.][这里自身参数的类型是 $"Source" "InstrCounter"$；在构造 $"super"$ 时，为了把这个自身作为 $"setCounterClass"$ 的自身实参传入，我们需要能够从 $"Source" "InstrCounter"$ 强制转换到 $"Source" "SetCounter"$。]

#bi[The covariant Source constructor permits this coercion, whereas the invariant Ref constructor would not.][协变的 $"Source"$ 构造子允许这种强制转换，而不变的 $"Ref"$ 构造子则不允许。]

#p2[However, as we observed at the end of §18.12, the efficiency of this model of classes is still not optimal.][然而，正如我们在 §18.12 末尾所看到的，这个类模型的效率仍然不是最优的。]

#bi[Since the same method table is associated with every object instantiated from a given class, we ought to be able to build this table just once, at class creation time, and re-use it every time an object is created.][既然由给定类实例化的每个对象都关联着同一张方法表，我们应当能够在类创建时只构造这张表一次，并在每次创建对象时复用它。]

#bi[This would more accurately reflect the implementation conventions of real-world object-oriented languages, where an object does not carry any methods but just a pointer to a data structure representing its class, which is where the methods are actually stored.#footnote[In fact, real-world object-oriented languages go one step further. Rather than calculating and storing a complete method table, each class stores just the methods that it adds or overrides with respect to its superclass. So the method table in our sense never gets built at all—at method invocation time, we simply walk up the class hierarchy, starting from the actual class of the receiver object, until we find a definition of the method we want. This kind of run-time search poses tricky problems for a static type analysis, and we will not deal with it here. #linebreak() #text(font: cjk-font)[事实上，现实世界的面向对象语言还更进了一步。每个类并不计算并存储完整的方法表，而只存储它相对于超类新增或覆盖的方法。因此，我们意义上的方法表根本不会被构造出来——在方法调用时，我们只需从接收者对象的实际类开始，沿类层次结构向上查找，直到找到所需方法的定义。这种运行时查找给静态类型分析带来了棘手的问题，我们在此不予处理。]]][这将更准确地反映现实世界面向对象语言的实现惯例：在那里，对象本身不携带任何方法，而只携带一个指向表示其类的数据结构的指针，而方法实际上就存储在这个数据结构中。]

#p2[Another way of saying the same thing is to observe that the order of parameters to the classes above (first instance variables, then self) is backwards: the self parameter is needed to build the class table, but the record of instance variables r is not used until a method is actually called.][换一种方式说同一件事：上面这些类的参数顺序（先实例变量，后自身）是反的——构造类的方法表需要自身参数，而实例变量记录 $r$ 要等到方法真正被调用时才会用到。]

#bi[If self were the first argument, then we could compute the method table before being passed the r argument; we could partially apply the class, once, to its self argument, perform this computation once and for all, and make multiple copies of the resulting method table by applying it to multiple records of instance variables.][如果自身是第一个参数，那么我们就能在传入 $r$ 参数之前计算方法表；我们可以把类一次性地部分应用到它的自身参数上，一劳永逸地完成这项计算，再把它所得的方法表应用到多个实例变量记录上，从而造出该表的多个副本。]

#bi[Concretely, we would like to rewrite the setCounterClass like this:][具体地说，我们希望像这样重写 $"setCounterClass"$：]

#code("setCounterClass =\n    λself: Source (CounterRep→SetCounter).\n    λr:CounterRep.\n      {get = λ_:Unit. !(r.x),\n       set = λi:Nat. r.x:=i,\n       inc = λ_:Unit. (!self r).set\n                            (succ ((!self r).get unit))};\n  ▶ setCounterClass : (Source (CounterRep→SetCounter)) →\n                      CounterRep → SetCounter")

#p2[There are three significant differences between this version and the previous one.][这个版本与上一个版本之间有三处显著差别。]

#bi[First, the new version takes self before r.][第一，新版本在 $r$ 之前接受自身。]

#bi[Second, the type of self has changed from SetCounter to CounterRep→SetCounter.][第二，自身的类型从 $"SetCounter"$ 变成了 $"CounterRep" -> "SetCounter"$。]

#bi[This change is forced by the first, since the type of self must be the same as the type of the method table returned by the class.][这一改动是由第一条逼出来的，因为自身的类型必须与类所返回的方法表的类型相同。]

#bi[And third, every use of !self in the body of the class becomes (!self r).][第三，类体中每一处 $(!"self")$ 都变成了 $((!"self" r))$。]

#bi[This change is forced by the second one.][这一改动是由第二条逼出来的。]

#p2[The instantiation function for our new counters is defined like this:][新计数器的实例化函数定义如下：]

#code("newSetCounter =\n  let m = ref (λr:CounterRep. error as SetCounter) in\n  let m' = setCounterClass m in\n  (m := m';\n   λ_:Unit. let r = {x=ref 1} in m' r);\n  ▶ newSetCounter : Unit → SetCounter")

#p2[Notice that the first three lines of this definition are evaluated just once, when newSetCounter is defined.][注意，这个定义的前三行只在定义 $"newSetCounter"$ 时求值一次。]

#bi[Evaluation stops at the trivial abstraction on the last line, which can then be applied over and over to create objects; each time, it will allocate storage for a fresh record r of instance variables and instantiate the method table m′ with r to yield a fresh object.][求值停在最后一行的平凡抽象上，此后这个抽象可以被反复应用以创建对象；每次应用都会为一个全新的实例变量记录 $r$ 分配存储，并用 $r$ 实例化方法表 $m'$，从而产生一个全新的对象。]

#p2[Unfortunately, by rearranging setCounterClass in this way, we have introduced a contravariant occurrence of the state type CounterRep, and this comes back to haunt us when we try to define a subclass of setCounterClass.][不幸的是，以这种方式重排 $"setCounterClass"$ 之后，我们引入了一处状态类型 $"CounterRep"$ 的逆变出现；当我们试图定义 $"setCounterClass"$ 的子类时，这一点又会回来困扰我们。]

#code("instrCounterClass =\n    λself: Source (InstrCounterRep→InstrCounter).\n    let super = setCounterClass self in\n    λr:InstrCounterRep.\n    {get = (super r).get,\n     set = λi:Nat. (r.a:=succ(!(r.a)); (super r).set i),\n     inc = (super r).inc,\n     accesses = λ_:Unit. !(r.a)};\n  ▶ Error: parameter type mismatch")

#p2[The mismatch arises in the definition of super, where we instantiate the superclass setCounterClass with the same self that was passed to the subclass.][这一不匹配出现在 $"super"$ 的定义中：在那里，我们用传给子类的同一个自身来实例化超类 $"setCounterClass"$。]

#bi[Unfortunately, the present self is (a reference to) a function of type InstrCounterRep→InstrCounter, which is not a subtype of CounterRep→SetCounter because the left-hand sides of the arrows are the wrong way around.][不幸的是，当前的自身是一个（指向）类型为 $"InstrCounterRep" -> "InstrCounter"$ 的函数的引用，它不是 $"CounterRep" -> "SetCounter"$ 的子类型，因为箭头左侧的方向弄反了。]

#p2[We can address this difficulty by rewriting setCounterClass once more, this time using bounded quantification.][我们可以通过再一次重写 $"setCounterClass"$ 来处理这一困难，这一次使用有界量化。]

#code("setCounterClass =\n    λR<:CounterRep.\n    λself: Source(R→SetCounter).\n    λr: R.\n      {get = λ_:Unit. !(r.x),\n       set = λi:Nat. r.x:=i,\n       inc = λ_:Unit. (!self r).set (succ((!self r).get unit))};\n  ▶ setCounterClass : ∀R<:CounterRep.\n                      (Source (R→SetCounter)) → R → SetCounter")

#p2[What this change accomplishes is that it makes setCounterClass a bit less demanding about the self parameter it is passed.][这一改动所达到的效果是，它使 $"setCounterClass"$ 对传给它的自身参数的要求稍微降低了一些。]

#bi[Anthropomorphizing a little, we could characterize the previous version of setCounterClass as saying to its environment, “Please pass me a self parameter that accepts a CounterRep as a parameter, and I will use it to build a method table that also expects a CounterRep parameter.”][稍微拟人化一点，我们可以把上一版 $"setCounterClass"$ 描述成在对它的环境说：「请传给我一个接受 $"CounterRep"$ 作为参数的自身参数，我会用它来构造一张同样期望 $"CounterRep"$ 参数的方法表。」]

#bi[The new version, says, instead, “Please tell me the representation type R for an object that we are building; this type must have at least an x field, because I need to use it. Then give me a (reference to a) self that accepts R as a parameter and returns a method table with at least the methods of the SetCounter interface, and I will build and return another of the same kind.”][而新版本则说：「请告诉我我们正在构造的对象的表示类型 $R$；这个类型必须至少有一个 $x$ 字段，因为我要用到它。然后给我一个（指向）自身的引用，它接受 $R$ 作为参数，并返回一张至少含有 $"SetCounter"$ 接口各方法的方法表，我就会构造并返回另一张同类的方法表。」]

#bi[We can see the effect of this change most clearly when we define the subclass instrCounterClass.][当我们定义子类 $"instrCounterClass"$ 时，可以最清楚地看到这一改动的效果。]

#code("instrCounterClass =\n    λR<:InstrCounterRep.\n    λself: Source(R→InstrCounter).\n    λr: R.\n      let super = setCounterClass [R] self in\n         {get = (super r).get,\n          set = λi:Nat. (r.a:=succ(!(r.a)); (super r).set i),\n          inc = (super r).inc,\n          accesses = λ_:Unit. !(r.a)};\n  ▶ instrCounterClass : ∀R<:InstrCounterRep.\n                        (Source (R→InstrCounter)) →\n                        R → InstrCounter")

#p2[The reason this definition works where the previous one failed lies in the different uses of subsumption in the expression bound to super, where we promote the type of self to make it acceptable to the superclass.][这个定义之所以能在先前定义失败的地方成立，原因在于绑定到 $"super"$ 的表达式对包含规则的不同用法：我们在这里提升自身的类型，使它能为超类所接受。]

#bi[Previously, we were trying to show][先前，我们试图证明]

#code("Source(InstrCounterRep→InstrCounter)\n            <:   Source(CounterRep→SetCounter),")

#bi[which was false. Now all we have to show is][而这是假的。现在我们需要证明的只是]

#code("Source(R→InstrCounter) <: Source(R→SetCounter),")

#bi[which is true.][而这是真的。]

#p2[The object creation functions for our new encoding of classes are very similar to the old ones.][新的类编码所用的对象创建函数与旧编码的相应函数非常相似。]

#bi[For example, here is the creator for the instrumented counter subclass.][例如，下面是插桩计数器子类的创建函数。]

#code("newInstrCounter =\n  let m = ref (λr:InstrCounterRep. error as InstrCounter) in\n  let m' = instrCounterClass [InstrCounterRep] m in\n  (m := m';\n   λ_:Unit. let r = {x=ref 1, a=ref 0} in m' r);\n  ▶ newInstrCounter : Unit → InstrCounter")

#p2[The only difference is that we need to instantiate instrCounterClass with the actual type InstrCounterRep of the instance variable record.][唯一的差别在于，我们需要用实例变量记录的实际类型 $"InstrCounterRep"$ 来实例化 $"instrCounterClass"$。]

#bi[As before, the first three lines are executed just once, at the point when the binding of newInstrCounter is made.][与之前一样，前三行只在建立 $"newInstrCounter"$ 绑定时执行一次。]

#p2[Finally, here are a few tests to demonstrate that our counters are behaving the way we expect.][最后，下面是几个测试，用以说明我们的计数器行为符合预期。]

#code("ic = newInstrCounter unit;\n  ic.inc unit;\n  ic.get unit;\n  ▶ 2 : Nat\n  ic.accesses unit;\n  ▶ 1 : Nat")

#bi[#text(weight: "bold")[Exercise 27.1 [Recommended, «««]]: Our new encoding of classes relies on the covariance of the Source type constructor. Is it possible to achieve the same efficiency (i.e., to give a well-typed encoding of classes with the same operational behavior) in a language with just bounded quantification and the invariant Ref constructor? #h(1fr) □][
  #text(weight: "bold")[练习 27.1［推荐，«««］]：我们对类的新编码依赖于 $"Source"$ 类型构造子的协变性。在一个只有有界量化与不变 $"Ref"$ 构造子的语言中，是否可能取得同样的效率（即给出具有相同操作行为的良类型类编码）？#h(1fr) □
]
