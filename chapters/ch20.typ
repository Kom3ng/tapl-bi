#import "../template.typ": *

#chapter("20", [Recursive Types], [递归类型])

// Typst 0.13 把 leading 从 text 移到了 par；模板 #code 仍向 text 传入 leading，
// 这里提供一个版式完全相同的本地替代，保证本章可独立编译（template.typ 未改动）。
#let code(lines) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em),
  breakable: false,
  text(font: mono-font, size: 8.2pt, {
    set par(leading: 0.5em)
    lines.map(l => l).join(linebreak())
  }),
)

#p2[We saw in §11.12 how to extend a simple type system to include a type constructor List(T) whose elements are lists with elements of type T.][我们在 §11.12 已经看到，如何扩展一个简单的类型系统，使它包含一个类型构造器 $"List"(T)$，其元素是以类型 $T$ 的元素构成的表。]

#bi[Lists are just one example of a large class of common structures—also including queues, binary trees, labeled trees, abstract syntax trees, etc.—that may grow to arbitrary size, but that have a simple, regular structure.][表只是一大类常见结构中的一个例子——这类结构还包括队列、二叉树、带标号的树、抽象语法树等——它们可以增长到任意大小，却具有简单而规则的结构。]

#bi[An element of $"List"("Nat")$, for example, is always either nil or else a pair (a “cons cell”) of a number and another $"List"("Nat")$.][例如，$"List"("Nat")$ 的元素总是要么为 nil，要么是由一个数另加一个 $"List"("Nat")$ 构成的序对（一个「cons 单元」）。]

#bi[Clearly, it does not make sense to provide every one of these structures as a separate, primitive language feature.][显然，把这些结构逐一作为独立的基本语言特性提供出来，是不合理的。]

#bi[Instead, we need a general mechanism with which they can be defined from simpler elements, as needed.][相反，我们需要一种通用机制，以便按需用更简单的元素把它们定义出来。]

#bi[This mechanism is called recursive types.][这种机制称为递归类型。]

#p2[Consider again the type of lists of numbers.][再来考虑数值表的类型。]

#bi[We can represent the fact that a list is either nil or a pair using the variant and tuple types defined in §11.10 and §11.7:][利用 §11.10 与 §11.7 中定义的变体类型与元组类型，我们可以把「一个表要么是 nil、要么是一个序对」这一事实表示出来：]

#code((
  "NatList = <nil:Unit, cons:{...,...}>;",
))

#bi[The data value carried by nil is trivial, since the nil tag itself already tells us everything that we need to know about an empty list.][nil 所携带的数据值是平凡的，因为 nil 标签本身已经告诉了我们关于空表所需要知道的一切。]

#bi[The value carried by the cons tag, on the other hand, is a pair consisting of a number and another list.][另一方面，cons 标签所携带的值是一个序对，由一个数和一个表构成。]

#bi[The first component of this pair has type $"Nat"$,][这个序对的第一个分量具有类型 $"Nat"$，]

#code((
  "NatList = <nil:Unit, cons: {Nat, ...}>;",
))

#bi[while the second component is a list of numbers—i.e., an element of the very type $"NatList"$ that we are defining:][而第二个分量是一个数值表——也就是说，它是我们正在定义的这个类型 $"NatList"$ 的一个元素：]

#code((
  "NatList = <nil:Unit, cons:{Nat,NatList}>;",
))

#bi[This equation is not just a simple definition—that is, we are not giving a new name to a phrase whose meaning we already understand—since the righthand side mentions the very name that we are in the process of defining.][这个等式并不只是一个简单的定义——也就是说，我们不是在给一个含义已经清楚的短语起新名字——因为等号右边提到了我们正在定义的那个名字本身。]

#bi[Instead, we can think of it as a specification of an infinite tree:][相反，我们可以把它看作对一棵无穷树的描述：]

#code((
  "{nil:Unit, cons:{Nat, NatList}}",
  "  ├─ nil  : Unit",
  "  └─ cons : {Nat, NatList}",
  "            ├─ Nat",
  "            └─ {nil:Unit, cons:{Nat, NatList}}",
  "                 ├─ nil  : Unit",
  "                 └─ cons : ...   (and so on, forever)",
))

#bi[The recursive equation specifying this infinite tree type is similar to the equation specifying the recursive factorial function on page 52.][刻画这个无穷树类型的递归方程，与第 52 页上刻画递归阶乘函数的那个方程相似。]

#bi[Here, as there, it is convenient to make this equation into a proper definition by moving the “loop” over to the right-hand side of the =.][与那里一样，这里方便的做法是把「循环」挪到等号右侧，从而把这个方程变成一个真正的定义。]

#bi[We do this by introducing an explicit recursion operator µ for types:][为此，我们为类型引入一个显式的递归算子 µ：]

#code((
  "NatList = µX. <nil:Unit, cons:{Nat,X}>;",
))

#bi[Intuitively, this definition is read, “Let NatList be the infinite type satisfying the equation $X = ⟨ "nil": "Unit", "cons": {"Nat", X} ⟩$.”][直观上，这个定义读作：「令 $"NatList"$ 为满足方程 $X = ⟨ "nil": "Unit", "cons": {"Nat", X} ⟩$ 的无穷类型。」]

#p2[We will see in §20.2 that there are actually two somewhat different ways of formalizing recursive types—the so-called equi-recursive and iso-recursive presentations—differing in the amount of help that the programmer is expected to give to the typechecker in the form of type annotations.][我们将在 §20.2 看到，递归类型实际上有两种颇不相同的形式化方式——即所谓等价递归（equi-recursive）与同构递归（iso-recursive）表述——它们的区别在于：期望程序员以类型标注的形式为类型检查器提供多少帮助。]

#bi[In the programming examples in the following section, we use the lighter equi-recursive presentation.][在下一节的编程例子中，我们采用较为轻便的等价递归表述。]

#sec("20.1", [Examples], [例子])

#thm("", "", "", [Lists], [表])

#p2[First, let's finish off the example of lists of numbers that we started above.][首先，我们把上面开始的数值表例子做完。]

#bi[To program with lists, we need a constant nil, a constructor cons for adding an element to the front of an existing list, an isnil operation that takes a list and returns a boolean, and destructors hd and tl for extracting the head and tail of a non-empty list.][要用表来编程，我们需要一个常量 nil、一个用于把元素加到已有表前面的构造器 cons、一个接收表并返回布尔值的 isnil 运算，以及用于取出非空表的头与尾的析构器 hd 与 tl。]

#bi[We defined all these as built-in operations in Figure 11-13; our job here is to build them from simpler parts.][我们在图 11-13 中把这一切都定义为内置运算；这里的任务是用更简单的部件把它们构造出来。]

#bi[The definitions of nil and cons follow directly from the definition of NatList as a two-field variant type.][nil 与 cons 的定义，直接来自把 $"NatList"$ 定义为二字段变体类型这一事实。]

#code((
  "nil = <nil=unit> as NatList;",
  "  ▶ nil : NatList",
  "cons = λn:Nat. λl:NatList. <cons={n,l}> as NatList;",
  "  ▶ cons : Nat → NatList → NatList",
))

#bi[(Recall from §11.10 that expressions of the form $⟨ l = t ⟩$ as $T$ are used to introduce values of variant types: the value $t$ is tagged with the label $l$ and “injected” into the variant type $T$.][（回忆 §11.10：形如 $⟨ l = t ⟩$ as $T$ 的表达式用于引入变体类型的值——值 $t$ 被打上标签 $l$，并被「注入」变体类型 $T$。]

#bi[Also, note that the typechecker here automatically “unfolds” the recursive type $"NatList"$ to the variant type $⟨ "nil": "Unit", "cons": {"Nat", "NatList"} ⟩$.)][另外注意，这里的类型检查器会自动把递归类型 $"NatList"$「展开」为变体类型 $⟨ "nil": "Unit", "cons": {"Nat", "NatList"} ⟩$。）]

#p2[The rest of the basic operations on lists involve testing their structure and extracting appropriate parts.][表上其余的基本运算都涉及检验表的结构并取出相应的部分。]

#bi[They are all implemented in terms of case.][它们全都用 case 实现。]

#code((
  "isnil = λl:NatList. case l of",
  "  <nil=u> ⇒ true",
  "  | <cons=p> ⇒ false;",
  "  ▶ isnil : NatList → Bool",
  "hd = λl:NatList. case l of <nil=u> ⇒ 0 | <cons=p> ⇒ p.1;",
  "  ▶ hd : NatList → Nat",
  "tl = λl:NatList. case l of <nil=u> ⇒ l | <cons=p> ⇒ p.2;",
  "  ▶ tl : NatList → NatList",
))

#bi[We've arbitrarily decided to define hd of an empty list to be 0 and tl of the empty list to be the empty list.][我们随意地规定：空表的 hd 为 $0$，空表的 tl 为空表。]

#bi[We might alternatively have raised exceptions in these cases.][在这些情形下，我们本来也可以改为抛出异常。]

#p2[We can use all these definitions together to write a recursive function that sums the elements of a list:][把所有这些定义合起来，我们就可以写出一个对表中元素求和的递归函数：]

#code((
  "sumlist = fix (λs:NatList→Nat. λl:NatList.",
  "  if isnil l then 0 else plus (hd l) (s (tl l)));",
  "  ▶ sumlist : NatList → Nat",
  "mylist = cons 2 (cons 3 (cons 5 nil));",
  "sumlist mylist;",
  "  ▶ 10 : Nat",
))

#bi[Note that, although NatList itself is an infinitely long type expression, all its elements are finite lists (because there is no way to use the pairing and tagging primitives or the call-by-value fix to build infinitely large structures).][注意，尽管 $"NatList"$ 本身是一个无穷长的类型表达式，它的所有元素却都是有限的表（因为无论是序对与标签这些基本构造，还是按值调用的 fix，都无法用来构造无穷大的结构）。]

#bi[#text(weight: "bold")[Exercise 20.1.1 [««]]: One presentation of labeled binary trees defines a tree to be either a leaf (with no label) or else an interior node with a numeric label and two child trees. Define a type NatTree and suitable operations for constructing, destructing, and testing trees. Write a function that performs a depth-first traversal of a tree and returns a list of the labels it finds. Use the fullequirec checker to test your code. #h(1fr) □][#text(weight: "bold")[练习 20.1.1 [««]]：带标号二叉树的一种表述把树定义为：要么是一个叶子（无标号），要么是一个带数值标号且有两棵子树的内部结点。请定义类型 $"NatTree"$ 以及用于构造、析构与检验树的适当运算。写一个对树作深度优先遍历、并返回所遇标号之表的函数。用 fullequirec 检查器检验你的代码。#h(1fr) □]

#thm("", "", "", [Hungry Functions], [饥饿函数])

#p2[Another example illustrating a somewhat trickier use of recursive types is a type of “hungry functions” that can accept any number of numeric arguments and always return a new function that is hungry for more:][另一个例子展示了递归类型更棘手一些的用法：一类「饥饿函数」，它们可以接受任意多个数值参数，并且总是返回一个仍然饥饿、想要更多参数的函数：]

#code((
  "Hungry = µA. Nat→A;",
))

#bi[An element of this type can be defined using the fix operator:][这个类型的元素可以用 fix 算子来定义：]

#code((
  "f = fix (λf: Nat→Hungry. λn:Nat. f);",
  "  ▶ f : Hungry",
  "f 0 1 2 3 4 5;",
  "  ▶ <fun> : Hungry",
))

#thm("", "", "", [Streams], [流])

#p2[A more useful variant of the Hungry type above is the type Stream of functions that can consume an arbitrary number of unit values, each time returning a pair of a number and a new stream.][上面 $"Hungry"$ 类型的一个更有用的变体是类型 $"Stream"$，其元素是能消费任意多个 unit 值的函数，每次都返回一个数和一个新流构成的序对。]

#code((
  "Stream = µA. Unit→{Nat,A};",
))

#bi[We can define two “destructors” for streams; if s is a stream, then hd s is the first number it returns when we pass it unit.][我们可以为流定义两个「析构器」；若 s 是一个流，则 hd s 就是把 unit 传给它时它返回的第一个数。]

#code((
  "hd = λs:Stream. (s unit).1;",
  "  ▶ hd : Stream → Nat",
))

#bi[Similarly, tl s is the new stream that we obtain when we pass unit to s.][类似地，tl s 就是把 unit 传给 s 时得到的新流。]

#code((
  "tl = λs:Stream. (s unit).2;",
  "  ▶ tl : Stream → Stream",
))

#bi[To construct a stream, we use fix as above:][要构造一个流，我们像上面那样使用 fix：]

#code((
  "upfrom0 = fix (λf: Nat→Stream. λn:Nat. λ_:Unit. {n,f (succ n)}) 0;",
  "  ▶ upfrom0 : Stream",
  "hd upfrom0;",
  "  ▶ 0 : Nat",
  "hd (tl (tl (tl upfrom0)));",
  "  ▶ 3 : Nat",
))

#bi[#text(weight: "bold")[Exercise 20.1.2 [Recommended, ««]]: Define a stream that yields successive elements of the Fibonacci sequence (1, 1, 2, 3, 5, 8, 13, . . . ). #h(1fr) □][#text(weight: "bold")[练习 20.1.2［推荐，««］]：定义一个流，依次给出斐波那契数列（1, 1, 2, 3, 5, 8, 13, ……）的各个元素。#h(1fr) □]

#p2[Streams can be further generalized to a simple form of processes—functions that accept a number and return a number and a new process.][流还可以进一步推广为一种简单的进程——接受一个数、返回一个数和一个新进程的函数。]

#code((
  "Process = µA. Nat→{Nat,A};",
))

#bi[For example, here is a process that, at each step, returns the sum of all the numbers it has been given so far:][例如，下面这个进程在每一步都返回它迄今收到的所有数之和：]

#code((
  "p = fix (λf: Nat→Process. λacc:Nat. λn:Nat.",
  "  let newacc = plus acc n in",
  "  {newacc, f newacc}) 0;",
  "  ▶ p : Process",
))

#bi[As we did for streams, we can define auxiliary functions for interacting with processes:][与处理流时一样，我们可以定义一些与进程交互的辅助函数：]

#code((
  "curr = λs:Process. (s 0).1;",
  "  ▶ curr : Process → Nat",
  "send = λn:Nat. λs:Process. (s n).2;",
  "  ▶ send : Nat → Process → Process",
))

#bi[If we send the process p the numbers 5, 3, and 20, the number it returns in response to the last interaction is 28.][若把数 5、3 与 20 依次送给进程 p，则它在最后一次交互中返回的数是 28。]

#code((
  "curr (send 20 (send 3 (send 5 p)));",
  "  ▶ 28 : Nat",
))

#thm("", "", "", [Objects], [对象])

#p2[A slight rearrangement of the last example gives us another familiar idiom of interacting with data: objects.][把上一个例子稍作重新安排，就得到另一种我们熟悉的数据交互惯用法：对象。]

#bi[For instance, here is the type of counter objects that keep track of a number and allow us to either query or increment it:][例如，下面是计数器对象的类型，这种对象记录一个数，并允许我们查询或增加它：]

#code((
  "Counter = µC. {get:Nat, inc:Unit→C};",
))

#bi[Note that our treatment of objects here is purely functional (like the one in Chapter 19 and unlike Chapter 18): sending a counter object the inc message does not cause this object to mutate its state internally; instead, the operation returns a new counter object with incremented internal state.][注意，我们这里对对象的处理是纯函数式的（像第 19 章那样，而与第 18 章不同）：向计数器对象发送 inc 消息并不会让该对象在内部改变自身状态；相反，该运算返回一个内部状态已递增的新计数器对象。]

#bi[The use of recursive types here allows us to specify that the returned object has exactly the same type as the original.][这里使用递归类型，使我们能够指明返回的对象与原来的对象具有完全相同的类型。]

#p2[The only difference between these objects and the processes discussed above is that an object is a recursively defined record (containing a function), whereas a process was a recursively defined function (returning a tuple).][这些对象与上面讨论的进程之间唯一的区别在于：对象是一个递归定义的记录（其中含有一个函数），而进程是一个递归定义的函数（返回一个元组）。]

#bi[The reason this change in point of view is useful is that we can extend our record to include more than one function—for example, a decrement operation:][这种视角的转变之所以有用，是因为我们可以扩展记录，使之包含不止一个函数——例如一个减一运算：]

#code((
  "Counter = µC. {get:Nat, inc:Unit→C, dec:Unit→C};",
))

#bi[To create a counter object, we use the fixed-point combinator, as we did above.][要创建一个计数器对象，我们像上面那样使用不动点组合子。]

#code((
  "c = let create = fix (λf: {x:Nat}→Counter. λs: {x:Nat}.",
  "  {get = s.x,",
  "   inc = λ_:Unit. f {x=succ(s.x)},",
  "   dec = λ_:Unit. f {x=pred(s.x)} })",
  "  in create {x=0};",
  "  ▶ c : Counter",
))

#bi[To invoke one of c's operations, we simply project out the appropriate field:][要调用 c 的某个运算，我们只需投影出相应的字段：]

#code((
  "c1 = c.inc unit;",
  "c2 = c1.inc unit;",
  "c2.get;",
  "  ▶ 2 : Nat",
))

#bi[#text(weight: "bold")[Exercise 20.1.3 [««]]: Extend the Counter type and the counter c above to include backup and reset operations (as we did in §18.7): invoking backup causes the counter to store its current value in a separate internal register; calling reset causes the counter's value to be reset to the value in this register. #h(1fr) □][#text(weight: "bold")[练习 20.1.3 [««]]：扩展上面的 $"Counter"$ 类型与计数器 c，使之包含 backup 与 reset 运算（如我们在 §18.7 中所做）：调用 backup 会让计数器把当前值存入一个单独的内部寄存器；调用 reset 则把计数器的值重置为该寄存器中的值。#h(1fr) □]

#thm("", "", "", [Recursive Values from Recursive Types], [由递归类型得到递归值])

#p2[A more surprising use of recursive types—and one that clearly reveals their expressive power—is a well-typed implementation of the fixed-point combinator.][递归类型一个更令人惊讶的用法——也清楚地揭示了它的表达力——是良类型的不动点组合子实现。]

#bi[For any type $T$, we can define a fixed-point constructor for functions on $T$ as follows.][对任意类型 $T$，我们都可以如下定义一个作用于 $T$ 上函数的不动点构造器。]

#code((
  "fixT = λf:T→T. (λx:(µA.A→T). f (x x)) (λx:(µA.A→T). f (x x));",
  "  ▶ fixT : (T→T) → T",
))

#bi[Note that, if we erase types, this term is precisely the untyped fixed point combinator that we saw on page 65.][注意，若抹去类型，这个项正是我们在第 65 页见过的无类型不动点组合子。]

#p2[The key trick here is using a recursive type to type the two occurrences of the subexpression x x.][这里的关键技巧，是用一个递归类型为两处出现的子表达式 x x 赋予类型。]

#bi[As we observed in Exercise 9.3.2, typing this term requires that $x$ have an arrow type whose domain is the type of $x$ itself.][正如我们在练习 9.3.2 中所观察到的，要给这个项定型，就要求 $x$ 具有一个箭头类型，其定义域正是 $x$ 自身的类型。]

#bi[Clearly, there is no finite type with this property, but the infinite type $mu A. A -> T$ does the job perfectly.][显然，没有任何有限类型具有这一性质，但无穷类型 $mu A. A -> T$ 完美地胜任。]

#p2[A corollary of this example is that the presence of recursive types breaks the strong normalization property: we can use the fixT combinator to write a well-typed term whose evaluation (when applied to unit) will diverge.][这个例子的一个推论是：递归类型的存在破坏了强规范化性质——我们可以用 $"fixT"$ 组合子写出一个良类型的项，其求值（作用于 unit 时）将会发散。]

#code((
  "divergeT = λ_:Unit. fixT (λx:T. x);",
  "  ▶ divergeT : Unit → T",
))

#bi[Moreover, since we can can obtain such terms for every type, it follows that every type in this system is inhabited, unlike $lambda ->$.][此外，既然对每个类型都能得到这样的项，可知在这个系统中每个类型都是可居留的，这与 $lambda ->$ 不同。]

#thm("", "", "", [Untyped Lambda-Calculus, Redux], [无类型 Lambda 演算，重访])

#p2[Perhaps the best illustration of the power of recursive types is the fact that we can embed the whole untyped lambda-calculus—in a well-typed way—into a statically typed language with recursive types.][递归类型威力最好的例证也许是：我们可以把整个无类型 lambda 演算以良类型的方式嵌入一门带递归类型的静态类型语言。]

#bi[Let $D$ be the following type:][令 $D$ 为如下类型：]

#code((
  "D = µX.X→X;",
))

#bi[Define an “injection function” lam mapping functions from $D$ to $D$ into elements of $D$ as follows:][如下定义一个「注入函数」lam，它把从 $D$ 到 $D$ 的函数映射为 $D$ 的元素：]

#code((
  "lam = λf:D→D. f as D;",
  "  ▶ lam : D",
))

#bi[To apply one element of $D$ to another, we simply unfold the type of the first, yielding a function, and apply this to the second:][要把 $D$ 的一个元素应用于另一个元素，我们只需展开第一个元素的类型，得到一个函数，再把它应用于第二个元素：]

#code((
  "ap = λf:D. λa:D. f a;",
  "  ▶ ap : D",
))

#bi[Now, suppose $M$ is a closed lambda-term involving just variables, abstractions, and applications.][现在，设 $M$ 是一个只涉及变量、抽象与应用的封闭 lambda 项。]

#bi[Then we can construct an element of $D$ representing $M$, written $M^star$, in a uniform way as follows:][那么我们可以按如下统一的方式构造出表示 $M$ 的 $D$ 的元素，记作 $M^star$：]

#align(center)[$
  x^star &= x \
  (lambda x . M)^star &= "lam" (lambda x : D . M^star) \
  (M space N)^star &= "ap" M^star N^star
$]

#bi[For example, here is the untyped fixed point combinator expressed as an element of $D$:][例如，下面是把无类型不动点组合子表示为 $D$ 的元素：]

#code((
  "fixD = lam (λf:D.",
  "  ap (lam (λx:D. ap f (ap x x)))",
  "     (lam (λx:D. ap f (ap x x))));",
  "  ▶ fixD : D",
))

#p2[This embedding of the pure lambda-calculus can be extended to include features such as numbers.][这一纯 lambda 演算的嵌入可以扩展，以包含数值之类的特性。]

#bi[We change the definition of $D$ to a variant type with one tag for numbers and one for functions:][我们把 $D$ 的定义改为一个变体类型，其中一个标签用于数，一个用于函数：]

#code((
  "D = µX. <nat:Nat, fn:X→X>;",
))

#bi[That is, an element of $D$ is either a number or a function from $D$ to $D$, tagged nat or fn, respectively.][也就是说，$D$ 的元素要么是一个数，要么是一个从 $D$ 到 $D$ 的函数，分别打上 nat 或 fn 标签。]

#bi[The implementation of the lam constructor is essentially the same as before:][lam 构造器的实现与之前基本相同：]

#code((
  "lam = λf:D→D. <fn=f> as D;",
  "  ▶ lam : (D→D) → D",
))

#bi[The implementation of ap, though, is different in an interesting way:][不过，ap 的实现以一种有趣的方式有所不同：]

#code((
  "ap = λf:D. λa:D.",
  "  case f of",
  "  <nat=n> ⇒ divergeD unit",
  "  | <fn=f> ⇒ f a;",
  "  ▶ ap : D → D → D",
))

#bi[Before we can apply f to a, we need to extract a function from f with a case.][在把 f 应用于 a 之前，我们需要先用一个 case 从 f 中取出一个函数。]

#bi[This forces us to specify how application behaves when f is not a function.][这就迫使我们指明：当 f 不是函数时，应用的行为如何。]

#bi[(In this example, we just diverge; we could also raise an exception.)][（在这个例子里，我们直接让它发散；我们也可以改为抛出异常。）]

#bi[Note how closely the tag-checking here resembles the run-time tag checking in an implementation of a dynamically typed language such as Scheme.][注意这里的标签检查，与 Scheme 之类动态类型语言的实现中的运行期标签检查何其相似。]

#bi[In this sense, typed computation may be said to “include” untyped or dynamically typed computation.][在这个意义上，可以说类型化计算「包含」了无类型或动态类型的计算。]

#p2[Similar tag checking is needed in order to define the successor function on elements of $D$:][要在 $D$ 的元素上定义后继函数，同样需要类似的标签检查：]

#code((
  "suc = λf:D. case f of",
  "  <nat=n> ⇒ (<nat=succ n> as D)",
  "  | <fn=f> ⇒ divergeD unit;",
  "  ▶ suc : D → D",
))

#bi[The injection of 0 into $D$ is trivial:][把 $0$ 注入 $D$ 是平凡的：]

#code((
  "zro = <nat=0> as D;",
  "  ▶ zro : D",
))

#bi[#text(weight: "bold")[Exercise 20.1.4 [«]]: Extend this encoding with booleans and conditionals, and encode the terms if false then 1 else 0 and if false then 1 else false as elements of $D$. What happens when we evaluate these terms? #h(1fr) □][#text(weight: "bold")[练习 20.1.4 [«]]：用布尔值与条件表达式扩展这一编码，并把项 if false then 1 else 0 与 if false then 1 else false 编码为 $D$ 的元素。求值这些项时会发生什么？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 20.1.5 [Recommended, ««]]: Extend the datatype $D$ to include records][#text(weight: "bold")[练习 20.1.5［推荐，««］]：扩展数据类型 $D$，使之包含记录]

#code((
  "D = µX. <nat:Nat, fn:X→X, rcd:Nat→X>;",
))

#bi[and implement record construction and field projection. For simplicity, use natural numbers as field labels—i.e., records are represented as functions from natural numbers to elements of $D$. Use the fullequirec checker to test your extension. #h(1fr) □][并实现记录的构造与字段投影。为简单起见，用自然数作为字段标签——即把记录表示为从自然数到 $D$ 的元素的函数。用 fullequirec 检查器检验你的扩展。#h(1fr) □]

#sec("20.2", [Formalities], [形式化])

#p2[In the literature on type systems, there are two basic approaches to recursive types.][在关于类型系统的文献中，处理递归类型有两种基本途径。]

#bi[The essential difference between them is captured in their response to a simple question: What is the relation between the type $mu X. T$ and its one-step unfolding?][二者的根本区别，体现在它们对一个简单问题的回答上：类型 $mu X. T$ 与它的一步展开之间是什么关系？]

#bi[For example, what is the relation between NatList and $⟨ "nil": "Unit", "cons": {"Nat", "NatList"} ⟩$?][例如，$"NatList"$ 与 $⟨ "nil": "Unit", "cons": {"Nat", "NatList"} ⟩$ 之间是什么关系？]

#fig("assets/fig/fig_p298_0.png", [Figure 20-1: Iso-recursive types ($lambda mu$)], [图 20-1：同构递归类型（$lambda mu$）], 100)

#p2[(1) The equi-recursive approach takes these two type expressions as definitionally equal—interchangeable in all contexts—since they stand for the same infinite tree.][（1）等价递归途径把这两个类型表达式视为定义上相等——在所有上下文中可以互换——因为它们代表同一棵无穷树。]

#bi[It is the typechecker's responsibility to make sure that a term of one type will be allowed as an argument to a function expecting the other, etc.][类型检查器的责任是确保：一个类型的项可以被允许作为期待另一类型的函数的参数，等等。]

#bi[The pleasant thing about the equi-recursive treatment is that allowing type expressions to be infinite is the only alteration to the declarative presentations of the systems we already understand.][等价递归处理令人愉快之处在于：允许类型表达式无穷，是对我们已经理解的系统之声明式表述所做的唯一改动。]

#bi[Existing definitions, safety theorems, and proofs remain unchanged, as long as they do not depend on induction on type expressions (which naturally no longer works).][现有的定义、安全性定理与证明都保持不变，只要它们不依赖于对类型表达式作归纳（这自然不再可行）。]

#bi[Of course, the implementation of equi-recursive types requires some work, since typechecking algorithms cannot work directly with infinite structures.][当然，等价递归类型的实现需要一些功夫，因为类型检查算法无法直接处理无穷结构。]

#bi[Exactly how this can be achieved is the topic of Chapter 21.][究竟如何做到这一点，是第 21 章的主题。]

#p2[(2) The iso-recursive approach, on the other hand, takes a recursive type and its unfolding as different, but isomorphic.][（2）另一方面，同构递归途径把递归类型与其展开视为不同但同构的。]

#bi[Formally, the unfolding of a recursive type $mu X. T$ is the type obtained by taking the body $T$ and replacing all occurrences of $X$ by the whole recursive type—i.e., using the standard notation for substitution, it is $[X |-> mu X. T] T$.][形式地，递归类型 $mu X. T$ 的展开，是取主体 $T$ 并把 $X$ 的所有出现替换为整个递归类型所得到的类型——即用标准的替换记号，它就是 $[X |-> mu X. T] T$。]

#bi[For example, the type NatList, i.e., $mu X. ⟨ "nil": "Unit", "cons": {"Nat", X} ⟩$, unfolds to][例如，类型 $"NatList"$，即 $mu X. ⟨ "nil": "Unit", "cons": {"Nat", X} ⟩$，展开为]

#align(center)[$
  ⟨ "nil": "Unit", "cons": {"Nat", mu X. ⟨ "nil": "Unit", "cons": {"Nat", X} ⟩} ⟩
$]

#bi[In a system with iso-recursive types, we introduce, for each recursive type $mu X. T$, a pair of functions][在同构递归类型的系统中，我们为每个递归类型 $mu X. T$ 引入一对函数]

#align(center)[$
  "unfold"_(mu X. T) : mu X. T -> [X |-> mu X. T] T \
  "fold"_(mu X. T) : [X |-> mu X. T] T -> mu X. T
$]

#bi[that “witness the isomorphism” by mapping values back and forth between the two types:][它们通过在两个类型之间来回映射值来「见证这个同构」：]

#align(center)[$
  mu X. T quad arrow.l.r^("unfold"_(mu X. T))_("fold"_(mu X. T)) quad [X |-> mu X. T] T
$]

#p2[The fold and unfold maps are provided as primitives by the language, as described in Figure 20-1.][fold 与 unfold 映射由语言作为基本构造提供，如图 20-1 所述。]

#bi[The fact that they form an isomorphism is captured by the evaluation rule E-UnfldFld, which annihilates a fold when it meets a corresponding unfold.][它们构成同构这一事实，由求值规则 E-UnfldFld 刻画：当一个 fold 遇到相应的 unfold 时就被消去。]

#bi[(The evaluation rule does not require the type annotations on the fold and the unfold to be the same, since we would have to invoke the typechecker at run time to verify such a constraint.][（该求值规则并不要求 fold 与 unfold 上的类型标注相同，因为若要验证这样的约束，我们就得在运行期调用类型检查器。]

#bi[However, in the evaluation of a well-typed program, these two type annotations will be equal whenever E-UnfldFld is applied.)][不过，在良类型程序的求值过程中，每当应用 E-UnfldFld 时，这两个类型标注都会是相同的。）]

#p2[Both approaches are widely used in both theoretical studies and programming language designs.][两种途径在理论研究和程序设计语言设计中都被广泛使用。]

#bi[The equi-recursive style is arguably more intuitive, but places stronger demands on the typechecker, which must effectively infer the points where fold and unfold annotations should occur.][等价递归风格可以说更直观，但对类型检查器提出了更高的要求：它必须实际推断出 fold 与 unfold 标注应当出现的位置。]

#bi[Moreover, the interactions between equi-recursive types and other advanced typing features such as bounded quantification and type operators can be quite complex, leading to significant theoretical difficulties (e.g. Ghelli, 1993; Colazzo and Ghelli, 1999) or even undecidable typechecking problems (Solomon, 1978).][此外，等价递归类型与有界量化、类型算子等其他高级定型特性之间的相互作用可能相当复杂，会导致重大的理论困难（如 Ghelli，1993；Colazzo 与 Ghelli，1999），甚至导致不可判定的类型检查问题（Solomon，1978）。]

#bi[The iso-recursive style is notationally somewhat heavier, requiring programs to be decorated with fold and unfold instructions wherever recursive types are used.][同构递归风格在记号上略重一些，要求在用到递归类型的地方都用 fold 与 unfold 指令装饰程序。]

#bi[In practice, however, these annotations can often be “hidden” by coalescing them with other annotations.][然而在实践中，这些标注常常可以通过与其他标注合并而被「隐藏」起来。]

#bi[In languages in the ML family, for example, every datatype definition implicitly introduces a recursive type.][例如，在 ML 家族的语言中，每个 datatype 定义都隐含地引入一个递归类型。]

#bi[Each use of one of the constructors to build a value of the datatype implicitly includes a fold, and each constructor appearing in a pattern match implicitly forces an unfold.][每次用某个构造器构造数据类型的值时，都隐含地包含一次 fold；而模式匹配中出现的每个构造器都隐含地强制一次 unfold。]

#bi[Similarly, in Java each class definition implicitly introduces a recursive type, and invoking a method on an object involves an implicit unfold.][类似地，在 Java 中每个类定义都隐含地引入一个递归类型，而在对象上调用方法则涉及一次隐含的 unfold。]

#bi[This felicitous overlap of mechanisms makes the iso-recursive style quite palatable in practice.][这种机制之间恰到好处的重合，使同构递归风格在实践中相当易于接受。]

#p2[For example, here is the NatList example in iso-recursive form.][例如，下面是同构递归形式的 $"NatList"$ 例子。]

#bi[First, it is convenient to define an abbreviation for the unfolded form of NatList:][首先，方便的做法是为 $"NatList"$ 的展开形式定义一个缩写：]

#code((
  "NLBody = <nil:Unit, cons:{Nat,NatList}>;",
))

#bi[Now, nil is defined by building a variant, of type NLBody, and then folding it up as a NatList; cons is similar.][现在，nil 的定义是：先构造一个类型为 $"NLBody"$ 的变体，再把它折叠成 $"NatList"$；cons 类似。]

#code((
  "nil = fold [NatList] (<nil=unit> as NLBody);",
  "cons = λn:Nat. λl:NatList. fold [NatList] <cons={n,l}> as NLBody;",
))

#bi[Conversely, the definitions of the isnil, hd, and tl operations need to take a NatList and consider it as a variant so that they can perform a case analysis on its tag.][反过来，isnil、hd 与 tl 这些运算的定义需要接收一个 $"NatList"$ 并把它看作变体，以便对其标签作情形分析。]

#bi[This is achieved by unfolding the argument l:][这是通过展开参数 l 来实现的：]

#code((
  "isnil = λl:NatList.",
  "  case unfold [NatList] l of",
  "  <nil=u> ⇒ true",
  "  | <cons=p> ⇒ false;",
  "hd = λl:NatList.",
  "  case unfold [NatList] l of",
  "  <nil=u> ⇒ 0",
  "  | <cons=p> ⇒ p.1;",
  "tl = λl:NatList.",
  "  case unfold [NatList] l of",
  "  <nil=u> ⇒ l",
  "  | <cons=p> ⇒ p.2;",
))

#bi[#text(weight: "bold")[Exercise 20.2.1 [Recommended, ««]]: Reformulate some of the other examples in §20.1 (in particular, the fixT example on page 273) with explicit fold and unfold annotations. Check them using the fullisorec checker. #h(1fr) □][#text(weight: "bold")[练习 20.2.1［推荐，««］]：用显式的 fold 与 unfold 标注重新表述 §20.1 中的另外一些例子（特别是第 273 页上的 $"fixT"$ 例子）。用 fullisorec 检查器检验它们。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 20.2.2 [«« 3]]: Sketch proofs of the progress and preservation theorems for the iso-recursive system. #h(1fr) □][#text(weight: "bold")[练习 20.2.2 [«« 3]]：为同构递归系统给出可进性与维型性定理的证明梗概。#h(1fr) □]

#sec("20.3", [Subtyping], [子类型化])

#p2[The final question that we need to address in this chapter concerns the combination of recursive types with the other major refinement of the simply typed lambda-calculus that we have seen so far—subtyping.][本章需要处理的最后一个问题，是递归类型与我们已经见过的简单类型 lambda 演算的另一项重大改进——子类型化——的结合。]

#bi[For example, supposing that the type Even is a subtype of Nat, what should be the relation between the types $mu X. "Nat" -> ("Even" times X)$ and $mu X. "Even" -> ("Nat" times X)$?][例如，假设类型 $"Even"$ 是 $"Nat"$ 的子类型，那么类型 $mu X. "Nat" -> ("Even" times X)$ 与 $mu X. "Even" -> ("Nat" times X)$ 之间应当是什么关系？]

#p2[The simplest way to think through such questions is to view them “in the limit”—i.e., using an equi-recursive treatment of recursive types.][思考这类问题最简单的办法，是「在极限处」看它们——即采用对递归类型的等价递归处理。]

#bi[In the present example, the elements inhabiting both types can be thought of as simple reactive processes (cf. page 271): given a number, they return another number plus a new process that is ready to receive a number, and so on.][在当前的例子里，居留于这两个类型中的元素都可以看作简单的反应式进程（参看第 271 页）：给定一个数，它们返回另一个数外加一个准备接收新数的新进程，如此继续。]

#bi[Processes belonging to the first type always yield even numbers and are capable of accepting arbitrary numbers.][属于第一个类型的进程总是给出偶数，并且能够接受任意的数。]

#bi[Those belonging to the second type yield arbitrary numbers, but expect always to be given even numbers.][属于第二个类型的进程给出任意的数，但总期待被给予偶数。]

#bi[The constraints both on what arguments the function must accept and on what results it may return are more demanding for the first type, so intuitively we expect the first to be a subtype of the second.][对函数必须接受什么参数、可以返回什么结果的约束，对第一个类型来说都更严格，因此直观上我们期待第一个类型是第二个类型的子类型。]

#bi[We can draw a picture summarizing these calculations as follows:][我们可以画一张图把这些计算总结如下：]

#block(width: 100%, above: 0.65em, below: 0.65em)[
  #grid(columns: (1fr, 30pt, 1fr), column-gutter: 7pt, row-gutter: 3pt,
    align: (right + horizon, center + horizon, left + horizon),
    [$mu X . "Nat" -> ("Even" times X)$], [$<:$], [$mu X . "Even" -> ("Nat" times X)$],
    [$"Nat"$], [$:>$], [$"Even"$],
    [$"Even" times X$], [$<:$], [$"Nat" times X$],
    [$dots.v$], [], [$dots.v$],
  )
]

#p2[Can this intuitive argument be made precise? Indeed it can, as we shall see in Chapter 21.][这个直观的论证能变得精确吗？确实可以，我们将在第 21 章看到。]

#sec("20.4", [Notes], [注记])

#p2[Recursive types in computer science go back at least to Morris (1968).][计算机科学中的递归类型至少可以追溯到 Morris（1968）。]

#bi[Basic syntactic and semantic properties (without subtyping) are collected in Cardone and Coppo (1991).][基本的语法与语义性质（不含子类型化）收集在 Cardone 与 Coppo（1991）中。]

#bi[Properties of infinite and regular trees are surveyed by Courcelle (1983).][无穷树与正则树的性质由 Courcelle（1983）作了综述。]

#bi[Basic syntactic and semantic properties of recursive types without subtyping were established in early papers by Huet (1976) and MacQueen, Plotkin, and Sethi (1986).][不带子类型化的递归类型的基本语法与语义性质，由 Huet（1976）以及 MacQueen、Plotkin 与 Sethi（1986）的早期论文建立。]

#bi[The relation between iso- and equirecursive systems was explored by Abadi and Fiore (1996).][同构递归系统与等价递归系统之间的关系由 Abadi 与 Fiore（1996）作了探讨。]

#bi[Additional citations on recursive types with subtyping can be found in §21.12.][关于带子类型化的递归类型的更多文献，可在 §21.12 中找到。]

#p2[Morris (1968, pp. 122–124) first observed that recursive types can be used to construct a well-typed fix operator for terms (§20.1).][Morris（1968，第 122–124 页）最先观察到，递归类型可用来为项构造一个良类型的 fix 算子（§20.1）。]

#p2[The two formulations of recursive types have been around since the earliest work in the area, but the pleasantly mnemonic terms iso-recursive and equirecursive are a recent coinage by Crary, Harper, and Puri (1999).][递归类型的这两种表述自该领域最早的工作起就已存在，但「同构递归」与「等价递归」这两个便于记忆的说法，是 Crary、Harper 与 Puri（1999）晚近的造词。]
