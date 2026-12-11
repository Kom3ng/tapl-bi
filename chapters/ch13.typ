#import "../template.typ": *

#chapter("13", [References], [引用])

#p2[So far, we have considered a variety of pure language features, including functional abstraction, basic types such as numbers and booleans, and structured types such as records and variants.][到目前为止，我们已经考察了多种纯语言特性，包括函数抽象、数值与布尔值这样的基本类型，以及记录与变体这样的结构化类型。]

#bi[These features form the backbone of most programming languages—including purely functional languages such as Haskell, “mostly functional” languages such as ML, imperative languages such as C, and object-oriented languages such as Java.][这些特性构成了大多数编程语言的骨干——包括 Haskell 这样的纯函数式语言、ML 这样的「大体函数式」语言、C 这样的命令式语言，以及 Java 这样的面向对象语言。]

#p2[Most practical programming languages also include various impure features that cannot be described in the simple semantic framework we have used so far.][大多数实用编程语言还包含各种不纯的特性，它们无法用我们迄今使用的简单语义框架来描述。]

#bi[In particular, besides just yielding results, evaluation of terms in these languages may assign to mutable variables (reference cells, arrays, mutable record fields, etc.), perform input and output to files, displays, or network connections, make non-local transfers of control via exceptions, jumps, or continuations, engage in inter-process synchronization and communication, and so on.][特别地，这些语言中项的求值除了得到结果之外，还可能给可变变量（引用单元、数组、可变记录字段等）赋值，对文件、显示器或网络连接进行输入输出，通过异常、跳转或续延进行非局部控制转移，参与进程间的同步与通信，等等。]

#bi[In the literature on programming languages, such “side effects” of computation are more generally referred to as computational effects.][在编程语言文献中，计算的这类「副作用」更一般地被称为计算效应。]

#p2[In this chapter, we’ll see how one sort of computational effect—mutable references—can be added to the calculi we have studied.][本章将说明如何把一类计算效应——可变引用——加入我们已经研究过的演算。]

#bi[The main extension will be dealing explicitly with a store (or heap).][主要的扩展是显式地处理存储（或堆）。]

#bi[This extension is straightforward to define; the most interesting part is the refinement we need to make to the statement of the type preservation theorem (13.5.3).][这个扩展定义起来很直接；最有意思的部分是我们需要对维型性定理（13.5.3）的陈述所作的细化。]

#bi[We consider another kind of effect—exceptions and non-local transfer of control—in Chapter 14.][我们将在第 14 章考虑另一类效应——异常与非局部控制转移。]

#sec("13.1", [Introduction], [引言])

#p2[Nearly every programming language provides some form of assignment operation that changes the contents of a previously allocated piece of storage.][几乎每种编程语言都提供某种形式的赋值操作，用来改变先前分配的一块存储的内容。]

#bi[In some languages—notably ML and its relatives—the mechanisms for namebinding and those for assignment are kept separate.][在某些语言中——尤其是 ML 及其亲属——名字绑定机制与赋值机制是分开的。]

#bi[We can have a variable $x$ whose value is the number 5, or a variable $y$ whose value is a reference (or pointer) to a mutable cell whose current contents is 5, and the difference is visible to the programmer.][我们可以有一个变量 $x$，其值是数 5；也可以有一个变量 $y$，其值是指向某个可变单元的引用（或指针），该单元的当前内容是 5；这一区别对程序员是可见的。]

#bi[We can add $x$ to another number, but not assign to it.][我们可以把 $x$ 加到另一个数上，但不能对它赋值。]

#bi[We can use $y$ directly to assign a new value to the cell that it points to (by writing $y := 84$), but we cannot use it directly as an argument to $"plus"$.][我们可以直接用 $y$ 给它所指的单元赋一个新值（写作 $y := 84$），但不能直接把 $y$ 用作 $"plus"$ 的参数。]

#bi[Instead, we must explicitly dereference it, writing $!y$ to obtain its current contents.][相反，我们必须显式地解引用它，写作 $!y$，以获得它的当前内容。]

#bi[In most other languages—in particular, in all members of the C family, including Java—every variable name refers to a mutable cell, and the operation of dereferencing a variable to obtain its current contents is implicit.][在大多数其他语言中——特别是 C 家族的所有成员，包括 Java——每个变量名都指向一个可变单元，而通过解引用变量获得其当前内容这一操作是隐式的。]

#p2[For purposes of formal study, it is useful to keep these mechanisms separate; our development in this chapter will closely follow ML’s model.][为了形式化研究，把这些机制分开是有益的；本章的展开将紧密遵循 ML 的模型。]

#bi[Applying the lessons learned here to C-like languages is a straightforward matter of collapsing some distinctions and rendering certain operations such as dereferencing implicit instead of explicit.][把这里得到的经验应用到类 C 语言是一件很直接的事：只需消去一些区分，并把解引用等某些操作从显式改为隐式。]

#subsec("", [Basics], [基本操作])

#bi[The basic operations on references are allocation, dereferencing, and assignment.][引用的基本操作是分配、解引用与赋值。]

#bi[To allocate a reference, we use the $"ref"$ operator, providing an initial value for the new cell.][要分配一个引用，我们使用 $"ref"$ 运算符，并为新单元提供一个初始值。]

#code("r = ref 5;\n▶ r : Ref Nat")

#bi[The response from the typechecker indicates that the value of $r$ is a reference to a cell that will always contain a number.][类型检查器的响应表明，$r$ 的值是一个引用，指向一个将始终存放数值的单元。]

#bi[To read the current value of this cell, we use the dereferencing operator $!$.][要读取该单元的当前值，我们使用解引用运算符 $!$。]

#code("!r;\n▶ 5 : Nat")

#bi[To change the value stored in the cell, we use the assignment operator.][要改变该单元中存储的值，我们使用赋值运算符。]

#code("r := 7;\n▶ unit : Unit")

#bi[(The result the assignment is the trivial unit value; see §11.2.)][（赋值的结果是平凡的 $"unit"$ 值；见 §11.2。）]

#bi[If we dereference $r$ again, we see the updated value.][如果我们再次解引用 $r$，就会看到更新后的值。]

#code("!r;\n▶ 7 : Nat")

#subsec("", [Side Effects and Sequencing], [副作用与顺序复合])

#bi[The fact that the result of an assignment expression is the trivial value $"unit"$ fits nicely with the sequencing notation defined in §11.3, allowing us to write][赋值表达式的结果是平凡值 $"unit"$，这一点与 §11.3 定义的顺序复合记号配合得很好，使我们能够写]

#code("(r:=succ(!r); !r);\n▶ 8 : Nat")

#bi[instead of the equivalent, but more cumbersome,][而不用下面这个等价但更笨拙的写法：]

#code("(λ_:Unit. !r) (r := succ(!r));\n▶ 9 : Nat")

#bi[to evaluate two expressions in order and return the value of the second.][以便按顺序求值两个表达式，并返回第二个表达式的值。]

#bi[Restricting the type of the first expression to $"Unit"$ helps the typechecker to catch some silly errors by permitting us to throw away the first value only if it is really guaranteed to be trivial.][把第一个表达式的类型限制为 $"Unit"$，有助于类型检查器捕捉一些愚蠢的错误：只有当第一个值确实保证平凡时，才允许把它丢弃。]

#p2[Notice that, if the second expression is also an assignment, then the type of the whole sequence will be $"Unit"$, so we can validly place it to the left of another `;` to build longer sequences of assignments:][注意，如果第二个表达式也是赋值，那么整个序列的类型就是 $"Unit"$，因此我们可以合法地把它放在另一个 `;` 的左边，从而构造更长的赋值序列：]

#code("(r:=succ(!r); r:=succ(!r); r:=succ(!r); r:=succ(!r); !r);\n▶ 13 : Nat")

#subsec("", [References and Aliasing], [引用与别名])

#bi[It is important to bear in mind the difference between the reference that is bound to $r$ and the cell in the store that is pointed to by this reference.][务必记住：绑定到 $r$ 的引用，与存储中该引用所指向的单元，是不同的东西。]

#code("r ──▶ ┌────┐\n      │ 13 │\n      └────┘")

#bi[If we make a copy of $r$, for example by binding its value to another variable $s$,][如果我们复制 $r$，例如把它的值绑定到另一个变量 $s$，]

#code("s = r;\n▶ s : Ref Nat")

#bi[what gets copied is only the reference (the arrow in the diagram), not the cell:][复制的只是引用（图中的箭头），而不是单元：]

#code("r ──┐\n    ├──▶ ┌────┐\ns ──┘    │ 13 │\n         └────┘")

#bi[We can verify this by assigning a new value into $s$][我们可以通过给 $s$ 赋一个新值来验证这一点：]

#code("s := 82;\n▶ unit : Unit")

#bi[and reading it out via $r$:][再通过 $r$ 把它读出来：]

#code("!r;\n▶ 82 : Nat")

#bi[The references $r$ and $s$ are said to be aliases for the same cell.][称引用 $r$ 与 $s$ 是同一单元的别名。]

#bi[#text(weight: "bold")[Exercise 13.1.1 [«]]: Draw a similar diagram showing the effects of evaluating the expressions $a = {"ref" 0, "ref" 0}$ and $b = (lambda x : "Ref" "Nat" . {x, x}) ("ref" 0)$. #h(1fr) □][#text(weight: "bold")[练习 13.1.1 [«]]：画出类似的图，说明求值表达式 $a = {"ref" 0, "ref" 0}$ 与 $b = (lambda x : "Ref" "Nat" . {x, x}) ("ref" 0)$ 的效果。#h(1fr) □]

#subsec("", [Shared State], [共享状态])

#bi[The possibility of aliasing can make programs with references quite tricky to reason about.][别名的可能性会使带引用的程序相当难以推理。]

#bi[For example, the expression $(r := 1; r := !s)$, which assigns 1 to $r$ and then immediately overwrites it with $s$’s current value, has exactly the same effect as the single assignment $r := !s$, unless we write it in a context where $r$ and $s$ are aliases for the same cell.][例如，表达式 $(r := 1; r := !s)$ 先把 1 赋给 $r$，随即又用 $s$ 的当前值覆盖它；除非我们把它写在 $r$ 与 $s$ 是同一单元别名的上下文中，否则它的效果与单条赋值 $r := !s$ 完全相同。]

#p2[Of course, aliasing is also a large part of what makes references useful.][当然，别名也是引用之所以有用的一个重要原因。]

#bi[In particular, it allows us to set up “implicit communication channels”—shared state—between different parts of a program.][特别地，它允许我们在程序的不同部分之间建立「隐式通信通道」——共享状态。]

#bi[For example, suppose we define a reference cell and two functions that manipulate its contents:][例如，假设我们定义一个引用单元和两个操作其内容的函数：]

#code("c = ref 0;\n▶ c : Ref Nat\nincc = λx:Unit. (c := succ (!c); !c);\n▶ incc : Unit → Nat\ndecc = λx:Unit. (c := pred (!c); !c);\n▶ decc : Unit → Nat")

#bi[Calling $"incc"$][调用 $"incc"$]

#code("incc unit;\n▶ 1 : Nat")

#bi[results in changes to $c$ that can be observed by calling $"decc"$:][会使 $c$ 发生变化，而调用 $"decc"$ 就能观察到这些变化：]

#code("decc unit;\n▶ 0 : Nat")

#bi[If we package $"incc"$ and $"decc"$ together into a record][如果我们把 $"incc"$ 与 $"decc"$ 打包成一个记录]

#code("o = {i = incc, d = decc};\n▶ o : {i:Unit→Nat, d:Unit→Nat}")

#bi[then we can pass this whole structure around as a unit and use its components to perform incrementing and decrementing operations on the shared piece of state in $c$.][那么我们就可以把这整个结构作为一个单元传来传去，并用它的各分量对 $c$ 中那块共享状态执行递增与递减操作。]

#bi[In effect, we have constructed a simple kind of object.][实际上，我们构造出了一种简单的对象。]

#bi[This idea is developed in detail in Chapter 18.][这一想法将在第 18 章详细展开。]

#subsec("", [References to Compound Types], [指向复合类型的引用])

#bi[A reference cell need not contain just a number: the primitives above allow us to create references to values of any type, including functions.][引用单元不必只存放数值：上面的基本构造允许我们创建指向任意类型值（包括函数）的引用。]

#bi[For example, we can use references to functions to give a (not very efficient) implementation of arrays of numbers, as follows.][例如，我们可以用指向函数的引用来给出数值数组的一种（效率不高的）实现，如下所示。]

#bi[Write $"NatArray"$ for the type $"Ref" ("Nat" -> "Nat")$.][用 $"NatArray"$ 表示类型 $"Ref" ("Nat" -> "Nat")$。]

#code("NatArray = Ref (Nat→Nat);")

#bi[To build a new array, we allocate a reference cell and fill it with a function that, when given an index, always returns 0.][要构造一个新数组，我们分配一个引用单元，并往里面填入一个函数；该函数在给定任意下标时总是返回 0。]

#code("newarray = λ_:Unit. ref (λn:Nat.0);\n▶ newarray : Unit → NatArray")

#bi[To look up an element of an array, we simply apply the function to the desired index.][要查找数组中的元素，我们只需把该函数应用于所需的下标。]

#code("lookup = λa:NatArray. λn:Nat. (!a) n;\n▶ lookup : NatArray → Nat → Nat")

#bi[The interesting part of the encoding is the update function.][这个编码中有意思的部分是更新函数。]

#bi[It takes an array, an index, and a new value to be stored at that index, and does its job by creating (and storing in the reference) a new function that, when it is asked for the value at this very index, returns the new value that was given to $"update"$, and on all other indices passes the lookup to the function that was previously stored in the reference.][它接收一个数组、一个下标以及一个要存到该下标处的新值，其工作方式是创建（并存入引用中）一个新函数：当被询问这个特定下标处的值时，该函数返回传给 $"update"$ 的新值；对于其他所有下标，则把查找转交给先前存储在该引用中的函数。]

#code("update = λa:NatArray. λm:Nat. λv:Nat.\n  let oldf = !a in\n  a := (λn:Nat. if equal m n then v else oldf n);\n▶ update : NatArray → Nat → Nat → Unit")

#bi[#text(weight: "bold")[Exercise 13.1.2 [« «]]: If we defined $"update"$ more compactly like this][#text(weight: "bold")[练习 13.1.2［« «］]：如果我们像下面这样更紧凑地定义 $"update"$，]

#code("update = λa:NatArray. λm:Nat. λv:Nat.\n  a := (λn:Nat. if equal m n then v else (!a) n);")

#bi[would it behave the same? #h(1fr) □][它的行为会一样吗？#h(1fr) □]

#p2[References to values containing other references can also be very useful, allowing us to define data structures such as mutable lists and trees.][指向包含其他引用的值的引用也可能非常有用，它们使我们能够定义可变表与树这样的数据结构。]

#bi[(Such structures generally also involve recursive types, which we introduce in Chapter 20.)][（这类结构通常还涉及递归类型，我们将在第 20 章引入递归类型。）]

#subsec("", [Garbage Collection], [垃圾回收])

#bi[A last issue that we should mention before we move on formalizing references is storage deallocation.][在继续形式化引用之前，最后要提的一个问题是存储释放。]

#bi[We have not provided any primitives for freeing reference cells when they are no longer needed.][我们没有提供任何用于在引用单元不再需要时释放它们的原语。]

#bi[Instead, like many modern languages (including ML and Java) we rely on the run-time system to perform garbage collection, collecting and reusing cells that can no longer be reached by the program.][相反，像许多现代语言（包括 ML 与 Java）一样，我们依靠运行时系统执行垃圾回收，回收并复用程序再也无法到达的单元。]

#bi[This is not just a question of taste in language design: it is extremely difficult to achieve type safety in the presence of an explicit deallocation operation.][这不仅仅是语言设计品味的问题：在存在显式释放操作的情况下，实现类型安全是极其困难的。]

#bi[The reason for this is the familiar dangling reference problem: we allocate a cell holding a number, save a reference to it in some data structure, use it for a while, then deallocate it and allocate a new cell holding a boolean, possibly reusing the same storage.][原因就是人们熟悉的悬空引用问题：我们分配一个存放数值的单元，在某数据结构中保存一个指向它的引用，使用一段时间后释放它，并分配一个存放布尔值的新单元，可能复用同一块存储。]

#bi[Now we can have two names for the same storage cell—one with type $"Ref" "Nat"$ and the other with type $"Ref" "Bool"$.][现在，同一个存储单元可以有两个名字——一个具有类型 $"Ref" "Nat"$，另一个具有类型 $"Ref" "Bool"$。]

#bi[#text(weight: "bold")[Exercise 13.1.3 [« «]]: Show how this can lead to a violation of type safety. #h(1fr) □][#text(weight: "bold")[练习 13.1.3［« «］]：说明这如何可能导致违反类型安全。#h(1fr) □]

#sec("13.2", [Typing], [定型])

#bi[The typing rules for $"ref"$, $:=$ and $!$ follow straightforwardly from the behaviors we have given them.][$"ref"$、$:=$ 与 $!$ 的定型规则直接来自我们为它们给出的行为。]

#rule-box(
  label: "T-Ref",
  premises: (([$Gamma tack t_1 : T_1$],),),
  conclusion: (([$Gamma tack "ref" t_1 : "Ref" T_1$],),),
)

#rule-box(
  label: "T-Deref",
  premises: (([$Gamma tack t_1 : "Ref" T_1$],),),
  conclusion: (([$Gamma tack !t_1 : T_1$],),),
)

#rule-box(
  label: "T-Assign",
  premises: (([$Gamma tack t_1 : "Ref" T_1$], [$Gamma tack t_2 : T_1$]),),
  conclusion: (([$Gamma tack t_1 := t_2 : "Unit"$],),),
)

#sec("13.3", [Evaluation], [求值])

#p2[A more subtle aspect of the treatment of references appears when we consider how to formalize their operational behavior.][引用的处理中更微妙的一面，出现在我们考虑如何形式化其操作行为的时候。]

#bi[One way to see why is to ask, “What should be the values of type $"Ref" T$?”][看出其中缘由的一个办法是问：「类型 $"Ref" T$ 的值应当是什么？」]

#bi[The crucial observation that we need to take into account is that evaluating a $"ref"$ operator should do something—namely, allocate some storage—and the result of the operation should be a reference to this storage.][我们必须考虑的关键观察是：求值 $"ref"$ 运算符应当做某件事——也就是分配一些存储——而该运算的结果应当是指向这块存储的一个引用。]

#bi[What, then, is a reference?][那么，引用是什么？]

#p2[The run-time store in most programming language implementations is essentially just a big array of bytes.][在大多数编程语言的实现中，运行时存储本质上只是一个大的字节数组。]

#bi[The run-time system keeps track of which parts of this array are currently in use; when we need to allocate a new reference cell, we allocate a large enough segment from the free region of the store (4 bytes for integer cells, 8 bytes for cells storing Floats, etc.), mark it as being used, and return the index (typically, a 32- or 64-bit integer) of the start of the newly allocated region.][运行时系统跟踪这个数组中哪些部分当前正在使用；当我们需要分配一个新的引用单元时，我们从存储的空闲区域分配一个足够大的片段（整数单元 4 字节，存放 $"Float"$ 的单元 8 字节，等等），把它标记为已使用，并返回新分配区域起始处的下标（通常是 32 位或 64 位整数）。]

#bi[These indices are references.][这些下标就是引用。]

#p2[For present purposes, there is no need to be quite so concrete.][就目前的目的而言，不需要如此具体。]

#bi[We can think of the store as an array of values, rather than an array of bytes, abstracting away from the different sizes of the run-time representations of different values.][我们可以把存储看作值的数组，而不是字节的数组，从而抽去不同值的运行时表示在大小上的差异。]

#bi[Furthermore, we can abstract away from the fact that references (i.e., indexes into this array) are numbers.][此外，我们还可以抽去「引用（即该数组中的下标）是数」这一事实。]

#bi[We take references to be elements of some uninterpreted set $L$ of store locations, and take the store to be simply a partial function from locations $l$ to values.][我们把引用看作某个未解释的存储位置集合 $L$ 中的元素，并把存储简单地看作从位置 $l$ 到值的部分函数。]

#bi[We use the metavariable $mu$ to range over stores.][我们用元变量 $mu$ 代表存储。]

#bi[A reference, then, is a location—an abstract index into the store.][于是，引用就是一个位置——存储中的一个抽象下标。]

#bi[We’ll use the word location instead of reference or pointer from now on to emphasize this abstract quality.][从现在起，我们将用「位置」一词代替「引用」或「指针」，以强调这种抽象性质。]

#p2[Next, we need to extend our operational semantics to take stores into account.][接下来，我们需要扩展操作语义，把存储考虑在内。]

#bi[Since the result of evaluating an expression will in general depend on the contents of the store in which it is evaluated, the evaluation rules should take not just a term but also a store as argument.][由于表达式的求值结果一般取决于求值时所处存储的内容，求值规则应当不仅以项、还以存储作为参数。]

#bi[Furthermore, since the evaluation of a term may cause side effects on the store that may affect the evaluation of other terms in the future, the evaluation rules need to return a new store.][此外，由于项的求值可能对存储产生副作用，而这些副作用又可能影响将来其他项的求值，求值规则还需要返回一个新的存储。]

#bi[Thus, the shape of the single-step evaluation relation changes from $t -> t'$ to $t | mu -> t' | mu'$, where $mu$ and $mu'$ are the starting and ending states of the store.][因此，单步求值关系的形状从 $t -> t'$ 变为 $t | mu -> t' | mu'$，其中 $mu$ 与 $mu'$ 分别是存储的起始与结束状态。]

#bi[In effect, we have enriched our notion of abstract machines, so that a machine state is not just a program counter (represented as a term), but a program counter plus the current contents of the store.][实际上，我们丰富了抽象机器的概念：机器状态不再只是一个程序计数器（表示为项），而是程序计数器加上存储的当前内容。]

#p2[To carry through this change, we first need to augment all of our existing evaluation rules with stores:][为了完成这一改变，我们首先需要用存储来扩充所有已有的求值规则：]

#rule-box(
  label: "E-AppAbs",
  premises: (),
  conclusion: (([$(lambda x : T_(11) . t_(12)) v_2 | mu -> [x |-> v_2] t_(12) | mu$],),),
)

#rule-box(
  label: "E-App1",
  premises: (([$t_1 | mu -> t'_1 | mu'$],),),
  conclusion: (([$t_1 t_2 | mu -> t'_1 t_2 | mu'$],),),
)

#rule-box(
  label: "E-App2",
  premises: (([$t_2 | mu -> t'_2 | mu'$],),),
  conclusion: (([$v_1 t_2 | mu -> v_1 t'_2 | mu'$],),),
)

#bi[Note that the first rule here returns the store $mu$ unchanged: function application, in itself, has no side effects.][注意，这里的第一条规则原样返回存储 $mu$：函数应用本身没有副作用。]

#bi[The other two rules simply propagate side effects from premise to conclusion.][另外两条规则只是把副作用从前提到结论传播下去。]

#p2[Next, we make a small addition to the syntax of our terms.][接下来，我们对项的语法作一点小补充。]

#bi[The result of evaluating a $"ref"$ expression will be a fresh location, so we need to include locations in the set of things that can be results of evaluation—i.e., in the set of values:][求值一个 $"ref"$ 表达式的结果将是一个新鲜位置，因此我们需要把位置纳入可以作为求值结果的东西之中——也就是纳入值的集合：]

#grammar((
  ([$v$], [$lambda x : T . t$ #h(1.1em) "abstraction value" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（抽象值）] \
            $"unit"$ #h(1.1em) "unit value" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（unit 值）] \
            $l$ #h(1.1em) "store location" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（存储位置）]]),
))

#bi[Since all values are also terms, this means that the set of terms should include locations.][由于所有值也都是项，这意味着项的集合也应当包含位置。]

#grammar((
  ([$t$], [$x$ #h(1.1em) "variable" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（变量）] \
            $lambda x : T . t$ #h(1.1em) "abstraction" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（抽象）] \
            $t space t$ #h(1.1em) "application" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（应用）] \
            $"unit"$ #h(1.1em) "constant unit" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（unit 常量）] \
            $"ref" t$ #h(1.1em) "reference creation" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（引用创建）] \
            $!t$ #h(1.1em) "dereference" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（解引用）] \
            $t := t$ #h(1.1em) "assignment" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（赋值）] \
            $l$ #h(1.1em) "store location" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（存储位置）]]),
))

#p2[Of course, making this extension to the syntax of terms does not mean that we intend programmers to write terms involving explicit, concrete locations: such terms will arise only as intermediate results of evaluation.][当然，对项语法作这一扩展，并不意味着我们打算让程序员书写含有显式具体位置的项：这样的项只会作为求值的中间结果出现。]

#bi[In effect, the term language in this chapter should be thought of as formalizing an intermediate language, some of whose features are not made available to programmers directly.][实际上，本章的项语言应当被看作在形式化一种中间语言，其中某些特性并不直接提供给程序员使用。]

#p2[In terms of this expanded syntax, we can state evaluation rules for the new constructs that manipulate locations and the store.][用这套扩充后的语法，我们可以为操作位置与存储的新构造陈述求值规则。]

#bi[First, to evaluate a dereferencing expression $!t_1$, we must first reduce $t_1$ until it becomes a value:][首先，要求值一个解引用表达式 $!t_1$，我们必须先把 $t_1$ 归约到一个值：]

#rule-box(
  label: "E-Deref",
  premises: (([$t_1 | mu -> t'_1 | mu'$],),),
  conclusion: (([$!t_1 | mu -> !t'_1 | mu'$],),),
)

#bi[Once $t_1$ has finished reducing, we should have an expression of the form $!l$, where $l$ is some location.][当 $t_1$ 归约完毕后，我们应当得到一个形如 $!l$ 的表达式，其中 $l$ 是某个位置。]

#bi[A term that attempts to dereference any other sort of value, such as a function or $"unit"$, is erroneous.][试图解引用任何其他种类的值（例如函数或 $"unit"$）的项都是错误的。]

#bi[The evaluation rules simply get stuck in this case.][在这种情况下，求值规则会直接停滞。]

#bi[The type safety properties in §13.5 assure us that well-typed terms will never misbehave in this way.][§13.5 的类型安全性质向我们保证，良类型的项绝不会以这种方式行为不端。]

#rule-box(
  label: "E-DerefLoc",
  premises: (([$mu (l) = v$],),),
  conclusion: (([$!l | mu -> v | mu$],),),
)

#p2[Next, to evaluate an assignment expression $t_1 := t_2$, we must first evaluate $t_1$ until it becomes a value (i.e., a location),][接下来，要求值一个赋值表达式 $t_1 := t_2$，我们必须先求值 $t_1$ 直到它成为一个值（即一个位置），]

#rule-box(
  label: "E-Assign1",
  premises: (([$t_1 | mu -> t'_1 | mu'$],),),
  conclusion: (([$t_1 := t_2 | mu -> t'_1 := t_2 | mu'$],),),
)

#bi[and then evaluate $t_2$ until it becomes a value (of any sort):][然后求值 $t_2$ 直到它成为一个值（任意种类的值）：]

#rule-box(
  label: "E-Assign2",
  premises: (([$t_2 | mu -> t'_2 | mu'$],),),
  conclusion: (([$v_1 := t_2 | mu -> v_1 := t'_2 | mu'$],),),
)

#bi[Once we have finished with $t_1$ and $t_2$, we have an expression of the form $l := v_2$, which we execute by updating the store to make location $l$ contain $v_2$:][当 $t_1$ 与 $t_2$ 都处理完毕后，我们得到形如 $l := v_2$ 的表达式；我们通过更新存储、使位置 $l$ 含有 $v_2$ 来执行它：]

#block(width: 100%, above: 0.55em, below: 0.55em)[
  #align(center)[$l := v_2 | mu -> "unit" | [l |-> v_2] mu$]
]

#bi[(The notation $[l |-> v_2] mu$ here means “the store that maps $l$ to $v_2$ and maps all other locations to the same thing as $mu$.”][（这里的记号 $[l |-> v_2] mu$ 表示「把 $l$ 映射到 $v_2$、并把所有其他位置映射到与 $mu$ 相同的值的存储」。]

#bi[Note that the term resulting from this evaluation step is just $"unit"$; the interesting result is the updated store.)][注意，这一求值步骤得到的项只是 $"unit"$；真正有意思的结果是更新后的存储。）]

#p2[Finally, to evaluate an expression of the form $"ref" t_1$, we first evaluate $t_1$ until it becomes a value:][最后，要求值形如 $"ref" t_1$ 的表达式，我们首先求值 $t_1$ 直到它成为一个值：]

#rule-box(
  label: "E-Ref",
  premises: (([$t_1 | mu -> t'_1 | mu'$],),),
  conclusion: (([$"ref" t_1 | mu -> "ref" t'_1 | mu'$],),),
)

#bi[Then, to evaluate the $"ref"$ itself, we choose a fresh location $l$ (i.e., a location that is not already part of the domain of $mu$) and yield a new store that extends $mu$ with the new binding $l |-> v_1$.][然后，为了求值 $"ref"$ 本身，我们选择一个新鲜位置 $l$（即尚未属于 $mu$ 的定义域的位置），并产生一个用新绑定 $l |-> v_1$ 扩充 $mu$ 的新存储。]

#rule-box(
  label: "E-RefV",
  premises: (([$l in.not "dom"(mu)$],),),
  conclusion: (([$"ref" v_1 | mu -> l | (mu, l |-> v_1)$],),),
)

#bi[The term resulting from this step is the name $l$ of the newly allocated location.][这一步骤得到的项就是新分配位置的名字 $l$。]

#p2[Note that these evaluation rules do not perform any kind of garbage collection: we simply allow the store to keep growing without bound as evaluation proceeds.][注意，这些求值规则不执行任何垃圾回收：我们只是允许存储随求值进行而无界增长。]

#bi[This does not affect the correctness of the results of evaluation (after all, the definition of “garbage” is precisely parts of the store that are no longer reachable and so cannot play any further role in evaluation), but it means that a naive implementation of our evaluator will sometimes run out of memory where a more sophisticated evaluator would be able to continue by reusing locations whose contents have become garbage.][这并不影响求值结果的正确性（毕竟，「垃圾」的定义正是存储中那些再也无法到达、因而无法在求值中继续起作用的部分），但它意味着：我们求值器的一个朴素实现有时会耗尽内存，而更精细的求值器则能通过复用内容已成垃圾的位置继续运行。]

#bi[#text(weight: "bold")[Exercise 13.3.1 [« « «]]: How might our evaluation rules be refined to model garbage collection?][#text(weight: "bold")[练习 13.3.1［« « «］]：我们的求值规则可以如何细化，以便为垃圾回收建模？]

#bi[What theorem would we then need to prove, to argue that this refinement is correct? #h(1fr) □][为了论证这一细化是正确的，我们需要证明什么定理？#h(1fr) □]

#sec("13.4", [Store Typings], [存储定型])

#p2[Having extended our syntax and evaluation rules to accommodate references, our last job is to write down typing rules for the new constructs—and, of course, to check that they are sound.][在扩展了语法与求值规则以容纳引用之后，我们最后一项工作是为这些新构造写下定型规则——当然，还要检查它们是可靠的。]

#bi[Naturally, the key question is, “What is the type of a location?”][自然，关键问题是：「一个位置具有什么类型？」]

#bi[When we evaluate a term containing concrete locations, the type of the result depends on the contents of the store that we start with.][当我们求值一个含有具体位置的项时，结果的类型取决于起始存储的内容。]

#bi[For example, if we evaluate the term $!l_2$ in the store $(l_1 |-> "unit", l_2 |-> "unit")$, the result is $"unit"$; if we evaluate the same term in the store $(l_1 |-> "unit", l_2 |-> lambda x : "Unit" . x)$, the result is $lambda x : "Unit" . x$.][例如，如果我们在存储 $(l_1 |-> "unit", l_2 |-> "unit")$ 中求值项 $!l_2$，结果是 $"unit"$；如果我们在存储 $(l_1 |-> "unit", l_2 |-> lambda x : "Unit" . x)$ 中求值同一个项，结果是 $lambda x : "Unit" . x$。]

#bi[With respect to the former store, the location $l_2$ has type $"Unit"$, and with respect to the latter it has type $"Unit" -> "Unit"$.][相对于前一个存储，位置 $l_2$ 具有类型 $"Unit"$；相对于后一个存储，它具有类型 $"Unit" -> "Unit"$。]

#bi[This observation leads us immediately to a first attempt at a typing rule for locations:][这一观察立刻把我们引向关于位置的一条初步定型规则：]

#rule-box(
  premises: (([$Gamma tack mu (l) : T_1$],),),
  conclusion: (([$Gamma tack l : "Ref" T_1$],),),
)

#bi[That is, to find the type of a location $l$, we look up the current contents of $l$ in the store and calculate the type $T_1$ of the contents.][也就是说，要找出位置 $l$ 的类型，我们在存储中查找 $l$ 的当前内容，并计算该内容的类型 $T_1$。]

#bi[The type of the location is then $"Ref" T_1$.][该位置的类型便是 $"Ref" T_1$。]

#p2[Having begun in this way, we need to go a little further to reach a consistent state.][这样开始之后，我们还需要再走一步，才能达到一致的状态。]

#bi[In effect, by making the type of a term depend on the store, we have changed the typing relation from a three-place relation (between contexts, terms, and types) to a four-place relation (between contexts, stores, terms, and types).][实际上，让项的类型依赖于存储，就把定型关系从三元关系（在上下文、项与类型之间）变成了四元关系（在上下文、存储、项与类型之间）。]

#bi[Since the store is, intuitively, part of the context in which we calculate the type of a term, let’s write this four-place relation with the store to the left of the turnstile: $Gamma | mu tack t : T$.][直观上，存储是我们计算项的类型时所处上下文的一部分，因此我们把这个四元关系写成把存储放在 $tack$ 左侧的形式：$Gamma | mu tack t : T$。]

#bi[Our rule for typing references now has the form][我们关于引用定型的规则现在形如]

#rule-box(
  premises: (([$Gamma | mu tack mu (l) : T_1$],),),
  conclusion: (([$Gamma | mu tack l : "Ref" T_1$],),),
)

#bi[and all the rest of the typing rules in the system are extended similarly with stores.][系统中其余所有定型规则也以类似方式用存储加以扩充。]

#bi[The other rules do not need to do anything interesting with their stores—just pass them from premise to conclusion.][其他规则不需要对存储做任何有趣的事——只需把它们从前提到结论传递下去。]

#p2[However, there are two problems with this rule.][不过，这条规则有两个问题。]

#bi[First, typechecking is rather inefficient, since calculating the type of a location $l$ involves calculating the type of the current contents $v$ of $l$.][第一，类型检查相当低效，因为计算位置 $l$ 的类型涉及计算 $l$ 的当前内容 $v$ 的类型。]

#bi[If $l$ appears many times in a term $t$, we will re-calculate the type of $v$ many times in the course of constructing a typing derivation for $t$.][如果 $l$ 在项 $t$ 中出现多次，那么在为 $t$ 构造定型推导的过程中，我们将多次重新计算 $v$ 的类型。]

#bi[Worse, if $v$ itself contains locations, then we will have to recalculate their types each time they appear.][更糟的是，如果 $v$ 本身含有位置，那么它们每出现一次，我们都得重新计算它们的类型。]

#bi[For example, if the store contains][例如，如果存储含有]

#block(width: 100%, above: 0.55em, below: 0.55em)[
  #align(center)[
    #stack(spacing: 3pt,
      [$ (l_1 |-> lambda x : "Nat" . 999,$],
      [$ l_2 |-> lambda x : "Nat" . (!l_1) x,$],
      [$ l_3 |-> lambda x : "Nat" . (!l_2) x,$],
      [$ l_4 |-> lambda x : "Nat" . (!l_3) x,$],
      [$ l_5 |-> lambda x : "Nat" . (!l_4) x), $],
    )
  ]
]

#bi[then calculating the type of $l_5$ involves calculating those of $l_4$, $l_3$, $l_2$, and $l_1$.][那么计算 $l_5$ 的类型就涉及计算 $l_4$、$l_3$、$l_2$ 与 $l_1$ 的类型。]

#p2[Second, the proposed typing rule for locations may not allow us to derive anything at all, if the store contains a cycle.][第二，如果存储含有环，所提出的位置定型规则可能根本不允许我们推导出任何东西。]

#bi[For example, there is no finite typing derivation for the location $l_2$ with respect to the store][例如，相对于存储]

#block(width: 100%, above: 0.55em, below: 0.55em)[
  #align(center)[
    #stack(spacing: 3pt,
      [$ (l_1 |-> lambda x : "Nat" . (!l_2) x,$],
      [$ l_2 |-> lambda x : "Nat" . (!l_1) x), $],
    )
  ]
]

#bi[since calculating a type for $l_2$ requires finding the type of $l_1$, which in turn involves $l_1$, etc.][位置 $l_2$ 没有有限的定型推导，因为计算 $l_2$ 的类型需要找出 $l_1$ 的类型，而这又涉及 $l_1$，如此等等。]

#bi[Cyclic reference structures do arise in practice (e.g., they can be used for building doubly linked lists), and we would like our type system to be able to deal with them.][循环引用结构在实践中确实会出现（例如，它们可用于构造双向链表），我们希望类型系统能够处理它们。]

#bi[#text(weight: "bold")[Exercise 13.4.1 [«]]: Can you find a term whose evaluation will create this particular cyclic store? #h(1fr) □][#text(weight: "bold")[练习 13.4.1 [«]]：你能找到一个项，其求值会创建这个特定的循环存储吗？#h(1fr) □]

#p2[Both of these problems arise from the fact that our proposed typing rule for locations requires us to recalculate the type of a location every time we mention it in a term.][这两个问题都源于：我们所提出的位置定型规则要求，每当我们在项中提到一个位置，就要重新计算它的类型。]

#bi[But this, intuitively, should not be necessary.][但直观上，这应当是不必要的。]

#bi[After all, when a location is first created, we know the type of the initial value that we are storing into it.][毕竟，当一个位置首次被创建时，我们知道存入其中的初始值的类型。]

#bi[Moreover, although we may later store other values into this location, those other values will always have the same type as the initial one.][此外，尽管我们以后可能把其他值存入这个位置，那些值也总是与初始值具有相同的类型。]

#bi[In other words, we always have in mind a single, definite type for every location in the store, which is fixed when the location is allocated.][换句话说，对于存储中的每个位置，我们心中总有一个单一而确定的类型，它在位置被分配时就固定下来。]

#bi[These intended types can be collected together as a store typing—a finite function mapping locations to types.][这些预期的类型可以汇集为一个存储定型——一个从位置到类型的有限函数。]

#bi[We’ll use the metavariable $Sigma$ to range over such functions.][我们用元变量 $Sigma$ 代表这类函数。]

#p2[Suppose we are given a store typing $Sigma$ describing the store $mu$ in which some term $t$ will be evaluated.][假设给定一个存储定型 $Sigma$，它描述某个项 $t$ 将在其中求值的存储 $mu$。]

#bi[Then we can use $Sigma$ to calculate the type of the result of $t$ without ever looking directly at $mu$.][那么我们就可以用 $Sigma$ 计算 $t$ 的结果类型，而无需直接查看 $mu$。]

#bi[For example, if $Sigma$ is $(l_1 |-> "Unit", l_2 |-> "Unit" -> "Unit")$, then we may immediately infer that $!l_2$ has type $"Unit" -> "Unit"$.][例如，如果 $Sigma$ 是 $(l_1 |-> "Unit", l_2 |-> "Unit" -> "Unit")$，那么我们可以立即推断 $!l_2$ 具有类型 $"Unit" -> "Unit"$。]

#bi[More generally, the typing rule for locations can be reformulated in terms of store typings like this:][更一般地，位置定型规则可以像下面这样用存储定型重新表述：]

#rule-box(
  label: "T-Loc",
  premises: (([$Sigma (l) = T_1$],),),
  conclusion: (([$Gamma | Sigma tack l : "Ref" T_1$],),),
)

#bi[Typing is again a four-place relation, but it is parameterized on a store typing rather than a concrete store.][定型再次成为四元关系，但它以存储定型而非具体存储为参数。]

#bi[The rest of the typing rules are analogously augmented with store typings.][其余定型规则也类似地用存储定型加以扩充。]

#p2[Of course, these typing rules will accurately predict the results of evaluation only if the concrete store used during evaluation actually conforms to the store typing that we assume for purposes of typechecking.][当然，只有当求值期间使用的具体存储确实符合我们为类型检查而假定的存储定型时，这些定型规则才能准确预测求值结果。]

#bi[This proviso exactly parallels the situation with free variables in all the calculi we have seen up to this point: the substitution lemma (9.3.8) promises us that, if $Gamma tack t : T$, then we can replace the free variables in $t$ with values of the types listed in $Gamma$ to obtain a closed term of type $T$, which, by the type preservation theorem (9.3.9) will evaluate to a final result of type $T$ if it yields any result at all.][这一附加条件与迄今所见所有演算中自由变量的情形完全平行：替换引理（9.3.8）向我们保证，若 $Gamma tack t : T$，则可以用类型与 $Gamma$ 中所列类型相符的值替换 $t$ 中的自由变量，得到一个类型为 $T$ 的闭项；由维型性定理（9.3.9），只要它产生结果，就会求值得到一个类型为 $T$ 的最终结果。]

#bi[We will see in §13.5 how to formalize an analogous intuition for stores and store typings.][我们将在 §13.5 看到如何为存储与存储定型形式化类似的直观。]

#p2[Finally, note that, for purposes of typechecking the terms that programmers actually write, we do not need to do anything tricky to guess what store typing we should use.][最后请注意，为了对程序员实际书写的项作类型检查，我们不需要任何技巧来猜测应当使用什么存储定型。]

#bi[As we remarked above, concrete location constants arise only in terms that are the intermediate results of evaluation; they are not in the language that programmers write.][正如上面所说，具体位置常量只出现在作为求值中间结果的项中；它们并不在程序员书写的语言里。]

#bi[Thus, we can simply typecheck the programmer’s terms with respect to the empty store typing.][因此，我们只需相对于空存储定型对程序员的项作类型检查。]

#bi[As evaluation proceeds and new locations are created, we will always be able to see how to extend the store typing by looking at the type of the initial values being placed in newly allocated cells; this intuition is formalized in the statement of the type preservation theorem below (13.5.3).][随着求值进行、新位置被创建，我们总能通过查看放入新分配单元的初始值的类型，看出如何扩充存储定型；这一直观在下文维型性定理（13.5.3）的陈述中被形式化。]

#p2[Now that we have dealt with locations, the typing rules for the other new syntactic forms are quite straightforward.][既然已经处理了位置，其他新语法形式的定型规则就相当直接了。]

#bi[When we create a reference to a value of type $T_1$, the reference itself has type $"Ref" T_1$.][当我们创建一个指向类型 $T_1$ 的值的引用时，该引用本身具有类型 $"Ref" T_1$。]

#rule-box(
  label: "T-Ref",
  premises: (([$Gamma | Sigma tack t_1 : T_1$],),),
  conclusion: (([$Gamma | Sigma tack "ref" t_1 : "Ref" T_1$],),),
)

#bi[Notice that we do not need to extend the store typing here, since the name of the new location will not be determined until run time, while $Sigma$ records only the association between already-allocated storage cells and their types.][注意，这里不需要扩充存储定型，因为新位置的名字要到运行时才能确定，而 $Sigma$ 只记录已分配存储单元与其类型之间的关联。]

#bi[Conversely, if $t_1$ evaluates to a location of type $"Ref" T_(11)$, then dereferencing $t_1$ is guaranteed to yield a value of type $T_(11)$.][反过来，如果 $t_1$ 求值得到一个类型为 $"Ref" T_(11)$ 的位置，那么解引用 $t_1$ 保证得到一个类型为 $T_(11)$ 的值。]

#rule-box(
  label: "T-Deref",
  premises: (([$Gamma | Sigma tack t_1 : "Ref" T_(11)$],),),
  conclusion: (([$Gamma | Sigma tack !t_1 : T_(11)$],),),
)

#bi[Finally, if $t_1$ denotes a cell of type $"Ref" T_(11)$, then we can store $t_2$ into this cell as long as the type of $t_2$ is also $T_(11)$:][最后，如果 $t_1$ 表示一个类型为 $"Ref" T_(11)$ 的单元，那么只要 $t_2$ 的类型也是 $T_(11)$，我们就可以把 $t_2$ 存入这个单元：]

#rule-box(
  label: "T-Assign",
  premises: (([$Gamma | Sigma tack t_1 : "Ref" T_(11)$], [$Gamma | Sigma tack t_2 : T_(11)$]),),
  conclusion: (([$Gamma | Sigma tack t_1 := t_2 : "Unit"$],),),
)

#bi[Figure 13-1 summarizes the typing rules (and the syntax and evaluation rules, for easy reference) for the simply typed lambda-calculus with references.][图 13-1 汇总了带引用的简单类型 lambda 演算的定型规则（以及语法与求值规则，以便查阅）。]

#fig("assets/fig/fig_p188_0.png", [Figure 13-1: References (extends $lambda arrow$ with Unit—9-1 and 11-2)], [图 13-1：引用（以 Unit 扩充 $lambda arrow$——图 9-1 与 11-2）], 92)

#fig("assets/fig/fig_p189_0.png", [Figure 13-1: References (continued)], [图 13-1：引用（续）], 96)

#pagebreak(weak: true)

#sec("13.5", [Safety], [类型安全])

#p2[Our final job in this chapter is to check that standard type safety properties continue to hold for the calculus with references.][本章最后一项工作，是检查标准的类型安全性质对带引用的演算是否仍然成立。]

#bi[The progress theorem (“well-typed terms are not stuck”) can be stated and proved almost as before (cf. 13.5.7); we just need to add a few straightforward cases to the proof, dealing with the new constructs.][可进性定理（「良类型的项不会停滞」）几乎可以像以前一样陈述和证明（参见 13.5.7）；我们只需在证明中增加几个直接的情形来处理新构造。]

#bi[The preservation theorem is a bit more interesting, so let’s look at it first.][维型性定理更有意思一些，所以我们先来看它。]

#p2[Since we have extended both the evaluation relation (with initial and final stores) and the typing relation (with a store typing), we need to change the statement of preservation to include these parameters.][既然我们同时扩展了求值关系（带有初始与最终存储）和定型关系（带有存储定型），就需要修改维型性定理的陈述，把这些参数包含进来。]

#bi[Clearly, though, we cannot just add stores and store typings without saying anything about how they are related.][不过，显然我们不能只是加上存储与存储定型，却对它们之间的关系只字不提。]

#block(width: 100%, above: 0.55em, below: 0.55em)[
  #grid(columns: (1fr, auto), column-gutter: 10pt,
    align: (center + horizon, right + horizon),
    stack(spacing: 3.5pt,
      [$"if" quad Gamma | Sigma tack t : T quad "and" quad t | mu -> t' | mu'$],
      [$"then" quad Gamma | Sigma tack t' : T$],
    ),
    text(size: 8pt, font: sans-font)[（错！）],
  )
]

#bi[If we typecheck with respect to some set of assumptions about the types of the values in the store and then evaluate with respect to a store that violates these assumptions, the result will be disaster.][如果我们相对于关于存储中值的类型的一组假定作类型检查，然后相对于一个违反这些假定的存储求值，结果将是灾难性的。]

#bi[The following requirement expresses the constraint we need.][下面的要求表达了我们所需的约束。]

#thm("Definition", "定义", "13.5.1", "", "")

#bi[A store $mu$ is said to be well typed with respect to a typing context $Gamma$ and a store typing $Sigma$, written $Gamma | Sigma tack mu$, if $"dom"(mu) = "dom"(Sigma)$ and $Gamma | Sigma tack mu (l) : Sigma (l)$ for every $l in "dom"(mu)$. #h(1fr) □][若 $"dom"(mu) = "dom"(Sigma)$，且对每个 $l in "dom"(mu)$ 都有 $Gamma | Sigma tack mu (l) : Sigma (l)$，则称存储 $mu$ 相对于类型上下文 $Gamma$ 与存储定型 $Sigma$ 是良类型的，写作 $Gamma | Sigma tack mu$。#h(1fr) □]

#bi[Intuitively, a store $mu$ is consistent with a store typing $Sigma$ if every value in the store has the type predicted by the store typing.][直观上，如果存储中每个值都具有存储定型所预测的类型，则称存储 $mu$ 与存储定型 $Sigma$ 一致。]

#bi[#text(weight: "bold")[Exercise 13.5.2 [« «]]: Can you find a context $Gamma$, a store $mu$, and two different store typings $Sigma_1$ and $Sigma_2$ such that both $Gamma | Sigma_1 tack mu$ and $Gamma | Sigma_2 tack mu$? #h(1fr) □][#text(weight: "bold")[练习 13.5.2［« «］]：你能找到一个类型上下文 $Gamma$、一个存储 $mu$ 以及两个不同的存储定型 $Sigma_1$ 与 $Sigma_2$，使得 $Gamma | Sigma_1 tack mu$ 与 $Gamma | Sigma_2 tack mu$ 都成立吗？#h(1fr) □]

#p2[We can now state something closer to the desired preservation property:][现在我们可以陈述一个更接近所需维型性性质的命题：]

#block(width: 100%, above: 0.55em, below: 0.55em)[
  #grid(columns: (1fr, auto), column-gutter: 10pt,
    align: (center + horizon, right + horizon),
    stack(spacing: 3.5pt,
      [$"if" quad Gamma | Sigma tack t : T$],
      [$t | mu -> t' | mu'$],
      [$Gamma | Sigma tack mu$],
      [$"then" quad Gamma | Sigma tack t' : T$],
    ),
    text(size: 8pt, font: sans-font)[（错得少些。）],
  )
]

#bi[This statement is fine for all of the evaluation rules except the allocation rule $"E-RefV"$.][除了分配规则 $"E-RefV"$ 之外，这个陈述对所有求值规则都成立。]

#bi[The problem is that this rule yields a store with a larger domain than the initial store, which falsifies the conclusion of the above statement: if $mu'$ includes a binding for a fresh location $l$, then $l$ cannot be in the domain of $Sigma$, and it will not be the case that $t'$ (which definitely mentions $l$) is typable under $Sigma$.][问题在于，这条规则产生的存储其定义域比初始存储更大，从而使上述陈述的结论不成立：如果 $mu'$ 包含一个新鲜位置 $l$ 的绑定，那么 $l$ 不可能在 $Sigma$ 的定义域中，于是 $t'$（它肯定提及 $l$）在 $Sigma$ 下不可定型。]

#p2[Evidently, since the store can increase in size during evaluation, we need to allow the store typing to grow as well.][显然，既然存储可以在求值过程中增大，我们也需要允许存储定型增长。]

#bi[This leads us to the final (correct) statement of the type preservation property:][这就引出了维型性性质的最终（正确）陈述：]

#thm("Theorem", "定理", "13.5.3", [Preservation], [维型性])

#block(width: 100%, above: 0.55em, below: 0.55em)[
  #align(center)[
    #stack(spacing: 3pt,
      [$"if" quad Gamma | Sigma tack t : T$],
      [$Gamma | Sigma tack mu$],
      [$t | mu -> t' | mu'$],
      [$"then, for some" quad Sigma' supset.eq Sigma ,$],
      [$Gamma | Sigma' tack t' : T$],
      [$Gamma | Sigma' tack mu'.$],
    )
  ]
]

#p2[Note that the preservation theorem merely asserts that there is some store typing $Sigma' supset.eq Sigma$ (i.e., agreeing with $Sigma$ on the values of all the old locations) such that the new term $t'$ is well typed with respect to $Sigma'$; it does not tell us exactly what $Sigma'$ is.][注意，维型性定理只断言存在某个存储定型 $Sigma' supset.eq Sigma$（即在所有旧位置的值上与 $Sigma$ 一致），使得新项 $t'$ 相对于 $Sigma'$ 是良类型的；它并没有告诉我们 $Sigma'$ 究竟是什么。]

#bi[It is intuitively clear, of course, that $Sigma'$ is either $Sigma$ or else it is exactly $(mu, l |-> T_1)$, where $l$ is a newly allocated location (the new element of the domain of $mu'$) and $T_1$ is the type of the initial value bound to $l$ in the extended store $(mu, l |-> v_1)$, but stating this explicitly would complicate the statement of the theorem without actually making it any more useful:][当然，直观上很清楚：$Sigma'$ 要么就是 $Sigma$，要么恰好是 $(mu, l |-> T_1)$，其中 $l$ 是新分配的位置（$mu'$ 的定义域中的新元素），$T_1$ 是扩充存储 $(mu, l |-> v_1)$ 中绑定到 $l$ 的初始值的类型；但把这一点明确写出来会使定理的陈述复杂化，却不会让它更有用：]

#bi[the weaker version above is already in the right form (because its conclusion implies its hypothesis) to “turn the crank” repeatedly and conclude that every sequence of evaluation steps preserves well-typedness.][上面较弱的版本形式已经正确（因为它的结论蕴含其前提），可以反复「转动曲柄」，从而断定求值的每一步序列都保持良类型性。]

#bi[Combining this with the progress property, we obtain the usual guarantee that “well-typed programs never go wrong.”][把它与可进性结合起来，我们就得到通常的保证：「良类型的程序永远不会出错。」]

#p2[To prove preservation, we need a few technical lemmas.][为了证明维型性，我们需要几条技术性引理。]

#bi[The first is an easy extension of the standard substitution lemma (9.3.8).][第一条是标准替换引理（9.3.8）的简单扩展。]

#thm("Lemma", "引理", "13.5.4", [Substitution], [替换])

#bi[If $Gamma, x : S | Sigma tack t : T$ and $Gamma | Sigma tack s : S$, then $Gamma | Sigma tack [x |-> s] t : T$. #h(1fr) □][若 $Gamma, x : S | Sigma tack t : T$ 且 $Gamma | Sigma tack s : S$，则 $Gamma | Sigma tack [x |-> s] t : T$。#h(1fr) □]

#bi[*Proof:* Just like Lemma 9.3.8. #h(1fr) □][*证明：*与引理 9.3.8 相同。#h(1fr) □]

#p2[The next states that replacing the contents of a cell in the store with a new value of appropriate type does not change the overall type of the store.][下一条引理说明：把存储中某个单元的内容替换为类型合适的新值，不会改变存储的整体类型。]

#thm("Lemma", "引理", "13.5.5", "", "")

#bi[If $Gamma | Sigma tack mu$, $Sigma (l) = T$, and $Gamma | Sigma tack v : T$, then $Gamma | Sigma tack [l |-> v] mu$. #h(1fr) □][若 $Gamma | Sigma tack mu$、$Sigma (l) = T$ 且 $Gamma | Sigma tack v : T$，则 $Gamma | Sigma tack [l |-> v] mu$。#h(1fr) □]

#bi[*Proof:* Immediate from the definition of $Gamma | Sigma tack mu$. #h(1fr) □][*证明：*直接由 $Gamma | Sigma tack mu$ 的定义可得。#h(1fr) □]

#p2[Finally, we need a kind of weakening lemma for stores, stating that, if a store is extended with a new location, the extended store still allows us to assign types to all the same terms as the original.][最后，我们需要一种关于存储的弱化引理，它说明：如果一个存储被一个新位置扩充，那么扩充后的存储仍然允许我们为与原来相同的所有项赋予类型。]

#thm("Lemma", "引理", "13.5.6", "", "")

#bi[If $Gamma | Sigma tack t : T$ and $Sigma' supset.eq Sigma$, then $Gamma | Sigma' tack t : T$. #h(1fr) □][若 $Gamma | Sigma tack t : T$ 且 $Sigma' supset.eq Sigma$，则 $Gamma | Sigma' tack t : T$。#h(1fr) □]

#bi[*Proof:* Easy induction. #h(1fr) □][*证明：*容易归纳可得。#h(1fr) □]

#p2[Now we can prove the main preservation theorem.][现在我们可以证明主要的维型性定理了。]

#bi[*Proof of 13.5.3:* Straightforward induction on evaluation derivations, using the lemmas above and the inversion property of the typing rules (a straightforward extension of 9.3.1). #h(1fr) □][*13.5.3 的证明：*对求值推导作直接归纳，使用上面的引理以及定型规则的反演性质（9.3.1 的直接扩展）。#h(1fr) □]

#p2[The statement of the progress theorem (9.3.5) must also be extended to take stores and store typings into account:][可进性定理（9.3.5）的陈述也必须扩展，以把存储与存储定型考虑在内：]

#thm("Theorem", "定理", "13.5.7", [Progress], [可进性])

#bi[Suppose $t$ is a closed, well-typed term (that is, $emptyset | Sigma tack t : T$ for some $T$ and $Sigma$).][设 $t$ 是一个闭的良类型项（即对某个 $T$ 与 $Sigma$ 有 $emptyset | Sigma tack t : T$）。]

#bi[Then either $t$ is a value or else, for any store $mu$ such that $emptyset | Sigma tack mu$, there is some term $t'$ and store $mu'$ with $t | mu -> t' | mu'$. #h(1fr) □][那么 $t$ 要么是值，要么对任意满足 $emptyset | Sigma tack mu$ 的存储 $mu$，都存在某个项 $t'$ 与存储 $mu'$，使得 $t | mu -> t' | mu'$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations, following the pattern of 9.3.5. (The canonical forms lemma, 9.3.4, needs two additional cases stating that all values of type $"Ref" T$ are locations and similarly for $"Unit"$.) #h(1fr) □][*证明：*对定型推导作直接归纳，遵循 9.3.5 的模式。（典范形式引理 9.3.4 需要增加两个情形，说明所有类型为 $"Ref" T$ 的值都是位置，对 $"Unit"$ 也类似。）#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 13.5.8 [Recommended, « « «]]: Is the evaluation relation in this chapter normalizing on well-typed terms?][#text(weight: "bold")[练习 13.5.8［推荐，« « «］]：本章的求值关系在良类型项上是否规范化（normalizing）？]

#bi[If so, prove it. If not, write a well-typed factorial function in the present calculus (extended with numbers and booleans). #h(1fr) □][若是，请证明；若不是，请在本演算中（扩充数值与布尔值后）写一个良类型的阶乘函数。#h(1fr) □]

#sec("13.6", [Notes], [注记])

#bi[The presentation in this chapter is adapted from a treatment by Harper (1994, 1996).][本章的表述改编自 Harper（1994，1996）的处理。]

#bi[An account in a similar style is given by Wright and Felleisen (1994).][Wright 与 Felleisen（1994）给出了风格类似的论述。]

#p2[The combination of references (or other computational effects) with MLstyle polymorphic type inference raises some quite subtle problems (cf. §22.7) and has received a good deal of attention in the research literature.][引用（或其他计算效应）与 ML 风格的多态类型推断相结合，会带来一些相当微妙的问题（参见 §22.7），并在研究文献中受到了大量关注。]

#bi[See Tofte (1990), Hoang et al. (1993), Jouvelot and Gifford (1991), Talpin and Jouvelot (1992), Leroy and Weis (1991), Wright (1992), Harper (1994, 1996), and the references cited there.][参见 Tofte（1990）、Hoang 等（1993）、Jouvelot 与 Gifford（1991）、Talpin 与 Jouvelot（1992）、Leroy 与 Weis（1991）、Wright（1992）、Harper（1994，1996）以及其中引用的参考文献。]

#p2[Static prediction of possible aliasing is a long-standing problem both in compiler implementation (where it is called alias analysis) and in programming language theory.][对可能出现的别名作静态预测，无论在编译器实现中（那里称为别名分析）还是在编程语言理论中，都是一个由来已久的问题。]

#bi[An influential early attempt by Reynolds (1978, 1989) coined the term syntactic control of interference.][Reynolds（1978，1989）早期的一次有影响的尝试创造了「干涉的语法控制」这一术语。]

#bi[These ideas have recently seen a burst of new activity—see O’Hearn et al. (1995) and Smith et al. (2000).][这些想法最近迎来了一阵新的研究热潮——参见 O’Hearn 等（1995）与 Smith 等（2000）。]

#bi[More general reasoning techniques for aliasing are discussed in Reynolds (1981) and Ishtiaq and O’Hearn (2001) and other references cited there.][关于别名的更一般的推理技术，在 Reynolds（1981）以及 Ishtiaq 与 O’Hearn（2001）等文献及其所引参考文献中有所讨论。]

#p2[A comprehensive discussion of garbage collection can be found in Jones and Lins (1996).][关于垃圾回收的全面讨论可见 Jones 与 Lins（1996）。]

#bi[A more semantic treatment is given by Morrisett et al. (1995).][Morrisett 等（1995）给出了更偏语义的处理。]

#epigraph[Find out the cause of this effect, \
Or rather say, the cause of this defect, \
For this effect defective comes by cause. \
—Hamlet II, ii, 101 \
The finger pointing at the moon is not the moon. \
—Buddhist saying][
  查明这一结果的原因，\
  或者不如说，查明这一缺陷的原因，\
  因为这有缺陷的结果必有其来由。\
  ——《哈姆雷特》第二幕第二场，第 101 行\
  指月之指，并非月。\
  ——佛家语
]
