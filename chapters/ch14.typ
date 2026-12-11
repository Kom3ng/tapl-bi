#import "../template.typ": *

#chapter("14", [Exceptions], [异常])

#bi[In Chapter 13 we saw how to extend the simple operational semantics of the pure simply typed lambda-calculus with mutable references and considered the effect of this extension on the typing rules and type safety proofs.][在第 13 章中，我们看到如何用可变引用扩展纯简单类型 lambda 演算的简单操作语义，并考察了这一扩展对定型规则与类型安全证明的影响。]

#bi[In this chapter, we treat another extension to our original computational model: raising and handling exceptions.][在本章中，我们讨论对最初计算模型的另一项扩展：异常的抛出与处理。]

#p2[Real-world programming is full of situations where a function needs to signal to its caller that it is unable to perform its task for some reason—because some calculation would involve a division by zero or an arithmetic overflow, a lookup key is missing from a dictionary, an array index went out of bounds, a file could not be found or opened, some disastrous event occurred such as the system running out of memory or the user killing the process, etc.][实际编程中充满了这样的情形：函数需要向它的调用者发出信号，表明它由于某种原因无法完成自己的任务——或是某项计算会导致除以零或算术溢出，或是字典中缺少查找键，或是数组下标越界，或是文件无法找到或打开，或是发生了某种灾难性事件，如系统内存耗尽或用户杀死了进程，等等。]

#bi[Some of these exceptional conditions can be signaled by making the function return a variant (or option), as we saw in §11.10.][其中一些异常状况可以通过让函数返回一个变体（或选项）来发出信号，正如我们在 §11.10 中所见。]

#bi[But in situations where the exceptional conditions are truly exceptional, we may not want to force every caller of our function to deal with the possibility that they may occur.][但在异常状况确实非同寻常的情形下，我们可能并不想强迫函数的每个调用者都去处理它们可能发生的可能性。]

#bi[Instead, we may prefer that an exceptional condition causes a direct transfer of control to an exception handler defined at some higher-level in the program—or indeed (if the exceptional condition is rare enough or if there is nothing that the caller can do anyway to recover from it) simply aborts the program.][相反，我们可能更希望异常状况把控制权直接转移给程序中某个更高层定义的异常处理器——或者（如果该异常状况足够罕见，或者调用者无论如何也无法从中恢复）干脆终止程序。]

#bi[We first consider the latter case (§14.1), where an exception is a whole-program abort, then add a mechanism for trapping and recovering from exceptions (§14.2), and finally refine both of these mechanisms to allow extra programmer-specified data to be passed between exception sites and handlers (§14.3).][我们先考虑后一种情形（§14.1），此时异常意味着整个程序的中止；然后加入捕获异常并从中恢复的机制（§14.2）；最后细化这两种机制，使程序员指定的额外数据能在异常发生处与处理器之间传递（§14.3）。]

#sec("14.1", [Raising Exceptions], [抛出异常])

#p2[Let us start by enriching the simply typed lambda-calculus with the simplest possible mechanism for signaling exceptions: a term $"error"$ that, when evaluated, completely aborts evaluation of the term in which it appears.][我们先为简单类型 lambda 演算加入最简单的异常信号机制：一个项 $"error"$，它在被求值时完全中止包含它的那个项的求值。]

#bi[Figure 14-1 details the needed extensions.][图 14-1 详细给出了所需的扩展。]

#block(breakable: false, width: 100%)[
  #align(center)[#text(size: 8.2pt)[$lambda_("→error")$#h(1.4em)$"Extends " lambda_arrow.r$ (9-1)]]
  #v(2pt)
  #fig("assets/fig/fig_p194_0.png", [Figure 14-1: Errors], [图 14-1：错误], 100)
]

#p2[The main design decision in writing the rules for $"error"$ is how to formalize “abnormal termination” in our operational semantics.][编写 $"error"$ 的规则时，主要的设计决策是如何在操作语义中形式化「非正常终止」。]

#bi[We adopt the simple expedient of letting $"error"$ itself be the result of a program that aborts.][我们采用一个简单的权宜做法：让 $"error"$ 本身成为中止的程序的结果。]

#bi[The rules $"E-AppErr1"$ and $"E-AppErr2"$ capture this behavior.][规则 $"E-AppErr1"$ 与 $"E-AppErr2"$ 刻画了这一行为。]

#bi[$"E-AppErr1"$ says that, if we encounter the term $"error"$ while trying to reduce the left-hand side of an application to a value, we should immediately yield $"error"$ as the result of the application.][$"E-AppErr1"$ 说的是：如果在把应用的左侧归约为值的过程中遇到了项 $"error"$，我们就应立即把 $"error"$ 作为该应用的结果返回。]

#bi[Similarly, $"E-AppErr2"$ says that, if we encounter an $"error"$ while we are working on reducing the argument of an application to a value, we should abandon work on the application and immediately yield $"error"$.][类似地，$"E-AppErr2"$ 说的是：如果在把应用的参数归约为值的过程中遇到了 $"error"$，我们就应放弃对该应用的处理，立即返回 $"error"$。]

#bi[Observe that we have not included $"error"$ in the syntax of values—only the syntax of terms.][请注意，我们没有把 $"error"$ 纳入值的语法——只纳入了项的语法。]

#bi[This guarantees that there will never be an overlap between the left-hand sides of the $"E-AppAbs"$ and $"E-AppErr2"$ rules—i.e., there is no ambiguity as to whether we should evaluate the term $(lambda x : "Nat" . 0) space "error"$ by performing the application (yielding $0$ as result) or aborting: only the latter is possible.][这保证了 $"E-AppAbs"$ 与 $"E-AppErr2"$ 两条规则的左侧永远不会重叠——也就是说，对于项 $(lambda x : "Nat" . 0) space "error"$，我们究竟应当执行应用（得到结果 $0$）还是中止，并不存在任何歧义：只可能是后者。]

#bi[Similarly, the fact that we used the metavariable $v_1$ (rather than $t_1$, ranging over arbitrary terms) in $"E-AppErr2"$ forces the evaluator to wait until the left-hand side of an application is reduced to a value before aborting it, even if the right-hand side is $"error"$.][类似地，我们在 $"E-AppErr2"$ 中使用元变量 $v_1$（而不是取值范围为任意项的 $t_1$），这一事实迫使求值器等到应用的左侧归约为值之后才中止它，即使右侧是 $"error"$ 也是如此。]

#bi[Thus, a term like $("fix" (lambda x : "Nat" . x)) space "error"$ will diverge instead of aborting.][因此，像 $("fix" (lambda x : "Nat" . x)) space "error"$ 这样的项会发散，而不是中止。]

#bi[These conditions ensure that the evaluation relation remains deterministic.][这些条件保证了求值关系仍然是确定性的。]

#p2[The typing rule $"T-Error"$ is also interesting.][定型规则 $"T-Error"$ 也很有意思。]

#bi[Since we may want to raise an exception in any context, the term $"error"$ form is allowed to have any type whatsoever.][由于我们可能想在任意上下文中抛出异常，因此允许形如 $"error"$ 的项具有任意类型。]

#bi[In $(lambda x : "Bool" . x) space "error"$ it has type $"Bool"$.][在 $(lambda x : "Bool" . x) space "error"$ 中，它具有类型 $"Bool"$。]

#bi[In $(lambda x : "Bool" . x) space ("error" space "true")$ it has type $"Bool" -> "Bool"$.][在 $(lambda x : "Bool" . x) space ("error" space "true")$ 中，它具有类型 $"Bool" -> "Bool"$。]

#bi[This flexibility in $"error"$'s type raises some difficulties in implementing a typechecking algorithm, since it breaks the property that every typable term in the language has a unique type (Theorem 9.3.3).][$"error"$ 类型的这种灵活性给类型检查算法的实现带来了一些困难，因为它破坏了「语言中每个可定型的项都具有唯一类型」这一性质（定理 9.3.3）。]

#bi[This can be dealt with in various ways.][这一点可以用多种方式处理。]

#bi[In a language with subtyping, we can assign $"error"$ the minimal type $"Bot"$ (see §15.4), which can be promoted to any other type as necessary.][在带子类型化的语言中，我们可以给 $"error"$ 赋予最小类型 $"Bot"$（参见 §15.4），在需要时可以把它提升为任何其他类型。]

#bi[In a language with parametric polymorphism (see Chapter 23), we can give $"error"$ the polymorphic type $forall X . X$, which can be instantiated to any other type.][在带参数多态的语言中（参见第 23 章），我们可以给 $"error"$ 赋予多态类型 $forall X . X$，它可以实例化为任何其他类型。]

#bi[Both of these tricks allow infinitely many possible types for $"error"$ to be represented compactly by a single type.][这两种技巧都能用单个类型紧凑地表示 $"error"$ 的无穷多个可能类型。]

#bi[#text(weight: "bold")[Exercise 14.1.1 [«]]: Wouldn’t it be simpler just to require the programmer to annotate $"error"$ with its intended type in each context where it is used? #h(1fr) □][#text(weight: "bold")[练习 14.1.1 [«]]：直接要求程序员在每个用到 $"error"$ 的上下文中用它想要的类型标注 $"error"$，岂不是更简单？#h(1fr) □]

#p2[The type preservation property for the language with exceptions is the same as always: if a term has type $T$ and we let it evaluate one step, the result still has type $T$.][带异常的语言的维型性性质与以往相同：若项具有类型 $T$，让它求值一步，结果仍然具有类型 $T$。]

#bi[The progress property, however, needs to be refined a little.][不过，可进性性质需要稍作细化。]

#bi[In its original form, it said that a well-typed program must evaluate to a value (or diverge).][在原来的形式中，它说的是良类型的程序必须求值得到一个值（或者发散）。]

#bi[But now we have introduced a non-value normal form, $"error"$, which can certainly be the result of evaluating a well-typed program.][但现在我们引入了一个非值的范式 $"error"$，它完全可能成为良类型程序的求值结果。]

#bi[We need to restate progress to allow for this.][我们需要重新表述可进性，以容许这种情况。]

#thm("Theorem", "定理", "14.1.2", [Progress], [可进性])

#bi[Suppose $t$ is a closed, well-typed normal form. Then either $t$ is a value or $t = "error"$. #h(1fr) □][设 $t$ 是闭的良类型范式。那么 $t$ 要么是值，要么 $t = "error"$。#h(1fr) □]

#sec("14.2", [Handling Exceptions], [处理异常])

#p2[The evaluation rules for $"error"$ can be thought of as “unwinding the call stack,” discarding pending function calls until the $"error"$ has propagated all the way to the top level.][$"error"$ 的求值规则可以看作「展开调用栈」：丢弃挂起的函数调用，直到 $"error"$ 一直传播到顶层。]

#bi[In real implementations of languages with exceptions, this is exactly what happens: the call stack consists of a set of activation records, one for each active function call; raising an exception causes activation records to be popped off the call stack until it becomes empty.][在带异常的语言的真实实现中，情况正是如此：调用栈由一组激活记录构成，每个活动的函数调用对应一条记录；抛出异常会使激活记录从调用栈中弹出，直到调用栈变空。]

#block(breakable: false, width: 100%)[
  #align(center)[#text(size: 8.2pt)[$lambda_("→error, try")$#h(1.4em)$"Extends " lambda_("→error")$ (14-1)]]
  #v(2pt)
  #fig("assets/fig/fig_p196_0.png", [Figure 14-2: Error handling], [图 14-2：错误处理], 100)
]

#p2[In most languages with exceptions, it is also possible to install exception handlers in the call stack.][在大多数带异常的语言中，还可以在调用栈中安装异常处理器。]

#bi[When an exception is raised, activation records are popped off the call stack until an exception handler is encountered, and evaluation then proceeds with this handler.][当异常被抛出时，激活记录会从调用栈中弹出，直到遇到一个异常处理器，随后求值便在该处理器处继续。]

#bi[In other words, the exception functions as a non-local transfer of control, whose target is the most recently installed exception handler (i.e., the nearest one on the call stack).][换言之，异常起着非局部控制转移的作用，其目标是最近安装的异常处理器（即调用栈上最近的那一个）。]

#p2[Our formulation of exception handlers, summarized in Figure 14-2, is similar to both ML and Java.][我们对异常处理器的表述汇总于图 14-2，它同时类似于 ML 与 Java 的做法。]

#bi[The expression $"try" t_1 "with" t_2$ means “return the result of evaluating $t_1$, unless it aborts, in which case evaluate the handler $t_2$ instead.”][表达式 $"try" t_1 "with" t_2$ 的意思是「返回 $t_1$ 的求值结果，除非它中止；这种情况下转而求值处理器 $t_2$」。]

#bi[The evaluation rule $"E-TryV"$ says that, when $t_1$ has been reduced to a value $v_1$, we may throw away the $"try"$, since we know now that it will not be needed.][求值规则 $"E-TryV"$ 说的是：当 $t_1$ 归约为值 $v_1$ 时，我们可以丢弃 try，因为现在已知不再需要它。]

#bi[$"E-TryError"$, on the other hand, says that, if evaluating $t_1$ results in $"error"$, then we should replace the $"try"$ with $t_2$ and continue evaluating from there.][另一方面，$"E-TryError"$ 说的是：如果 $t_1$ 的求值得到 $"error"$，那么我们应该用 $t_2$ 替换整个 try，并从那里继续求值。]

#bi[$"E-Try"$ tells us that, until $t_1$ has been reduced to either a value or $"error"$, we should just keep working on it and leave $t_2$ alone.][$"E-Try"$ 告诉我们：在 $t_1$ 归约为值或 $"error"$ 之前，我们应一直对它进行处理，而不去动 $t_2$。]

#p2[The typing rule for $"try"$ follows directly from its operational semantics.][try 的定型规则直接来自它的操作语义。]

#bi[The result of the whole $"try"$ can be either the result of the main body $t_1$ or else the result of the handler $t_2$; we simply need to require that these have the same type $T$, which is also the type of the $"try"$.][整个 try 的结果既可能是主体 $t_1$ 的结果，也可能是处理器 $t_2$ 的结果；我们只需要求二者具有相同的类型 $T$，这也就是 try 的类型。]

#bi[The type safety property and its proof remain essentially unchanged from the previous section.][类型安全性质及其证明与上一节基本相同。]

#sec("14.3", [Exceptions Carrying Values], [携带值的异常])

#p2[The mechanisms introduced in §14.1 and §14.2 allow a function to signal to its caller that “something unusual happened.”][§14.1 与 §14.2 引入的机制允许函数向其调用者发出信号，表明「发生了某种不寻常的事」。]

#bi[It is generally useful to send back some extra information about which unusual thing has happened, since the action that the handler needs to take—either to recover and try again or to present a comprehensible error message to the user—may depend on this information.][通常有用的是回送一些额外信息，说明发生的是哪种不寻常的事，因为处理器需要采取的行动——无论是恢复并重试，还是向用户呈现可理解的错误消息——可能取决于这些信息。]

#bi[Figure 14-3 shows how our basic exception handling constructs can be enriched so that each exception carries a value.][图 14-3 展示了如何充实我们基本的异常处理构造，使每个异常都携带一个值。]

#block(breakable: false, width: 100%)[
  #align(center)[#text(size: 8.2pt)[$lambda_("→exceptions")$#h(1.4em)$"Extends " lambda_arrow.r$ (9-1)]]
  #v(2pt)
  #fig("assets/fig/fig_p197_0.png", [Figure 14-3: Exceptions carrying values], [图 14-3：携带值的异常], 100)
]

#bi[The type of this value is written $T_"exn"$.][这个值的类型写作 $T_"exn"$。]

#bi[For the moment, we leave the precise nature of this type open; below, we discuss several alternatives.][目前我们先不固定这个类型的确切性质；下面我们会讨论几种备选方案。]

#p2[The atomic term $"error"$ is replaced by a term constructor $"raise" t$, where $t$ is the extra information that we want to pass to the exception handler.][原子项 $"error"$ 被项构造器 $"raise" t$ 取代，其中 $t$ 是我们想传给异常处理器的额外信息。]

#bi[The syntax of $"try"$ remains the same, but the handler $t_2$ in $"try" t_1 "with" t_2$ is now interpreted as a function that takes the extra information as an argument.][try 的语法保持不变，但 $"try" t_1 "with" t_2$ 中的处理器 $t_2$ 现在被解释为一个以该额外信息为参数的函数。]

#p2[The evaluation rule $"E-TryRaise"$ implements this behavior, taking the extra information carried by a $"raise"$ from the body $t_1$ and passing it to the handler $t_2$.][求值规则 $"E-TryRaise"$ 实现了这一行为：取出发自主体 $t_1$ 的 $"raise"$ 所携带的额外信息，并把它传给处理器 $t_2$。]

#bi[$"E-AppRaise1"$ and $"E-AppRaise2"$ propagate exceptions through applications, just like $"E-AppErr1"$ and $"E-AppErr2"$ in Figure 14-1.][$"E-AppRaise1"$ 与 $"E-AppRaise2"$ 让异常穿过应用传播，与图 14-1 中的 $"E-AppErr1"$ 与 $"E-AppErr2"$ 一样。]

#bi[Note, however, that these rules are allowed to propagate only exceptions whose extra information is a value; if we attempt to evaluate a $"raise"$ with extra information that itself requires some evaluation, these rules will block, forcing us to use $"E-Raise"$ to evaluate the extra information first.][但请注意，这些规则只允许传播额外信息为值的异常；如果我们试图求值一个其额外信息本身还需要求值的 $"raise"$，这些规则就会被阻塞，从而迫使我们先用 $"E-Raise"$ 求值该额外信息。]

#bi[$"E-RaiseRaise"$ propagates exceptions that may occur while we are evaluating the extra information that is to be sent along in some other exception.][$"E-RaiseRaise"$ 传播这样的异常：它们可能在我们求值将要随另一个异常一起发送的额外信息时发生。]

#bi[$"E-TryV"$ tells us that we can throw away a $"try"$ once its main body has reduced to a value, just as we did in §14.2.][$"E-TryV"$ 告诉我们：一旦 try 的主体归约为值，就可以丢弃该 try，正如我们在 §14.2 中所做的那样。]

#bi[$"E-Try"$ directs the evaluator to work on the body of a $"try"$ until it becomes either a value or a $"raise"$.][$"E-Try"$ 指示求值器一直处理 try 的主体，直到它成为值或 $"raise"$。]

#bi[The typing rules reflect these changes in behavior.][定型规则反映了这些行为上的变化。]

#bi[In $"T-Raise"$ we demand that the extra information has type $T_"exn"$; the whole $"raise"$ can then be given any type $T$ that may be required by the context.][在 $"T-Raise"$ 中，我们要求额外信息具有类型 $T_"exn"$；随后整个 $"raise"$ 可以被赋予上下文可能需要的任意类型 $T$。]

#bi[In $"T-Try"$, we check that the handler $t_2$ is a function that, given the extra information of type $T_"exn"$, yields a result of the same type as $t_1$.][在 $"T-Try"$ 中，我们检查处理器 $t_2$ 是一个函数：给定类型为 $T_"exn"$ 的额外信息，它产生与 $t_1$ 相同类型的结果。]

#p2[Finally, let us consider some alternatives for the type $T_"exn"$.][最后，让我们考虑 $T_"exn"$ 这个类型的一些备选方案。]

#p2[#text(weight: "bold")[1.] We can take $T_"exn"$ to be just $"Nat"$. This corresponds to the errno convention used, for example, by Unix operating system functions: each system call returns a numeric “error code,” with $0$ signaling success and other values reporting various exceptional conditions.][#text(weight: "bold")[1.] 可以直接取 $T_"exn"$ 为 $"Nat"$。这对应于例如 Unix 操作系统函数所使用的 errno 约定：每个系统调用返回一个数值「错误码」，其中 $0$ 表示成功，其他值报告各种异常状况。]

#p2[#text(weight: "bold")[2.] We can take $T_"exn"$ to be $"String"$, which avoids looking up error numbers in tables and allows exception-raising sites to construct more descriptive messages if they wish.][#text(weight: "bold")[2.] 可以取 $T_"exn"$ 为 $"String"$，这样可以避免在表格中查找错误号，并允许异常抛出点按自己的意愿构造更具描述性的消息。]

#bi[The cost of this extra flexibility is that error handlers may now have to parse these strings to find out what happened.][这种额外灵活性的代价是：错误处理器现在可能必须解析这些字符串，才能查明发生了什么。]

#p2[#text(weight: "bold")[3.] We can keep the ability to pass more informative exceptions while avoiding string parsing if we define $T_"exn"$ to be a variant type:][#text(weight: "bold")[3.] 如果我们把 $T_"exn"$ 定义为一个变体类型，就能在保留传递更具信息量的异常的同时避免字符串解析：]

#block(width: 100%, above: 0.45em, below: 0.45em)[#align(center)[$T_"exn" = ⟨ "divideByZero" : "Unit", "overflow" : "Unit", "fileNotFound" : "String", "fileNotReadable" : "String", ... ⟩$]]

#bi[This scheme allows a handler to distinguish between kinds of exceptions using a simple $"case"$ expression.][这一方案允许处理器用一个简单的 case 表达式区分不同种类的异常。]

#bi[Also, different exceptions can carry different types of additional information: exceptions like $"divideByZero"$ need no extra baggage, $"fileNotFound"$ can carry a string indicating which file was being opened when the error occurred, etc.][此外，不同的异常可以携带不同类型的附加信息：像 $"divideByZero"$ 这样的异常不需要任何额外的负担，$"fileNotFound"$ 则可以携带一个字符串，指明错误发生时正在打开哪个文件，等等。]

#bi[The problem with this alternative is that it is rather inflexible, demanding that we fix in advance the complete set of exceptions that can be raised by any program (i.e., the set of tags of the variant type $T_"exn"$).][这一备选方案的问题在于它相当不灵活：它要求我们事先固定任何程序可能抛出的全部异常集合（即变体类型 $T_"exn"$ 的标签集合）。]

#bi[This leaves no room for programmers to declare application-specific exceptions.][这就没有给程序员留下声明应用特有异常的空间。]

#p2[#text(weight: "bold")[4.] The same idea can be refined to leave room for user-defined exceptions by taking $T_"exn"$ to be an extensible variant type.][#text(weight: "bold")[4.] 把 $T_"exn"$ 取为可扩展变体类型，就能对同一想法加以改进，为用户定义的异常留出空间。]

#bi[ML adopts this idea, providing a single extensible variant type called $"exn"$.][ML 采用了这一想法，提供了一个称为 exn 的可扩展变体类型。]

#bi[The ML declaration $"exception" l "of" T$ can be understood, in the present setting, as “make sure that $l$ is different from any tag already present in the variant type $T_"exn"$, and from now on let $T_"exn"$ be $⟨ l_1 : T_1 ... l_n : T_n, l : T ⟩$, where $l_1 : T_1$ through $l_n : T_n$ were the possible variants before this declaration.”][ML 声明 $"exception" l "of" T$ 在目前的框架下可以理解为：「确保 $l$ 不同于变体类型 $T_"exn"$ 中已有的任何标签，并且从今以后令 $T_"exn"$ 为 $⟨ l_1 : T_1 ... l_n : T_n, l : T ⟩$，其中 $l_1 : T_1$ 到 $l_n : T_n$ 是该声明之前可能的各个变体。」]

#bi[The ML syntax for raising exceptions is $"raise" l(t)$, where $l$ is an exception tag defined in the current scope.][ML 中抛出异常的语法是 $"raise" l(t)$，其中 $l$ 是当前作用域中定义的异常标签。]

#bi[This can be understood as a combination of the tagging operator and our simple $"raise"$:][这可以理解为打标签运算符与我们简单的 $"raise"$ 的组合：]

#block(width: 100%, above: 0.45em, below: 0.45em)[#align(center)[$"raise" l(t) = "raise" (⟨ l = t ⟩ space "as" T_"exn")$]]

#bi[Similarly, the ML $"try"$ construct can be desugared using our simple $"try"$ plus a $"case"$.][类似地，ML 的 try 构造可以用我们简单的 try 加上一个 case 来脱糖。]

#block(width: 100%, above: 0.45em, below: 0.45em)[#align(center)[$
  "try" t "with" l(x) -> h = "try" t "with" \
  quad lambda e : T_"exn" . "case" e "of" \
  quad quad ⟨ l = x ⟩ => h \
  quad quad | "_" => "raise" e
$]]

#bi[The $"case"$ checks whether the exception that has been raised is tagged with $l$.][这个 case 检查被抛出的异常是否带有标签 $l$。]

#bi[If so, it binds the value carried by the exception to the variable $x$ and evaluates the handler $h$.][若是，它就把异常携带的值绑定到变量 $x$，并求值处理器 $h$。]

#bi[If not, it falls through to the else clause, which re-raises the exception.][若不是，它就落到 else 子句，重新抛出该异常。]

#bi[The exception will keep propagating (and perhaps being caught and re-raised) until it either reaches a handler that wants to deal with it, or else reaches the top level and aborts the whole program.][该异常会继续传播（也许还会被捕获并重新抛出），直到它到达某个愿意处理它的处理器，或者到达顶层并中止整个程序。]

#p2[#text(weight: "bold")[5.] Java uses classes instead of extensible variants to support user-defined exceptions.][#text(weight: "bold")[5.] Java 用类而不是可扩展变体来支持用户定义的异常。]

#bi[The language provides a built-in class $"Throwable"$; an instance of $"Throwable"$ or any of its subclasses can be used in a $"throw"$ (same as our $"raise"$) or $"try"..."catch"$ (same as our $"try"..."with"$) statement.][该语言提供了一个内置类 $"Throwable"$；$"Throwable"$ 或其任何子类的实例都可以用在 $"throw"$（等同于我们的 $"raise"$）或 $"try"..."catch"$（等同于我们的 $"try"..."with"$）语句中。]

#bi[New exceptions can be declared simply by defining new subclasses of $"Throwable"$.][只需定义 $"Throwable"$ 的新子类，就可以声明新的异常。]

#bi[There is actually a close correspondence between this exception-handling mechanism and that of ML.][这种异常处理机制与 ML 的机制之间其实有着密切的对应关系。]

#bi[Roughly speaking, an exception object in Java is represented at run time by a tag indicating its class (which corresponds directly to the extensible variant tag in ML) plus a record of instance variables (corresponding to the extra information labeled by this tag).][粗略地说，Java 中的异常对象在运行时刻由一个标明其所属类的标签（这直接对应于 ML 中的可扩展变体标签）加上一个实例变量记录（对应于由该标签标记的额外信息）来表示。]

#bi[Java exceptions go a little further than ML in a couple of respects.][Java 异常在两个方面比 ML 走得更远一些。]

#bi[One is that there is a natural partial order on exception tags, generated by the subclass ordering.][其一是异常标签上有一个由子类次序生成的天然偏序。]

#bi[A handler for the exception $l$ will actually trap all exceptions carrying an object of class $l$ or any subclass of $l$.][针对异常 $l$ 的处理器实际上会捕获所有携带类 $l$ 或其任何子类的对象的异常。]

#bi[Another is that Java distinguishes between exceptions (subclasses of the built-in class $"Exception"$—a subclass of $"Throwable"$), which application programs might want to catch and try to recover from, and errors (subclasses of $"Error"$—also a subclass of $"Throwable"$), which indicate serious conditions that should normally just terminate execution.][其二是 Java 区分了两类东西：异常（内置类 $"Exception"$ 的子类——$"Exception"$ 是 $"Throwable"$ 的子类），应用程序可能想捕获并尝试从中恢复；以及错误（$"Error"$ 的子类——$"Error"$ 也是 $"Throwable"$ 的子类），错误表示通常只应终止执行的严重状况。]

#bi[The key difference between the two lies in the typechecking rules, which demand that methods explicitly declare which exceptions (but not which errors) they might raise.][二者的关键差别在于类型检查规则：这些规则要求方法显式声明它们可能抛出哪些异常（但不包括哪些错误）。]

#bi[#text(weight: "bold")[Exercise 14.3.1 [«««]]: The encoding of exceptions in terms of variants that we discussed above is rather informal. Show how to make it precise. #h(1fr) □][#text(weight: "bold")[练习 14.3.1 [«««]]：上面我们讨论的用变体来编码异常的做法相当不正式。请说明如何把它精确化。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 14.3.2 [««««]]: We noted above that Java exceptions (those that are subclasses of $"Exception"$) are a bit more strictly controlled than exceptions in ML (or the ones we have defined here): every exception that might be raised by a method must be declared in the method’s type. Extend your solution to Exercise 14.3.1 so that the type of a function indicates not only its argument and result types, but also the set of exceptions that it may raise. Prove that your system is typesafe. #h(1fr) □][#text(weight: "bold")[练习 14.3.2 [««««]]：上面我们注意到，Java 的异常（即 $"Exception"$ 的那些子类）比 ML 中的异常（或我们这里定义的异常）受到更严格的控制：方法可能抛出的每个异常都必须在方法的类型中声明。请扩展你对练习 14.3.1 的解答，使函数的类型不仅指明其参数类型与结果类型，还指明它可能抛出的异常集合。证明你的系统是类型安全的。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 14.3.3 [«««]]: Many other control constructs can be formalized using techniques similar to the ones we have seen in this chapter. Readers familiar with the “call with current continuation” (call/cc) operator of Scheme (see Clinger, Friedman, and Wand, 1985; Kelsey, Clinger, and Rees, 1998; Dybvig, 1996; Friedman, Wand, and Haynes, 2001) may enjoy trying to formulate typing rules based on a type $"Cont" T$ of $T$-continuations—i.e., continuations that expect an argument of type $T$. #h(1fr) □][#text(weight: "bold")[练习 14.3.3 [«««]]：许多其他控制构造都可以用类似于本章所见的技术来形式化。熟悉 Scheme 的「以当前续延调用」（call/cc）运算符（见 Clinger、Friedman 与 Wand，1985；Kelsey、Clinger 与 Rees，1998；Dybvig，1996；Friedman、Wand 与 Haynes，2001）的读者，不妨尝试基于类型 $"Cont" T$（$T$-续延的类型，即期望一个类型为 $T$ 的参数的续延）来表述定型规则。#h(1fr) □]
