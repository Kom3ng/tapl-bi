#import "../template.typ": *

#chapter("5", [The Untyped Lambda-Calculus], [无类型 Lambda 演算])

#bi[This chapter reviews the definition and some basic properties of the untyped or pure lambda-calculus, the underlying “computational substrate” for most of the type systems described in the rest of the book.][本章回顾无类型（或纯）lambda 演算的定义与一些基本性质。它是本书其余部分所描述的大多数类型系统底层的「计算基质」。]

#epigraph[In the mid 1960s, Peter Landin observed that a complex programming language can be understood by formulating it as a tiny core calculus capturing the language’s essential mechanisms, together with a collection of convenient derived forms whose behavior is understood by translating them into the core (Landin 1964, 1965, 1966; also see Tennent 1981). The core language used by Landin was the lambda-calculus, a formal system invented in the 1920s by Alonzo Church (1936, 1941), in which all computation is reduced to the basic operations of function definition and application. Following Landin’s insight, as well as the pioneering work of John McCarthy on Lisp (1959, 1981), the lambda-calculus has seen widespread use in the specification of programming language features, in language design and implementation, and in the study of type systems. Its importance arises from the fact that it can be viewed simultaneously as a simple programming language in which computations can be described and as a mathematical object about which rigorous statements can be proved.][
  20 世纪 60 年代中期，Peter Landin 观察到，要理解一门复杂的程序设计语言，可以把它表述为一个微小的核心演算，由该语言的基本机制以及一组方便的派生形式构成，而派生形式的行为则通过把它们翻译到核心演算来理解（Landin 1964, 1965, 1966；另见 Tennent 1981）。Landin 使用的核心语言就是 lambda 演算——Alonzo Church 在 20 世纪 20 年代发明的一个形式系统（Church 1936, 1941），其中一切计算都归结为函数定义与函数应用这两种基本操作。沿着 Landin 的洞见以及 John McCarthy 在 Lisp 上的开创性工作（1959, 1981），lambda 演算被广泛用于程序设计语言特性的规格说明、语言设计与实现，以及类型系统的研究。它的重要性来自这样一个事实：它既可以被视为一门描述计算的简单程序设计语言，又可以被视为一个能对之证明严格命题的数学对象。
]

#p2[The lambda-calculus is just one of a large number of core calculi that have been used for similar purposes.][lambda 演算只是众多用于类似目的的核心演算之一。]

#bi[The pi-calculus of Milner, Parrow, and Walker (1992, 1991) has become a popular core language for defining the semantics of message-based concurrent languages, while Abadi and Cardelli’s object calculus (1996) distills the core features of object-oriented languages.][Milner、Parrow 与 Walker（1992, 1991）的 pi 演算已成为定义基于消息的并发语言语义的流行核心语言，而 Abadi 与 Cardelli 的对象演算（1996）则提炼了面向对象语言的核心特性。]

#bi[Most of the concepts and techniques that we will develop for the lambda-calculus can be transferred quite directly to these other calculi.][我们为 lambda 演算发展的多数概念与技术都可以相当直接地迁移到这些演算。]

#bi[One case study along these lines is developed in Chapter 19.][第 19 章给出了一个沿此路线的案例研究。]

#bi[The lambda-calculus can be enriched in a variety of ways.][lambda 演算可以通过多种方式扩充。]

#bi[First, it is often convenient to add special concrete syntax for features like numbers, tuples, records, etc., whose behavior can already be simulated in the core language.][首先，为数字、元组、记录等特性添加专门的具体语法往往很方便，而这些特性的行为已经可以在核心语言中模拟。]

#bi[More interestingly, we can add more complex features such as mutable reference cells or nonlocal exception handling, which can be modeled in the core language only by using rather heavy translations.][更有意思的是，我们可以加入更复杂的特性，例如可变引用单元或非局部异常处理；这些特性只有借助相当繁重的翻译才能在核心语言中建模。]

#bi[Such extensions lead eventually to languages such as ML (Gordon, Milner, and Wadsworth, 1979; Milner, Tofte, and Harper, 1990; Weis, Aponte, Laville, Mauny, and Suárez, 1989; Milner, Tofte, Harper, and MacQueen, 1997), Haskell (Hudak et al., 1992), or Scheme (Sussman and Steele, 1975; Kelsey, Clinger, and Rees, 1998).][这样的扩充最终导向 ML（Gordon, Milner, and Wadsworth, 1979; Milner, Tofte, and Harper, 1990; Weis, Aponte, Laville, Mauny, and Suárez, 1989; Milner, Tofte, Harper, and MacQueen, 1997）、Haskell（Hudak et al., 1992）或 Scheme（Sussman and Steele, 1975; Kelsey, Clinger, and Rees, 1998）之类的语言。]

#bi[As we shall see in later chapters, extensions to the core language often involve extensions to the type system as well.][正如后面各章将要看到的，对核心语言的扩充往往也伴随着对类型系统的扩充。]

#sec("5.1", [Basics], [基础])

#p2[Procedural (or functional) abstraction is a key feature of essentially all programming languages.][过程式（或函数式）抽象几乎是所有程序设计语言的核心特性。]

#bi[Instead of writing the same calculation over and over, we write a procedure or function that performs the calculation generically, in terms of one or more named parameters, and then instantiate this function as needed, providing values for the parameters in each case.][我们不必一遍又一遍地写同样的计算，而是写一个过程或函数，用一个或多个具名参数来一般地完成该计算，然后在需要时实例化这个函数，为参数提供具体的值。]

#bi[For example, it is second nature for a programmer to take a long and repetitive expression like][例如，程序员会习以为常地把下面这个冗长重复的表达式]

#rule-box(conclusion: ([$(5 * 4 * 3 * 2 * 1) + (7 * 6 * 5 * 4 * 3 * 2 * 1) - (3 * 2 * 1)$],))

#bi[and rewrite it as $"factorial"(5) + "factorial"(7) - "factorial"(3)$, where:][改写成 $"factorial"(5) + "factorial"(7) - "factorial"(3)$，其中：]

#rule-box(conclusion: ([$"factorial"(n) = "if" n = 0 "then" 1 "else" n * "factorial"(n - 1)$],))

#bi[For each nonnegative number $n$, instantiating the function $"factorial"$ with the argument $n$ yields the factorial of $n$ as result.][对每个非负整数 $n$，用参数 $n$ 实例化函数 $"factorial"$，得到的结果就是 $n$ 的阶乘。]

#bi[If we write “$lambda n. dots$” as a shorthand for “the function that, for each $n$, yields ...,” we can restate the definition of $"factorial"$ as:][若把「$lambda n. dots$」用作「对每个 $n$ 都给出 …… 的函数」的简写，我们就可以把 $"factorial"$ 的定义重述为：]

#rule-box(conclusion: ([$"factorial" = lambda n. "if" n = 0 "then" 1 "else" n * "factorial"(n - 1)$],))

#bi[Then $"factorial"(0)$ means “the function $(lambda n. "if" n = 0 "then" 1 "else" dots)$ applied to the argument $0$,” that is, “the value that results when the argument variable $n$ in the function body $(lambda n. "if" n = 0 "then" 1 "else" dots)$ is replaced by $0$,” that is, “$"if" 0 = 0 "then" 1 "else" dots$,” that is, $1$.][
  于是 $"factorial"(0)$ 的意思是「把函数 $(lambda n. "if" n = 0 "then" 1 "else" dots)$ 应用于参数 $0$」，也就是「把函数体 $(lambda n. "if" n = 0 "then" 1 "else" dots)$ 中的参数变量 $n$ 替换为 $0$ 后所得的值」，也就是「$"if" 0 = 0 "then" 1 "else" dots$」，也就是 $1$。
]

#bi[The lambda-calculus (or $lambda$-calculus) embodies this kind of function definition and application in the purest possible form.][lambda 演算（或 $lambda$ 演算）以最纯粹的形式体现了这种函数定义与函数应用。]

#bi[In the lambda-calculus everything is a function: the arguments accepted by functions are themselves functions and the result returned by a function is another function.][在 lambda 演算中一切都是函数：函数接受的参数本身也是函数，函数返回的结果又是另一个函数。]

#p2[The syntax of the lambda-calculus comprises just three sorts of terms.#footnote("The phrase lambda-term is used to refer to arbitrary terms in the lambda-calculus. 「lambda 项」指 lambda 演算中的任意项。")][lambda 演算的语法只包含三类项。]

#bi[A variable $x$ by itself is a term; the abstraction of a variable $x$ from a term $t_1$, written $lambda x. t_1$, is a term; and the application of a term $t_1$ to another term $t_2$, written $t_1 t_2$, is a term.][单独一个变量 $x$ 是项；由项 $t_1$ 对变量 $x$ 作抽象，写作 $lambda x. t_1$，是项；把一个项 $t_1$ 应用于另一个项 $t_2$，写作 $t_1 t_2$，是项。]

#bi[These ways of forming terms are summarized in the following grammar.][这些构造项的方式汇总于下面的语法：]

#grammar((
  ([$t$], [#stack(spacing: 2pt,
    [$x$ #h(1.4em) $"variable"$],
    [$lambda x . t$ #h(1.4em) $"abstraction"$],
    [$t_1 t_2$ #h(1.4em) $"application"$])]),
))

#bi[The subsections that follow explore some fine points of this definition.][接下来的几个小节将探讨这个定义的一些细节。]

#subsec("", [Abstract and Concrete Syntax], [抽象语法与具体语法])

#p2[When discussing the syntax of programming languages, it is useful to distinguish two levels of structure.][在讨论程序设计语言的语法时，区分两个层次的结构是有益的。]

#bi[The concrete syntax (or surface syntax) of the language refers to the strings of characters that programmers directly read and write.][语言的*具体语法*（或表面语法）指程序员直接读写的那一串字符。]

#bi[Abstract syntax is a much simpler internal representation of programs as labeled trees (called abstract syntax trees or ASTs).][*抽象语法*则是程序的一种简单得多的内部表示：带标号的树（称为抽象语法树，或 AST）。]

#bi[The tree representation renders the structure of terms immediately obvious, making it a natural fit for the complex manipulations involved in both rigorous language definitions (and proofs about them) and the internals of compilers and interpreters.][树表示使项的结构一目了然，因此很适合语言的精确定义（及关于它们的证明）以及编译器与解释器内部所涉及的那些复杂操作。]

#p2[The transformation from concrete to abstract syntax takes place in two stages.][从具体语法到抽象语法的转换分两个阶段完成。]

#bi[First, a lexical analyzer (or lexer) converts the string of characters written by the programmer into a sequence of tokens—identifiers, keywords, constants, punctuation, etc.][首先，词法分析器（lexer）把程序员写下的字符串转换为一个记号序列——标识符、关键字、常量、标点等。]

#bi[The lexer removes comments and deals with issues such as whitespace and capitalization conventions, and formats for numeric and string constants.][词法分析器会去除注释，并处理空白与大小写约定、数值与字符串常量的格式等问题。]

#bi[Next, a parser transforms this sequence of tokens into an abstract syntax tree.][接着，语法分析器（parser）把这个记号序列转换为抽象语法树。]

#bi[During parsing, various conventions such as operator precedence and associativity reduce the need to clutter surface programs with parentheses to explicitly indicate the structure of compound expressions.][在语法分析过程中，运算符优先级与结合性等约定减少了在表面程序中堆砌括号以显式指明复合表达式结构的需要。]

#bi[For example, $*$ binds more tightly than $+$, so the parser interprets the unparenthesized expression $1 + 2 * 3$ as the abstract syntax tree to the left below rather than the one to the right:][例如，$*$ 的绑定比 $+$ 更紧，因此语法分析器会把未加括号的表达式 $1 + 2 * 3$ 解释为下面左边的抽象语法树，而不是右边的那个：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[
  ```text
      +            *
     / \          / \
    1   *        +   3
       / \      / \
      2   3    1   2
```
  ]
]

#p2[The focus of attention in this book is on abstract, not concrete, syntax.][本书关注的是抽象语法而非具体语法。]

#bi[Grammars like the one for lambda-terms above should be understood as describing legal tree structures, not strings of tokens or characters.][上面那样的 lambda 项语法应被理解为描述合法的树结构，而不是描述记号或字符的串。]

#bi[Of course, when we write terms in examples, definitions, theorems, and proofs, we will need to express them in a concrete, linear notation, but we always have their underlying abstract syntax trees in mind.][当然，当我们在例子、定义、定理和证明中书写项时，需要用具体的线性记法来表达它们，但我们心中始终想着它们底层的抽象语法树。]

#p2[To save writing too many parentheses, we adopt two conventions when writing lambda-terms in linear form.][为了避免写太多括号，在以线性形式书写 lambda 项时我们采用两条约定。]

#bi[First, application associates to the left—that is, $s t u$ stands for the same tree as $(s t) u$:][第一，应用向左结合——也就是说，$s t u$ 与 $(s t) u$ 表示同一棵树：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[
  ```text
      apply
      /   \
   apply   u
   /   \
  s     t
```
  ]
]

#bi[Second, the bodies of abstractions are taken to extend as far to the right as possible, so that, for example, $lambda x. lambda y. x y x$ stands for the same tree as $lambda x. (lambda y. ((x y) x))$:][第二，抽象的体向右尽可能延伸，因此，例如 $lambda x. lambda y. x y x$ 与 $lambda x. (lambda y. ((x y) x))$ 表示同一棵树：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[
  ```text
        λx
        |
        λy
        |
      apply
      /   \
   apply   x
   /   \
  x     y
```
  ]
]

#subsec("", [Variables and Metavariables], [变量与元变量])

#p2[Another subtlety in the syntax definition above concerns the use of metavariables.][上述语法定义中的另一个微妙之处是元变量的使用。]

#bi[We will continue to use the metavariable $t$ (as well as $s$, and $u$, with or without subscripts) to stand for an arbitrary term.][我们将继续用元变量 $t$（以及 $s$、$u$，可带或不带下标）代表任意项。]

#bi[Similarly, $x$ (as well as $y$ and $z$) stands for an arbitrary variable.][类似地，$x$（以及 $y$、$z$）代表任意变量。]

#bi[Note, here, that $x$ is a metavariable ranging over variables!][注意，这里的 $x$ 是一个取值范围为变量的元变量！]

#bi[To make matters worse, the set of short names is limited, and we will also want to use $x$, $y$, etc. as object-language variables.][更麻烦的是，短名字的集合是有限的，而我们还想把 $x$、$y$ 等用作对象语言变量。]

#bi[In such cases, however, the context will always make it clear which is which.][不过在这种情况下，上下文总能清楚地表明哪个是哪个。]

#bi[For example, in a sentence like “The term $lambda x. lambda y. x y$ has the form $lambda z. s$, where $z = x$ and $s = lambda y. x y$,” the names $z$ and $s$ are metavariables, whereas $x$ and $y$ are object-language variables.][例如，在「项 $lambda x. lambda y. x y$ 具有形式 $lambda z. s$，其中 $z = x$ 且 $s = lambda y. x y$」这句话中，$z$ 与 $s$ 是元变量，而 $x$ 与 $y$ 是对象语言变量。]

#subsec("", [Scope], [作用域])

#p2[A final point we must address about the syntax of the lambda-calculus is the scopes of variables.][关于 lambda 演算的语法，我们必须处理的最后一点是变量的作用域。]

#bi[An occurrence of the variable $x$ is said to be bound when it occurs in the body $t$ of an abstraction $lambda x. t$.][当变量 $x$ 的出现位于抽象 $lambda x. t$ 的体 $t$ 中时，称该出现是*约束的*。]

#bi[(More precisely, it is bound by this abstraction.)][（更精确地说，它被这个抽象所约束。）]

#bi[Equivalently, we can say that $lambda x$ is a binder whose scope is $t$.][等价地，我们可以说 $lambda x$ 是一个绑定器，其作用域为 $t$。]

#bi[An occurrence of $x$ is free if it appears in a position where it is not bound by an enclosing abstraction on $x$.][若 $x$ 的某个出现所处的位置不被任何包围它的、关于 $x$ 的抽象所约束，则称该出现是*自由的*。]

#bi[For example, the occurrences of $x$ in $x y$ and $lambda y. x y$ are free, while the ones in $lambda x.x$ and $lambda z. lambda x. lambda y. x (y z)$ are bound.][例如，$x y$ 与 $lambda y. x y$ 中 $x$ 的出现是自由的，而 $lambda x.x$ 与 $lambda z. lambda x. lambda y. x (y z)$ 中的出现是约束的。]

#bi[In $(lambda x.x) x$, the first occurrence of $x$ is bound and the second is free.][在 $(lambda x.x) x$ 中，$x$ 的第一次出现是约束的，第二次出现是自由的。]

#bi[A term with no free variables is said to be closed; closed terms are also called combinators.][没有自由变量的项称为*闭项*；闭项也称为组合子。]

#bi[The simplest combinator, called the identity function,][最简单的组合子称为恒等函数，]

#rule-box(conclusion: ([$"id" = lambda x. x$],))

#bi[does nothing but return its argument.][它除了返回自己的参数之外什么也不做。]

#subsec("", [Operational Semantics], [操作语义])

#p2[In its pure form, the lambda-calculus has no built-in constants or primitive operators—no numbers, arithmetic operations, conditionals, records, loops, sequencing, I/O, etc.][在其纯粹形式中，lambda 演算没有内建常量或原始运算符——没有数字、算术运算、条件表达式、记录、循环、顺序执行、I/O 等。]

#bi[The sole means by which terms “compute” is the application of functions to arguments (which themselves are functions).][项借以「计算」的唯一手段就是把函数应用于参数（参数本身也是函数）。]

#bi[Each step in the computation consists of rewriting an application whose left-hand component is an abstraction, by substituting the right-hand component for the bound variable in the abstraction’s body.][计算的每一步都由以下操作构成：重写一个左侧分量为抽象的应用，把右侧分量替换到该抽象的体中，以取代相应的约束变量。]

#bi[Graphically, we write][用图形表示，我们写作]

#rule-box(conclusion: ([$(lambda x. t_(12)) t_2 -> [x |-> t_2] t_(12)$],))

#bi[where $[x |-> t_2] t_(12)$ means “the term obtained by replacing all free occurrences of $x$ in $t_(12)$ by $t_2$.”][其中 $[x |-> t_2] t_(12)$ 表示「把 $t_(12)$ 中 $x$ 的所有自由出现替换为 $t_2$ 后所得的项」。]

#bi[For example, the term $(lambda x.x) y$ evaluates to $y$ and the term $(lambda x. x (lambda x.x)) (u r)$ evaluates to $u r (lambda x.x)$.][例如，项 $(lambda x.x) y$ 求值为 $y$，项 $(lambda x. x (lambda x.x)) (u r)$ 求值为 $u r (lambda x.x)$。]

#bi[Following Church, a term of the form $(lambda x. t_(12)) t_2$ is called a redex (“reducible expression”), and the operation of rewriting a redex according to the above rule is called beta-reduction.][按照 Church 的说法，形如 $(lambda x. t_(12)) t_2$ 的项称为 redex（可归约表达式），而按照上述规则重写 redex 的操作称为 β-归约。]

#p2[Several different evaluation strategies for the lambda-calculus have been studied over the years by programming language designers and theorists.][多年来，程序设计语言设计者与理论家研究了 lambda 演算的若干种不同求值策略。]

#bi[Each strategy defines which redex or redexes in a term can fire on the next step of evaluation.][每种策略都规定了一个项中哪个或哪些 redex 可以在求值的下一步触发。]

#bi[• Under *full beta-reduction*, any redex may be reduced at any time.][• 在*完全 β-归约*下，任何 redex 都可以在任何时刻归约。]

#bi[At each step we pick some redex, anywhere inside the term we are evaluating, and reduce it.][每一步我们都在被求值的项内部任意位置选一个 redex，把它归约掉。]

#bi[For example, consider the term][例如，考虑项]

#block(width: 100%, above: 0.35em, below: 0.35em, inset: (left: 1.2em))[
  ```text
(λx.x) ((λx.x) (λz. (λx.x) z)),
```
]

#bi[which we can write more readably as $id (id (lambda z. id z))$.][它可以更易读地写成 $id (id (lambda z. id z))$。]

#bi[This term contains three redexes:][这个项包含三个 redex：]

#block(width: 100%, above: 0.35em, below: 0.35em)[
  #align(center)[
  ```text
(λx.x) ((λx.x) (λz. (λx.x) z))      outermost
        (λx.x) (λz. (λx.x) z)       middle
                (λx.x) z            innermost
```
  ]
]

#bi[Under full beta-reduction, we might choose, for example, to begin with the innermost redex, then do the one in the middle, then the outermost:][在完全 β-归约下，例如，我们可以选择从最内层的 redex 开始，然后归约中间那个，最后归约最外层那个：]

#block(width: 100%, above: 0.35em, below: 0.35em)[
  #align(center)[
  ```text
id (id (λz. id z))
→ id (id (λz. z))
→ id (λz. z)
→ λz. z
```
  ]
]

#bi[• Under the *normal order* strategy, the leftmost, outermost redex is always reduced first.][• 在*正规序*策略下，总是先归约最左最外的 redex。]

#bi[Under this strategy, the term above would be reduced as follows:][按这种策略，上面的项将这样归约：]

#block(width: 100%, above: 0.35em, below: 0.35em)[
  #align(center)[
  ```text
id (id (λz. id z))
→ id (λz. id z)
→ λz. id z
→ λz. z
```
  ]
]

#bi[Under this strategy (and the ones below), the evaluation relation is actually a partial function: each term $t$ evaluates in one step to at most one term $t'$.][在这种策略（以及下面几种策略）下，求值关系实际上是一个部分函数：每个项 $t$ 一步至多求值到一个项 $t'$。]

#bi[• The *call by name* strategy is yet more restrictive, allowing no reductions inside abstractions.][• *传名调用*策略限制更强，它不允许在抽象内部进行归约。]

#bi[Starting from the same term, we would perform the first two reductions as under normal-order, but then stop before the last and regard $lambda z. id z$ as a normal form:][从同一个项出发，我们会像正规序那样做前两步归约，然后在最后一步之前停下，把 $lambda z. id z$ 视为范式：]

#block(width: 100%, above: 0.35em, below: 0.35em)[
  #align(center)[
  ```text
id (id (λz. id z))
→ id (λz. id z)
→ λz. id z
```
  ]
]

#bi[Variants of call by name have been used in some well-known programming languages, notably Algol-60 (Naur et al., 1963) and Haskell (Hudak et al., 1992).][传名调用的变体已被一些著名程序设计语言采用，尤其是 Algol-60（Naur et al., 1963）与 Haskell（Hudak et al., 1992）。]

#bi[Haskell actually uses an optimized version known as *call by need* (Wadsworth, 1971; Ariola et al., 1995) that, instead of re-evaluating an argument each time it is used, overwrites all occurrences of the argument with its value the first time it is evaluated, avoiding the need for subsequent re-evaluation.][Haskell 实际使用的是一种称为*传需求调用*的优化版本（Wadsworth, 1971; Ariola et al., 1995）：它在第一次求值参数时就用参数的值覆写该参数的所有出现，而不是每次使用参数时重新求值，从而避免后续的重复求值。]

#bi[This strategy demands that we maintain some sharing in the run-time representation of terms—in effect, it is a reduction relation on abstract syntax graphs, rather than syntax trees.][这种策略要求在项的运行时表示中维持某种共享——实际上，它是抽象语法图上的归约关系，而不是语法树上的。]

#bi[• Most languages use a *call by value* strategy, in which only outermost redexes are reduced and where a redex is reduced only when its right-hand side has already been reduced to a value—a term that is finished computing and cannot be reduced any further.][• 大多数语言使用*传值调用*策略：只归约最外层的 redex，而且只有当 redex 的右侧已经归约为一个值——一个计算已经完成、无法再归约的项——时才归约该 redex。]

#bi[Under this strategy, our example term reduces as follows:][按这种策略，我们的示例项这样归约：]

#block(width: 100%, above: 0.35em, below: 0.35em)[
  #align(center)[
  ```text
id (id (λz. id z))
→ id (λz. id z)
→ λz. id z
```
  ]
]

#bi[The call-by-value strategy is *strict*, in the sense that the arguments to functions are always evaluated, whether or not they are used by the body of the function.][传值调用策略是*严格的*：函数参数总会被求值，无论函数体是否使用它们。]

#bi[In contrast, non-strict (or lazy) strategies such as call-by-name and call-by-need evaluate only the arguments that are actually used.][相比之下，传名调用与传需求调用这样的非严格（或惰性）策略只求值实际用到的参数。]

#p2[The choice of evaluation strategy actually makes little difference when discussing type systems.][在讨论类型系统时，求值策略的选择其实关系不大。]

#bi[The issues that motivate various typing features, and the techniques used to address them, are much the same for all the strategies.][促使人们引入各种类型特性的问题，以及用来解决它们的技术，在所有这些策略下都大体相同。]

#bi[In this book, we use call by value, both because it is found in most well-known languages and because it is the easiest to enrich with features such as exceptions (Chapter 14) and references (Chapter 13).][本书使用传值调用，既因为大多数著名语言采用它，也因为它最容易扩充异常（第 14 章）与引用（第 13 章）等特性。]

#sec("5.2", [Programming in the Lambda-Calculus], [在 Lambda 演算中编程])

#p2[The lambda-calculus is much more powerful than its tiny definition might suggest.][lambda 演算远比它那微小的定义所暗示的要强大得多。]

#bi[In this section, we develop a number of standard examples of programming in the lambda-calculus.][本节将展开若干在 lambda 演算中编程的标准例子。]

#bi[These examples are not intended to suggest that the lambda-calculus should be taken as a full-blown programming language in its own right—all widely used high-level languages provide clearer and more efficient ways of accomplishing the same tasks—but rather are intended as warm-up exercises to get the feel of the system.][这些例子并不是要表明 lambda 演算本身应当被当作一门完备的程序设计语言——所有广泛使用的高级语言都提供了更清晰、更高效的方式来完成同样的任务——而只是作为热身练习，让人体会这个系统的运作方式。]

#subsec("", [Multiple Arguments], [多参数])

#p2[To begin, observe that the lambda-calculus provides no built-in support for multi-argument functions.][首先请注意，lambda 演算不内建对多参数函数的支持。]

#bi[Of course, this would not be hard to add, but it is even easier to achieve the same effect using higher-order functions that yield functions as results.][当然，要加上这种支持并不难，但用返回函数的高阶函数来达到同样效果甚至更容易。]

#bi[Suppose that $s$ is a term involving two free variables $x$ and $y$ and that we want to write a function $f$ that, for each pair $(v,w)$ of arguments, yields the result of substituting $v$ for $x$ and $w$ for $y$ in $s$.][设 $s$ 是一个含有两个自由变量 $x$ 与 $y$ 的项，我们想写一个函数 $f$，它对每一对参数 $(v, w)$，给出把 $s$ 中的 $x$ 替换为 $v$、$y$ 替换为 $w$ 所得的结果。]

#bi[Instead of writing $f = lambda (x,y). s$, as we might in a richer programming language, we write $f = lambda x. lambda y. s$.][我们不必像在更丰富的语言中那样写 $f = lambda (x,y). s$，而是写 $f = lambda x. lambda y. s$。]

#bi[That is, $f$ is a function that, given a value $v$ for $x$, yields a function that, given a value $w$ for $y$, yields the desired result.][也就是说，$f$ 是一个函数：给定 $x$ 的值 $v$，它返回一个函数；该函数再给定 $y$ 的值 $w$，就返回所需的结果。]

#bi[We then apply $f$ to its arguments one at a time, writing $f v w$ (i.e., $(f v) w$), which reduces to $((lambda y. [x |-> v]s) w)$ and thence to $[y |-> w][x |-> v]s$.][然后我们一次一个地把 $f$ 应用于它的参数，写作 $f v w$（即 $(f v) w$），它归约为 $((lambda y. [x |-> v]s) w)$，进而归约为 $[y |-> w][x |-> v]s$。]

#bi[This transformation of multi-argument functions into higher-order functions is called *currying* in honor of Haskell Curry, a contemporary of Church.][这种把多参数函数变换为高阶函数的做法称为*柯里化*，以纪念与 Church 同时代的 Haskell Curry。]

#subsec("", [Church Booleans], [丘奇布尔值])

#p2[Another language feature that can easily be encoded in the lambda-calculus is boolean values and conditionals.][另一类很容易在 lambda 演算中编码的语言特性是布尔值与条件表达式。]

#bi[Define the terms $"tru"$ and $"fls"$ as follows:][把项 $"tru"$ 与 $"fls"$ 定义如下：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
tru = λt. λf. t;
fls = λt. λf. f;
```
]

#bi[(The abbreviated spellings of these names are intended to help avoid confusion with the primitive boolean constants $"true"$ and $"false"$ from Chapter 3.)][（这些名字采用缩写拼写，是为了避免与第 3 章中的原始布尔常量 $"true"$ 与 $"false"$ 混淆。）]

#bi[The terms $"tru"$ and $"fls"$ can be viewed as representing the boolean values “true” and “false,” in the sense that we can use these terms to perform the operation of testing the truth of a boolean value.][项 $"tru"$ 与 $"fls"$ 可以被视为表示布尔值「真」与「假」，因为我们能用这些项执行检验布尔值真伪的操作。]

#bi[In particular, we can use application to define a combinator $"test"$ with the property that $"test" b v w$ reduces to $v$ when $b$ is $"tru"$ and reduces to $w$ when $b$ is $"fls"$.][特别地，我们可以用应用定义一个组合子 $"test"$，它具有这样的性质：当 $b$ 是 $"tru"$ 时，$"test" b v w$ 归约为 $v$；当 $b$ 是 $"fls"$ 时，归约为 $w$。]

#rule-box(conclusion: ([$"test" = lambda l. lambda m. lambda n. l m n$],))

#bi[The $"test"$ combinator does not actually do much: $"test" b v w$ just reduces to $b v w$.][$"test"$ 组合子其实没做什么：$"test" b v w$ 只是归约为 $b v w$。]

#bi[In effect, the boolean $b$ itself is the conditional: it takes two arguments and chooses the first (if it is $"tru"$) or the second (if it is $"fls"$).][实际上，布尔值 $b$ 本身就是条件表达式：它接受两个参数，并选择第一个（若它是 $"tru"$）或第二个（若它是 $"fls"$）。]

#bi[For example, the term $"test tru" v w$ reduces as follows:][例如，项 $"test tru" v w$ 的归约如下：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
test tru v w
= (λl. λm. λn. l m n) tru v w        by definition
→ (λm. λn. tru m n) v w             reducing the redex
→ (λn. tru v n) w                   reducing the redex
→ tru v w                           reducing the redex
= (λt. λf. t) v w                   by definition
→ (λf. v) w                         reducing the redex
→ v                                 reducing the redex
```
]

#bi[We can also define boolean operators like logical conjunction as functions:][我们也可以把逻辑合取等布尔运算符定义为函数：]

#rule-box(conclusion: ([$"and" = lambda b. lambda c. b c "fls"$],))

#bi[That is, $"and"$ is a function that, given two boolean values $b$ and $c$, returns $c$ if $b$ is $"tru"$ and $"fls"$ if $b$ is $"fls"$; thus $"and" b c$ yields $"tru"$ if both $b$ and $c$ are $"tru"$ and $"fls"$ if either $b$ or $c$ is $"fls"$.][也就是说，$"and"$ 是一个函数：给定两个布尔值 $b$ 与 $c$，若 $b$ 是 $"tru"$ 则返回 $c$，若 $b$ 是 $"fls"$ 则返回 $"fls"$；因此，若 $b$ 与 $c$ 都是 $"tru"$，则 $"and" b c$ 得到 $"tru"$；若 $b$ 或 $c$ 中有一个是 $"fls"$，则得到 $"fls"$。]

#bi[#text(weight: "bold")[Exercise 5.2.1 [«]]: Define logical $"or"$ and $"not"$ functions. #h(1fr) □][#text(weight: "bold")[练习 5.2.1 [«]]：定义逻辑「或」与「非」函数。#h(1fr) □]

#p2[Using booleans, we can encode pairs of values as terms.][借助布尔值，我们可以把值对编码为项。]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
pair = λf. λs. λb. b f s;
fst  = λp. p tru;
snd  = λp. p fls;
```
]

#bi[That is, $"pair" v w$ is a function that, when applied to a boolean value $b$, applies $b$ to $v$ and $w$.][也就是说，$"pair" v w$ 是一个函数：当它被应用于布尔值 $b$ 时，把 $b$ 应用于 $v$ 与 $w$。]

#bi[By the definition of booleans, this application yields $v$ if $b$ is $"tru"$ and $w$ if $b$ is $"fls"$, so the first and second projection functions $"fst"$ and $"snd"$ can be implemented simply by supplying the appropriate boolean.][根据布尔值的定义，若 $b$ 是 $"tru"$，该应用得到 $v$；若 $b$ 是 $"fls"$，则得到 $w$。因此，第一与第二投影函数 $"fst"$ 与 $"snd"$ 只需提供相应的布尔值即可实现。]

#bi[To check that $"fst" ("pair" v w) ->^* v$, calculate as follows:][为验证 $"fst" ("pair" v w) ->^* v$，计算如下：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
fst (pair v w)
= fst ((λf. λs. λb. b f s) v w)      by definition
→ fst ((λs. λb. b v s) w)            reducing the redex
→ fst (λb. b v w)                    reducing the redex
= (λp. p tru) (λb. b v w)            by definition
→ (λb. b v w) tru                    reducing the redex
→ tru v w                            reducing the redex
→* v                                 as before
```
]

#subsec("", [Church Numerals], [丘奇数])

#p2[Representing numbers by lambda-terms is only slightly more intricate than what we have just seen.][用 lambda 项表示数字只比刚才看到的内容稍复杂一点。]

#bi[Define the *Church numerals* $c_0$, $c_1$, $c_2$, etc., as follows:][把*丘奇数* $c_0$、$c_1$、$c_2$ 等定义如下：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
c0 = λs. λz. z;
c1 = λs. λz. s z;
c2 = λs. λz. s (s z);
c3 = λs. λz. s (s (s z));
etc.
```
]

#bi[That is, each number $n$ is represented by a combinator $c_n$ that takes two arguments, $s$ and $z$ (for “successor” and “zero”), and applies $s$, $n$ times, to $z$.][也就是说，每个数字 $n$ 由一个组合子 $c_n$ 表示：它接受两个参数 $s$ 与 $z$（分别代表「后继」与「零」），并把 $s$ 应用于 $z$ 共 $n$ 次。]

#bi[As with booleans and pairs, this encoding makes numbers into active entities: the number $n$ is represented by a function that does something $n$ times—a kind of active unary numeral.][与布尔值和值对一样，这种编码把数字变成主动的实体：数字 $n$ 由一个「做某件事 $n$ 次」的函数表示——一种主动的一元数。]

#bi[(The reader may already have observed that $c_0$ and $"fls"$ are actually the same term.][（读者可能已经注意到，$c_0$ 与 $"fls"$ 实际上是同一个项。]

#bi[Similar “puns” are common in assembly languages, where the same pattern of bits may represent many different values—an int, a float, an address, four characters, etc.—depending on how it is interpreted, and in low-level languages such as C, which also identifies $0$ and $"false"$.)][类似的「双关」在汇编语言中很常见：同一串二进制位可以表示许多不同的值——一个整数、一个浮点数、一个地址、四个字符等——取决于如何解释它；在 C 这样的低级语言中也很常见，它同样把 $0$ 与 $"false"$ 视为同一回事。）]

#bi[We can define the successor function on Church numerals as follows:][我们可以如下定义丘奇数上的后继函数：]

#rule-box(conclusion: ([$"scc" = lambda n. lambda s. lambda z. s (n s z)$],))

#bi[The term $"scc"$ is a combinator that takes a Church numeral $n$ and returns another Church numeral—that is, it yields a function that takes arguments $s$ and $z$ and applies $s$ repeatedly to $z$.][项 $"scc"$ 是一个组合子：它接受一个丘奇数 $n$，返回另一个丘奇数——也就是说，它给出一个函数，该函数接受参数 $s$ 与 $z$，并把 $s$ 反复应用于 $z$。]

#bi[We get the right number of applications of $s$ to $z$ by first passing $s$ and $z$ as arguments to $n$, and then explicitly applying $s$ one more time to the result.][我们先把 $s$ 与 $z$ 作为参数传给 $n$，再对结果显式地多应用一次 $s$，就得到了正确次数的 $s$ 对 $z$ 的应用。]

#bi[#text(weight: "bold")[Exercise 5.2.2 [« «]]: Find another way to define the successor function on Church numerals. #h(1fr) □][#text(weight: "bold")[练习 5.2.2 [« «]]：找出另一种定义丘奇数上后继函数的方法。#h(1fr) □]

#p2[Similarly, addition of Church numerals can be performed by a term $"plus"$ that takes two Church numerals, $m$ and $n$, as arguments, and yields another Church numeral—i.e., a function—that accepts arguments $s$ and $z$, applies $s$ iterated $n$ times to $z$ (by passing $s$ and $z$ as arguments to $n$), and then applies $s$ iterated $m$ more times to the result:][类似地，丘奇数的加法可以由一个项 $"plus"$ 完成：它接受两个丘奇数 $m$ 与 $n$ 作为参数，并给出另一个丘奇数——即一个函数——该函数接受参数 $s$ 与 $z$，把 $s$ 迭代 $n$ 次应用于 $z$（通过把 $s$ 与 $z$ 作为参数传给 $n$），然后再对结果迭代 $m$ 次应用 $s$：]

#rule-box(conclusion: ([$"plus" = lambda m. lambda n. lambda s. lambda z. m s (n s z)$],))

#bi[The implementation of multiplication uses another trick: since $"plus"$ takes its arguments one at a time, applying it to just one argument $n$ yields the function that adds $n$ to whatever argument it is given.][乘法的实现用了另一个技巧：由于 $"plus"$ 一次只接受一个参数，把它只应用于一个参数 $n$，就得到「把 $n$ 加到所给任意参数上」的函数。]

#bi[Passing this function as the first argument to $m$ and $c_0$ as the second argument means “apply the function that adds $n$ to its argument, iterated $m$ times, to zero,” i.e., “add together $m$ copies of $n$.”][把这个函数作为第一个参数传给 $m$、把 $c_0$ 作为第二个参数，意思就是「把『给参数加上 $n$』这个函数迭代 $m$ 次应用于零」，也就是「把 $m$ 个 $n$ 相加」。]

#rule-box(conclusion: ([$"times" = lambda m. lambda n. m ("plus" n) c_0$],))

#bi[#text(weight: "bold")[Exercise 5.2.3 [« «]]: Is it possible to define multiplication on Church numerals without using $"plus"$? #h(1fr) □][#text(weight: "bold")[练习 5.2.3 [« «]]：能否不使用 $"plus"$ 来定义丘奇数上的乘法？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 5.2.4 [Recommended, « «]]: Define a term for raising one number to the power of another. #h(1fr) □][#text(weight: "bold")[练习 5.2.4［推荐，« «］]：定义一个项，用来计算一个数的另一个数次幂。#h(1fr) □]

#p2[To test whether a Church numeral is zero, we must find some appropriate pair of arguments that will give us back this information—specifically, we must apply our numeral to a pair of terms $"zz"$ and $"ss"$ such that applying $"ss"$ to $"zz"$ one or more times yields $"fls"$, while not applying it at all yields $"tru"$.][要检验一个丘奇数是否为零，我们必须找到一对合适的参数来返回这一信息——具体地说，我们要把该数应用于一对项 $"zz"$ 与 $"ss"$，使得把 $"ss"$ 应用于 $"zz"$ 一次或多次得到 $"fls"$，而完全不应用它则得到 $"tru"$。]

#bi[Clearly, we should take $"zz"$ to be just $"tru"$.][显然，$"zz"$ 应当就取 $"tru"$。]

#bi[For $"ss"$, we use a function that throws away its argument and always returns $"fls"$:][对于 $"ss"$，我们用一个丢弃自己的参数、总是返回 $"fls"$ 的函数：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
iszro = λm. m (λx. fls) tru;
iszro c1;
▶ (λt. λf. f)
iszro (times c0 c2);
▶ (λt. λf. t)
```
]

#p2[Surprisingly, subtraction using Church numerals is quite a bit more difficult than addition.][令人惊讶的是，用丘奇数做减法比加法要困难不少。]

#fig("assets/fig/fig_p084_0.png", [Figure 5-1: The predecessor function’s “inner loop”], [图 5-1：前驱函数的「内层循环」], 38)

#bi[It can be done using the following rather tricky “predecessor function,” which, given $c_0$ as argument, returns $c_0$ and, given $c_(i+1)$, returns $c_i$:][它可以借助下面这个相当刁钻的「前驱函数」来完成：给定 $c_0$ 作为参数时返回 $c_0$，给定 $c_(i+1)$ 时返回 $c_i$：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
zz  = pair c0 c0;
ss  = λp. pair (snd p) (plus c1 (snd p));
prd = λm. fst (m ss zz);
```
]

#bi[This definition works by using $m$ as a function to apply $m$ copies of the function $"ss"$ to the starting value $"zz"$.][这个定义把 $m$ 当作函数，将 $m$ 份函数 $"ss"$ 应用于起始值 $"zz"$。]

#bi[Each copy of $"ss"$ takes a pair of numerals $"pair" c_i c_j$ as its argument and yields $"pair" c_j c_(j+1)$ as its result (see Figure 5-1).][每一份 $"ss"$ 接受一对数 $"pair" c_i c_j$ 作为参数，并给出 $"pair" c_j c_(j+1)$ 作为结果（见图 5-1）。]

#bi[So applying $"ss"$, $m$ times, to $"pair" c_0 c_0$ yields $"pair" c_0 c_0$ when $m = 0$ and $"pair" c_(m-1) c_m$ when $m$ is positive.][因此，把 $"ss"$ 应用于 $"pair" c_0 c_0$ 共 $m$ 次：当 $m = 0$ 时得到 $"pair" c_0 c_0$，当 $m$ 为正数时得到 $"pair" c_(m-1) c_m$。]

#bi[In both cases, the predecessor of $m$ is found in the first component.][在这两种情况下，$m$ 的前驱都在第一个分量中。]

#bi[#text(weight: "bold")[Exercise 5.2.5 [« «]]: Use $"prd"$ to define a subtraction function. #h(1fr) □][#text(weight: "bold")[练习 5.2.5 [« «]]：用 $"prd"$ 定义一个减法函数。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 5.2.6 [« «]]: Approximately how many steps of evaluation (as a function of $n$) are required to calculate $"prd" c_n$? #h(1fr) □][#text(weight: "bold")[练习 5.2.6 [« «]]：计算 $"prd" c_n$ 大约需要多少步求值（表示为 $n$ 的函数）？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 5.2.7 [« «]]: Write a function $"equal"$ that tests two numbers for equality and returns a Church boolean. For example,][#text(weight: "bold")[练习 5.2.7 [« «]]：写一个函数 $"equal"$，检验两个数是否相等，并返回一个丘奇布尔值。例如：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
equal c3 c3;
▶ (λt. λf. t)
equal c3 c2;
▶ (λt. λf. f)
```
]

#bi[Other common datatypes like lists, trees, arrays, and variant records can be encoded using similar techniques.][表、树、数组与变体记录等其他常见数据类型都可以用类似的技术编码。]

#bi[#text(weight: "bold")[Exercise 5.2.8 [Recommended, « « «]]: A list can be represented in the lambda-calculus by its fold function. (OCaml’s name for this function is $"fold_left"$; it is also sometimes called $"reduce"$.) For example, the list $[x,y,z]$ becomes a function that takes two arguments $c$ and $n$ and returns $c x (c y (c z n))$. What would the representation of $"nil"$ be? Write a function $"cons"$ that takes an element $h$ and a list (that is, a fold function) $t$ and returns a similar representation of the list formed by prepending $h$ to $t$. Write $"isnil"$ and $"head"$ functions, each taking a list parameter. Finally, write a $"tail"$ function for this representation of lists (this is quite a bit harder and requires a trick analogous to the one used to define $"prd"$ for numbers). #h(1fr) □][#text(weight: "bold")[练习 5.2.8［推荐，« « «］]：在 lambda 演算中，表可以由它的 fold 函数表示。（OCaml 中这个函数叫 $"fold_left"$；它有时也称为 $"reduce"$。）例如，表 $[x,y,z]$ 变成一个接受两个参数 $c$ 与 $n$ 并返回 $c x (c y (c z n))$ 的函数。$"nil"$ 的表示会是什么？写一个函数 $"cons"$，它接受一个元素 $h$ 与一个表（即一个 fold 函数）$t$，返回把 $h$ 前插到 $t$ 所得表的类似表示。写 $"isnil"$ 与 $"head"$ 函数，各接受一个表参数。最后，为这种表的表示写一个 $"tail"$ 函数（这要难不少，需要一个类似于为数字定义 $"prd"$ 时所用的技巧）。#h(1fr) □]

#subsec("", [Enriching the Calculus], [扩充演算])

#p2[We have seen that booleans, numbers, and the operations on them can be encoded in the pure lambda-calculus.][我们已经看到，布尔值、数字以及作用于它们的运算都可以在纯 lambda 演算中编码。]

#bi[Indeed, strictly speaking, we can do all the programming we ever need to without going outside of the pure system.][事实上，严格说来，我们无需离开这个纯系统就能完成我们所需要的全部编程。]

#bi[However, when working with examples it is often convenient to include the primitive booleans and numbers (and possibly other data types) as well.][然而，在处理例子时，把原始布尔值与数字（也许还有其他数据类型）一并纳入往往很方便。]

#bi[When we need to be clear about precisely which system we are working in, we will use the symbol $lambda$ for the pure lambda-calculus as defined in Figure 5-3 and $lambda_"NB"$ for the enriched system with booleans and arithmetic expressions from Figures 3-1 and 3-2.][当需要明确我们究竟在哪个系统中工作时，我们用符号 $lambda$ 表示图 5-3 所定义的纯 lambda 演算，用 $lambda_"NB"$ 表示由图 3-1 与 3-2 中的布尔值与算术表达式扩充而成的系统。]

#bi[In $lambda_"NB"$, we actually have two different implementations of booleans and two of numbers to choose from when writing programs: the real ones and the encodings we’ve developed in this chapter.][在 $lambda_"NB"$ 中，写程序时其实有两种布尔值实现与两种数字实现可供选择：真正的那些，以及本章开发的编码。]

#bi[Of course, it is easy to convert back and forth between the two.][当然，在两者之间来回转换很容易。]

#bi[To turn a Church boolean into a primitive boolean, we apply it to $"true"$ and $"false"$:][要把一个丘奇布尔值变成原始布尔值，我们把它应用于 $"true"$ 与 $"false"$：]

#rule-box(conclusion: ([$"realbool" = lambda b. b "true" "false"$],))

#bi[To go the other direction, we use an $"if"$ expression:][要往相反方向转换，我们用一个 $"if"$ 表达式：]

#rule-box(conclusion: ([$"churchbool" = lambda b. "if" b "then" "tru" "else" "fls"$],))

#bi[We can build these conversions into higher-level operations.][我们可以把这些转换嵌入更高层的操作。]

#bi[Here is an equality function on Church numerals that returns a real boolean:][下面是一个作用于丘奇数的相等函数，它返回真正的布尔值：]

#rule-box(conclusion: ([$"realeq" = lambda m. lambda n. ("equal" m n) "true" "false"$],))

#bi[In the same way, we can convert a Church numeral into the corresponding primitive number by applying it to $"succ"$ and $0$:][同样，我们可以把丘奇数转换为相应的原始数字：把它应用于 $"succ"$ 与 $0$：]

#rule-box(conclusion: ([$"realnat" = lambda m. m (lambda x. "succ" x) 0$],))

#bi[We cannot apply $m$ to $"succ"$ directly, because $"succ"$ by itself does not make syntactic sense: the way we defined the syntax of arithmetic expressions, $"succ"$ must always be applied to something.][我们不能直接把 $m$ 应用于 $"succ"$，因为单独的 $"succ"$ 在语法上说不通：按照我们定义算术表达式语法的方式，$"succ"$ 必须始终应用于某个东西。]

#bi[We work around this by packaging $"succ"$ inside a little function that does nothing but return the $"succ"$ of its argument.][我们的解决办法是把 $"succ"$ 包装在一个小函数里，这个函数除了返回其参数的后继之外什么也不做。]

#p2[The reasons that primitive booleans and numbers come in handy for examples have to do primarily with evaluation order.][原始布尔值与数字在例子中派上用场，主要与求值顺序有关。]

#bi[For instance, consider the term $"scc" c_1$.][例如，考虑项 $"scc" c_1$。]

#bi[From the discussion above, we might expect that this term should evaluate to the Church numeral $c_2$.][根据上面的讨论，我们可能期望这个项求值为丘奇数 $c_2$。]

#bi[In fact, it does not:][事实上并非如此：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
scc c1;
▶ (λs. λz. s ((λs’. λz’. s’ z’) s z))
```
]

#bi[This term contains a redex that, if we were to reduce it, would bring us (in two steps) to $c_2$, but the rules of call-by-value evaluation do not allow us to reduce it yet, since it is under a lambda-abstraction.][这个项包含一个 redex；若归约它，我们（分两步）就会得到 $c_2$，但传值调用的规则还不允许我们归约它，因为它位于一个 lambda 抽象之下。]

#bi[There is no fundamental problem here: the term that results from evaluation of $"scc" c_1$ is obviously behaviorally equivalent to $c_2$, in the sense that applying it to any pair of arguments $v$ and $w$ will yield the same result as applying $c_2$ to $v$ and $w$.][这里没有根本问题：$"scc" c_1$ 求值所得的项显然与 $c_2$ 行为等价，其意义是把它应用于任意一对参数 $v$ 与 $w$ 都会得到与把 $c_2$ 应用于 $v$ 与 $w$ 相同的结果。]

#bi[Still, the leftover computation makes it a bit difficult to check that our $"scc"$ function is behaving the way we expect it to.][尽管如此，残留的计算使人有点难以检验我们的 $"scc"$ 函数是否按预期行为。]

#bi[For more complicated arithmetic calculations, the difficulty is even worse.][对于更复杂的算术计算，困难还要更大。]

#bi[For example, $"times" c_2 c_2$ evaluates not to $c_4$ but to the following monstrosity:][例如，$"times" c_2 c_2$ 求值得到的不是 $c_4$，而是下面这个怪物：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
λs. λz.
  (λs'. λz'. s' (s' z')) s
  ((λs''. λz''. (λs'''. λz'''. s''' (s''' z''')) s''
               ((λs''''. λz''''. z'''') s'' z'')) s z)
```
]

#bi[One way to check that this term behaves like $c_4$ is to test them for equality:][检验这个项是否像 $c_4$ 那样行为的一种办法，是检验二者是否相等：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
equal c4 (times c2 c2);
▶ (λt. λf. t)
```
]

#bi[But it is more direct to take $"times" c_2 c_2$ and convert it to a primitive number:][但更直接的做法是取 $"times" c_2 c_2$，把它转换为原始数字：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
realnat (times c2 c2);
▶ 4
```
]

#bi[The conversion has the effect of supplying the two extra arguments that $"times" c_2 c_2$ is waiting for, forcing all of the latent computation in its body.][这个转换的作用是提供 $"times" c_2 c_2$ 正在等待的两个额外参数，从而强制进行其体内所有潜在的计算。]

#subsec("", [Recursion], [递归])

#p2[Recall that a term that cannot take a step under the evaluation relation is called a normal form.][回忆一下，在求值关系下无法走一步的项称为范式。]

#bi[Interestingly, some terms cannot be evaluated to a normal form.][有趣的是，有些项无法求值到范式。]

#bi[For example, the divergent combinator][例如，发散组合子]

#rule-box(conclusion: ([$"omega" = (lambda x. x x) (lambda x. x x)$],))

#bi[contains just one redex, and reducing this redex yields exactly $"omega"$ again!][只包含一个 redex，而归约这个 redex 恰好又得到 $"omega"$！]

#bi[Terms with no normal form are said to *diverge*.][没有范式的项称为*发散的*。]

#bi[The $"omega"$ combinator has a useful generalization called the *fixed-point combinator*, which can be used to help define recursive functions such as factorial.][$"omega"$ 组合子有一个有用的推广，称为*不动点组合子*，可用来帮助定义阶乘之类的递归函数。]

#rule-box(conclusion: ([$"fix" = lambda f. (lambda x. f (lambda y. x x y)) (lambda x. f (lambda y. x x y))$],))

#bi[Like $"omega"$, the $"fix"$ combinator has an intricate, repetitive structure; it is difficult to understand just by reading its definition.][与 $"omega"$ 一样，$"fix"$ 组合子具有错综重复的结构；仅凭阅读其定义很难理解它。]

#bi[Probably the best way of getting some intuition about its behavior is to watch it work on a specific example.][要获得关于其行为的一些直觉，最好的办法大概是观察它在一个具体例子上的运作。]

#bi[Suppose we want to write a recursive function definition of the form $h = ⟨ "body containing" h ⟩$—i.e., we want to write a definition where the term on the right-hand side of the $=$ uses the very function that we are defining, as in the definition of factorial on page 52.][设我们想写一个形如 $h = ⟨ "body containing" h ⟩$ 的递归函数定义——也就是说，我们想写的定义中，等号右侧的项使用了我们正在定义的这个函数本身，就像第 52 页阶乘的定义那样。]

#bi[The intention is that the recursive definition should be “unrolled” at the point where it occurs; for example, the definition of factorial would intuitively be][其意图是让递归定义在它出现的位置「展开」；例如，阶乘的定义直观上会是]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
if n=0 then 1
else n * (if n-1=0 then 1
          else (n-1) * (if (n-2)=0 then 1
                       else (n-2) * ...))
```
]

#bi[or, in terms of Church numerals:][或者，用丘奇数表示：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
if realeq n c0 then c1
else times n (if realeq (prd n) c0 then c1
              else times (prd n)
                   (if realeq (prd (prd n)) c0 then c1
                    else times (prd (prd n)) ...))
```
]

#bi[This effect can be achieved using the $"fix"$ combinator by first defining $g = lambda f. ⟨ "body containing" f ⟩$ and then $h = "fix" g$.][使用 $"fix"$ 组合子可以达到这种效果：先定义 $g = lambda f. ⟨ "body containing" f ⟩$，然后令 $h = "fix" g$。]

#bi[For example, we can define the factorial function by][例如，我们可以这样定义阶乘函数：]

#block(width: 100%, above: 0.45em, below: 0.45em, inset: (left: 1.2em))[
  ```text
g = λfct. λn. if realeq n c0 then c1 else (times n (fct (prd n)));
factorial = fix g;
```
]

#bi[Figure 5-2 shows what happens to the term $"factorial" c_3$ during evaluation.][图 5-2 展示了项 $"factorial" c_3$ 在求值过程中的变化。]

#fig("assets/fig/fig_p089_0.png", [Figure 5-2: Evaluation of factorial $c_3$], [图 5-2：$"factorial" c_3$ 的求值], 92)

#bi[The key fact that makes this calculation work is that $"fct" n ->^* g "fct" n$.][使这个计算得以进行的关键事实是 $"fct" n ->^* g "fct" n$。]

#bi[That is, $"fct"$ is a kind of “self-replicator” that, when applied to an argument, supplies itself and $n$ as arguments to $g$.][也就是说，$"fct"$ 是一种「自我复制器」：当它被应用于一个参数时，把自身与该参数 $n$ 作为参数提供给 $g$。]

#bi[Wherever the first argument to $g$ appears in the body of $g$, we will get another copy of $"fct"$, which, when applied to an argument, will again pass itself and that argument to $g$, etc.][在 $g$ 的体中，凡是 $g$ 的第一个参数出现的地方，我们都会得到 $"fct"$ 的另一个副本；这个副本被应用于某个参数时，又会把自身和该参数传给 $g$，如此等等。]

#bi[Each time we make a recursive call using $"fct"$, we unroll one more copy of the body of $g$ and equip it with new copies of $"fct"$ that are ready to do the unrolling again.][每当我们用 $"fct"$ 进行一次递归调用，我们就多展开一份 $g$ 的体，并为它配备新的 $"fct"$ 副本，随时准备再次展开。]

#bi[#text(weight: "bold")[Exercise 5.2.9 [«]]: Why did we use a primitive $"if"$ in the definition of $g$, instead of the Church-boolean $"test"$ function on Church booleans? Show how to define the factorial function in terms of $"test"$ rather than $"if"$. #h(1fr) □][#text(weight: "bold")[练习 5.2.9 [«]]：为什么我们在 $g$ 的定义中使用原始 $"if"$，而不是丘奇布尔值上的 $"test"$ 函数？请说明如何用 $"test"$ 而非 $"if"$ 定义阶乘函数。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 5.2.10 [« «]]: Define a function $"churchnat"$ that converts a primitive natural number into the corresponding Church numeral. #h(1fr) □][#text(weight: "bold")[练习 5.2.10 [« «]]：定义一个函数 $"churchnat"$，把原始自然数转换为相应的丘奇数。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 5.2.11 [Recommended, « «]]: Use $"fix"$ and the encoding of lists from Exercise 5.2.8 to write a function that sums lists of Church numerals. #h(1fr) □][#text(weight: "bold")[练习 5.2.11［推荐，« «］]：使用 $"fix"$ 与练习 5.2.8 中的表编码，写一个对丘奇数表求和的函数。#h(1fr) □]

#subsec("", [Representation], [表示])

#p2[Before leaving our examples behind and proceeding to the formal definition of the lambda-calculus, we should pause for one final question: What, exactly, does it mean to say that the Church numerals represent ordinary numbers?][在抛开这些例子、进入 lambda 演算的形式定义之前，我们应当停下来问最后一个问题：说丘奇数表示普通数字，究竟是什么意思？]

#bi[To answer, we first need to remind ourselves of what the ordinary numbers are.][要回答这个问题，我们首先需要回想普通数字是什么。]

#bi[There are many (equivalent) ways to define them; the one we have chosen here (in Figure 3-2) is to give: • a constant $0$, • an operation $"iszero"$ mapping numbers to booleans, and • two operations, $"succ"$ and $"pred"$, mapping numbers to numbers.][定义它们有许多（等价的）方式；我们这里（在图 3-2 中）选择的是给出：• 一个常量 $0$，• 一个把数字映射到布尔值的运算 $"iszero"$，以及 • 两个把数字映射到数字的运算 $"succ"$ 与 $"pred"$。]

#bi[The behavior of the arithmetic operations is defined by the evaluation rules in Figure 3-2.][算术运算的行为由图 3-2 的求值规则定义。]

#bi[These rules tell us, for example, that $3$ is the successor of $2$, and that $"iszero" 0$ is $"true"$.][例如，这些规则告诉我们 $3$ 是 $2$ 的后继，且 $"iszero" 0$ 为 $"true"$。]

#bi[The Church encoding of numbers represents each of these elements as a lambda-term (i.e., a function):][丘奇数字编码把这些要素各自表示为一个 lambda 项（即一个函数）：]

#bi[• The term $c_0$ represents the number $0$.][• 项 $c_0$ 表示数字 $0$。]

#bi[• As we saw on page 64, there are also “non-canonical representations” of numbers as terms.][• 正如我们在第 64 页所见，数字作为项还有「非典范表示」。]

#bi[For example, $lambda s. lambda z. (lambda x. x) z$, which is behaviorally equivalent to $c_0$, also represents $0$.][例如，$lambda s. lambda z. (lambda x. x) z$ 与 $c_0$ 行为等价，它也表示 $0$。]

#bi[• The terms $"scc"$ and $"prd"$ represent the arithmetic operations $"succ"$ and $"pred"$, in the sense that, if $t$ is a representation of the number $n$, then $"scc" t$ evaluates to a representation of $n + 1$ and $"prd" t$ evaluates to a representation of $n - 1$ (or of $0$, if $n$ is $0$).][• 项 $"scc"$ 与 $"prd"$ 表示算术运算 $"succ"$ 与 $"pred"$，其意义是：若 $t$ 是数字 $n$ 的一个表示，则 $"scc" t$ 求值为 $n + 1$ 的一个表示，$"prd" t$ 求值为 $n - 1$ 的一个表示（若 $n$ 为 $0$，则为 $0$ 的表示）。]

#bi[• The term $"iszro"$ represents the operation $"iszero"$, in the sense that, if $t$ is a representation of $0$, then $"iszro" t$ evaluates to $"true"$, and if $t$ represents any number other than $0$, then $"iszro" t$ evaluates to $"false"$.][• 项 $"iszro"$ 表示运算 $"iszero"$，其意义是：若 $t$ 是 $0$ 的一个表示，则 $"iszro" t$ 求值为 $"true"$；若 $t$ 表示任何非零数字，则 $"iszro" t$ 求值为 $"false"$。]

#bi[Putting all this together, suppose we have a whole program that does some complicated calculation with numbers to yield a boolean result.][把这一切放在一起：设我们有一个完整的程序，它用数字做某种复杂的计算，最终得到一个布尔结果。]

#bi[If we replace all the numbers and arithmetic operations with lambda-terms representing them and evaluate the program, we will get the same result.][如果我们把所有数字与算术运算替换为表示它们的 lambda 项，再对程序求值，我们将得到同样的结果。]

#bi[Thus, in terms of their effects on the overall results of programs, there is no observable difference between the real numbers and their Church-numeral representation.][因此，就它们对程序整体结果的影响而言，真正的数字与它们的丘奇数表示之间没有可观察的差别。]

#sec("5.3", [Formalities], [形式化])

#p2[For the rest of the chapter, we consider the syntax and operational semantics of the lambda-calculus in more detail.][在本章余下部分，我们将更详细地考察 lambda 演算的语法与操作语义。]

#bi[Most of the structure we need is closely analogous to what we saw in Chapter 3 (to avoid repeating that structure verbatim, we address here just the pure lambda-calculus, unadorned with booleans or numbers).][我们所需的大部分结构都与第 3 章所见密切类似（为避免逐字重复那套结构，这里只讨论纯 lambda 演算，不附加布尔值或数字）。]

#bi[However, the operation of substituting a term for a variable involves some surprising subtleties.][然而，用一个项替换一个变量的操作涉及一些令人惊讶的微妙之处。]

#subsec("", [Syntax], [语法])

#p2[As in Chapter 3, the abstract grammar defining terms (on page 53) should be read as shorthand for an inductively defined set of abstract syntax trees.][与第 3 章一样，定义项的抽象语法（第 53 页）应被理解为一个归纳定义的抽象语法树集合的简写。]

#thm("Definition", "定义", "5.3.1", [Terms], [项])

#bi[Let $V$ be a countable set of variable names. The set of terms is the smallest set $cal(T)$ such that][设 $V$ 是一个可数的变量名集合。项之集合是满足以下条件的最小集合 $cal(T)$：]

#rule-box(conclusion: ([#align(left)[#stack(spacing: 4pt,
  [1. $x in cal(T)$ "for every" $x in V$;],
  [2. $"if" t_1 in cal(T) "and" x in V$, $"then" lambda x. t_1 in cal(T)$;],
  [3. $"if" t_1 in cal(T) "and" t_2 in cal(T)$, $"then" t_1 t_2 in cal(T)$. $quad square$],
)]],))

#bi[The size of a term $t$ can be defined exactly as we did for arithmetic expressions in Definition 3.3.2.][项 $t$ 的大小可以完全按照我们在定义 3.3.2 中对算术表达式所做的那样定义。]

#bi[More interestingly, we can give a simple inductive definition of the set of variables appearing free in a lambda-term.][更有意思的是，我们可以为 lambda 项中自由出现的变量之集合给出一个简单的归纳定义。]

#thm("Definition", "定义", "5.3.2", [Free variables], [自由变量])

#bi[The set of free variables of a term $t$, written $"FV"(t)$, is defined as follows:][项 $t$ 的自由变量集合写作 $"FV"(t)$，定义如下：]

#rule-box(conclusion: ([#align(left)[#stack(spacing: 4pt,
  [$"FV"(x) = {x}$],
  [$"FV"(lambda x. t_1) = "FV"(t_1) without {x}$],
  [$"FV"(t_1 t_2) = "FV"(t_1) union "FV"(t_2)$ $quad square$],
)]],))

#bi[#text(weight: "bold")[Exercise 5.3.3 [« «]]: Give a careful proof that $|"FV"(t)| <= "size"(t)$ for every term $t$. #h(1fr) □][#text(weight: "bold")[练习 5.3.3 [« «]]：给出一个仔细的证明，说明对每个项 $t$ 都有 $|"FV"(t)| <= "size"(t)$。#h(1fr) □]

#subsec("", [Substitution], [替换])

#p2[The operation of substitution turns out to be quite tricky, when examined in detail.][仔细考察之下，替换操作其实相当微妙。]

#bi[In this book, we will actually use two different definitions, each optimized for a different purpose.][本书实际上会使用两个不同的定义，各自针对不同的目的作了优化。]

#bi[The first, introduced in this section, is compact and intuitive, and works well for examples and in mathematical definitions and proofs.][第一个定义在本节引入，紧凑而直观，适用于例子以及数学定义与证明。]

#bi[The second, developed in Chapter 6, is notationally heavier, depending on an alternative “de Bruijn presentation” of terms in which named variables are replaced by numeric indices, but is more convenient for the concrete ML implementations discussed in later chapters.][第二个定义在第 6 章展开，记法上更繁重，依赖于项的另一种「de Bruijn 表示」——用数字下标代替具名变量——但对后面各章讨论的具体 ML 实现更方便。]

#p2[It is instructive to arrive at a definition of substitution via a couple of wrong attempts.][通过几个错误的尝试来抵达替换的定义，是很有启发性的。]

#bi[First, let’s try the most naive possible recursive definition. (Formally, we are defining a function $[x |-> s]$ by induction over its argument $t$.)][首先，让我们尝试最朴素的递归定义。（形式上，我们是在对函数 $[x |-> s]$ 的参数 $t$ 作归纳来定义这个函数。）]

#rule-box(conclusion: ([#align(left)[#stack(spacing: 4pt,
  [$[x |-> s]x = s$],
  [$[x |-> s]y = y quad "if" x != y$],
  [$[x |-> s](lambda y. t_1) = lambda y. [x |-> s]t_1$],
  [$[x |-> s](t_1 t_2) = ([x |-> s]t_1) ([x |-> s]t_2)$],
)]],))

#bi[This definition works fine for most examples.][这个定义对大多数例子都工作得很好。]

#bi[For instance, it gives $[x |-> (lambda z. z w)](lambda y.x) = lambda y. lambda z. z w$, which matches our intuitions about how substitution should behave.][例如，它给出 $[x |-> (lambda z. z w)](lambda y.x) = lambda y. lambda z. z w$，这与我们对替换应如何行为的直觉相符。]

#bi[However, if we are unlucky with our choice of bound variable names, the definition breaks down.][然而，如果我们对约束变量名的选择不走运，这个定义就会失效。]

#bi[For example:][例如：]

#rule-box(conclusion: ([$[x |-> y](lambda x.x) = lambda x.y$],))

#bi[This conflicts with the basic intuition about functional abstractions that the names of bound variables do not matter—the identity function is exactly the same whether we write it $lambda x.x$ or $lambda y.y$ or $lambda "franz". "franz"$.][这与关于函数式抽象的基本直觉相冲突：约束变量的名字无关紧要——无论我们把恒等函数写成 $lambda x.x$、$lambda y.y$ 还是 $lambda "franz". "franz"$，它都完全相同。]

#bi[If these do not behave exactly the same under substitution, then they will not behave the same under reduction either, which seems wrong.][如果它们在替换下行为并不完全相同，那么它们在归约下也不会行为相同，这看起来是错的。]

#bi[Clearly, the first mistake that we’ve made in the naive definition of substitution is that we have not distinguished between free occurrences of a variable $x$ in a term $t$ (which should get replaced during substitution) and bound ones, which should not.][显然，我们在替换的朴素定义中所犯的第一个错误，是没有区分项 $t$ 中变量 $x$ 的自由出现（替换时应当被替换掉）与约束出现（不应当被替换）。]

#bi[When we reach an abstraction binding the name $x$ inside of $t$, the substitution operation should stop.][当我们遇到 $t$ 内部一个绑定名字 $x$ 的抽象时，替换操作就应当停止。]

#bi[This leads to the next attempt:][这引出了下一次尝试：]

#rule-box(conclusion: ([#align(left)[#stack(spacing: 4pt,
  [$[x |-> s]x = s$],
  [$[x |-> s]y = y quad "if" y != x$],
  [$[x |-> s](lambda y. t_1) = cases(lambda y. t_1 quad "if" y = x, lambda y. [x |-> s]t_1 quad "if" y != x)$],
  [$[x |-> s](t_1 t_2) = ([x |-> s]t_1) ([x |-> s]t_2)$],
)]],))

#bi[This is better, but still not quite right.][这好一些，但仍不完全正确。]

#bi[For example, consider what happens when we substitute the term $z$ for the variable $x$ in the term $lambda z.x$:][例如，考虑把项 $z$ 替换到项 $lambda z.x$ 中变量 $x$ 的位置会发生什么：]

#rule-box(conclusion: ([$[x |-> z](lambda z.x) = lambda z.z$],))

#bi[This time, we have made essentially the opposite mistake: we’ve turned the constant function $lambda z.x$ into the identity function!][这一次，我们犯了本质上相反的错误：我们把常函数 $lambda z.x$ 变成了恒等函数！]

#bi[Again, this occurred only because we happened to choose $z$ as the name of the bound variable in the constant function, so something is clearly still wrong.][同样，这只是因为我们碰巧选了 $z$ 作为常函数中约束变量的名字，所以显然还有什么地方不对。]

#bi[This phenomenon of free variables in a term $s$ becoming bound when $s$ is naively substituted into a term $t$ is called *variable capture*.][当项 $s$ 被朴素地替换到项 $t$ 中时，$s$ 中的自由变量变成约束变量，这种现象称为*变量捕获*。]

#bi[To avoid it, we need to make sure that the bound variable names of $t$ are kept distinct from the free variable names of $s$.][为避免它，我们需要确保 $t$ 的约束变量名与 $s$ 的自由变量名保持不同。]

#bi[A substitution operation that does this correctly is called *capture-avoiding substitution*.][能正确做到这一点的替换操作称为*避免捕获的替换*。]

#bi[(This is almost always what is meant by the unqualified term “substitution.”)][（不加限定的「替换」一词几乎总是指这个意思。）]

#bi[We can achieve the desired effect by adding another side condition to the second clause of the abstraction case:][我们可以通过在抽象情形的第二个子句上再加一个附带条件来达到所需效果：]

#rule-box(conclusion: ([#align(left)[#stack(spacing: 4pt,
  [$[x |-> s]x = s$],
  [$[x |-> s]y = y quad "if" y != x$],
  [$[x |-> s](lambda y. t_1) = cases(lambda y. t_1 quad "if" y = x, lambda y. [x |-> s]t_1 quad "if" y != x "and" y in.not "FV"(s))$],
  [$[x |-> s](t_1 t_2) = ([x |-> s]t_1) ([x |-> s]t_2)$],
)]],))

#bi[Now we are almost there: this definition of substitution does the right thing when it does anything at all.][现在我们几乎成功了：这个替换定义只要给出结果，做的就是正确的事情。]

#bi[The problem now is that our last fix has changed substitution into a partial operation.][现在的问题是，我们最后的修补把替换变成了一个部分运算。]

#bi[For example, the new definition does not give any result at all for $[x |-> y z](lambda y. x y)$: the bound variable $y$ of the term being substituted into is not equal to $x$, but it does appear free in $(y z)$, so none of the clauses of the definition apply.][例如，新定义对 $[x |-> y z](lambda y. x y)$ 完全给不出结果：被替换进去的项的约束变量 $y$ 不等于 $x$，但它确实自由出现于 $(y z)$ 中，因此定义的任何子句都不适用。]

#bi[One common fix for this last problem in the type systems and lambda-calculus literature is to work with terms “up to renaming of bound variables.”][类型系统与 lambda 演算文献中对这个问题的常见补救办法，是在「约束变量重命名意义下」处理项。]

#bi[(Church used the term *alpha-conversion* for the operation of consistently renaming a bound variable in a term.)][（Church 用术语*α-转换*指称在一个项中一致地重命名一个约束变量的操作。）]

#bi[This terminology is still common—we could just as well say that we are working with terms “up to alpha-conversion.”][这个术语至今仍很常见——我们也完全可以说，我们是在「α-转换意义下」处理项。]

#thm("Convention", "约定", "5.3.4", "", "")

#bi[Terms that differ only in the names of bound variables are interchangeable in all contexts. #h(1fr) □][仅在约束变量名字上不同的项，在所有上下文中都可以互换。#h(1fr) □]

#bi[What this means in practice is that the name of any $lambda$-bound variable can be changed to another name (consistently making the same change in the body of the $lambda$), at any point where this is convenient.][这在实践中的意思是：任何 $lambda$ 约束变量的名字都可以改成另一个名字（并在 $lambda$ 的体中一致地作同样的改动），只要这样做方便。]

#bi[For example, if we want to calculate $[x |-> y z](lambda y. x y)$, we first rewrite $(lambda y. x y)$ as, say, $(lambda w. x w)$.][例如，若要计算 $[x |-> y z](lambda y. x y)$，我们先把 $(lambda y. x y)$ 重写为譬如 $(lambda w. x w)$。]

#bi[We then calculate $[x |-> y z](lambda w. x w)$, giving $(lambda w. y z w)$.][然后计算 $[x |-> y z](lambda w. x w)$，得到 $(lambda w. y z w)$。]

#bi[This convention renders the substitution operation “as good as total,” since whenever we find ourselves about to apply it to arguments for which it is undefined, we can rename as necessary, so that the side conditions are satisfied.][这条约定使替换运算「几乎就是全函数」：每当我们发现自己即将把它应用于未定义的参数时，都可以按需重命名，使附带条件得到满足。]

#bi[Indeed, having adopted this convention, we can formulate the definition of substitution a little more tersely.][事实上，采纳这条约定后，我们可以把替换的定义表述得更简洁一些。]

#bi[The first clause for abstractions can be dropped, since we can always assume (renaming if necessary) that the bound variable $y$ is different from both $x$ and the free variables of $s$.][关于抽象的第一个子句可以删去，因为我们总可以（在必要时重命名）假定约束变量 $y$ 不同于 $x$ 以及 $s$ 的自由变量。]

#bi[This yields the final form of the definition.][这就得到该定义的最终形式。]

#thm("Definition", "定义", "5.3.5", [Substitution], [替换])

#rule-box(conclusion: ([#align(left)[#stack(spacing: 4pt,
  [$[x |-> s]x = s$],
  [$[x |-> s]y = y quad "if" y != x$],
  [$[x |-> s](lambda y. t_1) = lambda y. [x |-> s]t_1 quad "if" y != x "and" y in.not "FV"(s)$],
  [$[x |-> s](t_1 t_2) = ([x |-> s]t_1) ([x |-> s]t_2)$ $quad square$],
)]],))

#fig("assets/fig/fig_p094_0.png", [Figure 5-3: Untyped lambda-calculus ($lambda$)], [图 5-3：无类型 lambda 演算（$lambda$）], 100)

#subsec("", [Operational Semantics], [操作语义])

#p2[The operational semantics of lambda-terms is summarized in Figure 5-3.][lambda 项的操作语义汇总于图 5-3。]

#bi[The set of values here is more interesting than we saw in the case of arithmetic expressions.][这里的值集合比我们在算术表达式情形所见的有意思得多。]

#bi[Since (call-by-value) evaluation stops when it reaches a lambda, values can be arbitrary lambda-terms.][由于（传值）求值在到达一个 lambda 时停止，值可以是任意的 lambda 项。]

#bi[The evaluation relation appears in the right-hand column of the figure.][求值关系出现在图的右栏。]

#bi[As in evaluation for arithmetic expressions, there are two sorts of rules: the computation rule $"E-AppAbs"$ and the congruence rules $"E-App1"$ and $"E-App2"$.][与算术表达式的求值一样，这里有两类规则：计算规则 $"E-AppAbs"$ 以及同余规则 $"E-App1"$ 与 $"E-App2"$。]

#rule-box(
  label: "E-App1",
  premises: ([$t_1 -> t'_1$],),
  conclusion: ([$t_1 t_2 -> t'_1 t_2$],),
)

#rule-box(
  label: "E-App2",
  premises: ([$t_2 -> t'_2$],),
  conclusion: ([$v_1 t_2 -> v_1 t'_2$],),
)

#rule-box(
  label: "E-AppAbs",
  premises: (),
  conclusion: ([$(lambda x. t_(12)) v_2 -> [x |-> v_2] t_(12)$],),
)

#bi[Notice how the choice of metavariables in these rules helps control the order of evaluation.][请注意这些规则中元变量的选择如何帮助控制求值顺序。]

#bi[Since $v_2$ ranges only over values, the left-hand side of rule $"E-AppAbs"$ can match any application whose right-hand side is a value.][由于 $v_2$ 的取值范围仅为值，规则 $"E-AppAbs"$ 的左侧可以匹配任何右侧为值的应用。]

#bi[Similarly, rule $"E-App1"$ applies to any application whose left-hand side is not a value, since $t_1$ can match any term whatsoever, but the premise further requires that $t_1$ can take a step.][类似地，规则 $"E-App1"$ 适用于任何左侧不是值的应用，因为 $t_1$ 可以匹配任意项，但前提进一步要求 $t_1$ 能走一步。]

#bi[$"E-App2"$, on the other hand, cannot fire until the left-hand side is a value so that it can be bound to the value-metavariable $v$.][另一方面，$"E-App2"$ 要等到左侧成为值、从而能绑定到值元变量 $v$ 时才能触发。]

#bi[Taken together, these rules completely determine the order of evaluation for an application $t_1 t_2$: we first use $"E-App1"$ to reduce $t_1$ to a value, then use $"E-App2"$ to reduce $t_2$ to a value, and finally use $"E-AppAbs"$ to perform the application itself.][合起来，这些规则完全确定了应用 $t_1 t_2$ 的求值顺序：我们先用 $"E-App1"$ 把 $t_1$ 归约为值，再用 $"E-App2"$ 把 $t_2$ 归约为值，最后用 $"E-AppAbs"$ 执行应用本身。]

#bi[#text(weight: "bold")[Exercise 5.3.6 [« «]]: Adapt these rules to describe the other three strategies for evaluation—full beta-reduction, normal-order, and lazy evaluation. #h(1fr) □][#text(weight: "bold")[练习 5.3.6 [« «]]：调整这些规则，以描述另外三种求值策略——完全 β-归约、正规序与惰性求值。#h(1fr) □]

#bi[Note that, in the pure lambda-calculus, lambda-abstractions are the only possible values, so if we reach a state where $"E-App1"$ has succeeded in reducing $t_1$ to a value, then this value must be a lambda-abstraction.][注意，在纯 lambda 演算中，lambda 抽象是唯一可能的值，因此若我们到达某个状态，其中 $"E-App1"$ 已成功把 $t_1$ 归约为值，那么这个值必定是一个 lambda 抽象。]

#bi[This observation fails, of course, when we add other constructs such as primitive booleans to the language, since these introduce forms of values other than abstractions.][当然，当我们向语言加入原始布尔值等其他构造时，这一观察就不成立了，因为这些构造引入了抽象之外的值形式。]

#bi[#text(weight: "bold")[Exercise 5.3.7 [« «]]: Exercise 3.5.16 gave an alternative presentation of the operational semantics of booleans and arithmetic expressions in which stuck terms are defined to evaluate to a special constant $"wrong"$. Extend this semantics to $lambda_"NB"$. #h(1fr) □][#text(weight: "bold")[练习 5.3.7 [« «]]：练习 3.5.16 给出了布尔值与算术表达式操作语义的一种替代表述，其中停滞的项被定义为求值到一个特殊常量 $"wrong"$。请把这种语义扩充到 $lambda_"NB"$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 5.3.8 [« «]]: Exercise 4.2.2 introduced a “big-step” style of evaluation for arithmetic expressions, where the basic evaluation relation is “term $t$ evaluates to final result $v$.” Show how to formulate the evaluation rules for lambda-terms in the big-step style. #h(1fr) □][#text(weight: "bold")[练习 5.3.8 [« «]]：练习 4.2.2 为算术表达式引入了「大步」风格的求值，其基本求值关系是「项 $t$ 求值为最终结果 $v$」。请说明如何用大步风格表述 lambda 项的求值规则。#h(1fr) □]

#sec("5.4", [Notes], [注记])

#p2[The untyped lambda-calculus was developed by Church and his co-workers in the 1920s and ’30s (Church, 1941).][无类型 lambda 演算由 Church 及其合作者在 20 世纪 20 年代至 30 年代发展起来（Church, 1941）。]

#bi[The standard text for all aspects of the untyped lambda-calculus is Barendregt (1984); Hindley and Seldin (1986) is less comprehensive, but more accessible.][关于无类型 lambda 演算各个方面的标准教材是 Barendregt（1984）；Hindley 与 Seldin（1986）不那么全面，但更易读。]

#bi[Barendregt’s article (1990) in the Handbook of Theoretical Computer Science is a compact survey.][Barendregt 在《Handbook of Theoretical Computer Science》中的文章（1990）是一篇紧凑的综述。]

#bi[Material on lambda-calculus can also be found in many textbooks on functional programming languages (e.g. Abelson and Sussman, 1985; Friedman, Wand, and Haynes, 2001; Peyton Jones and Lester, 1992) and programming language semantics (e.g. Schmidt, 1986; Gunter, 1992; Winskel, 1993; Mitchell, 1996).][关于 lambda 演算的材料也可以在许多函数式程序设计语言教材（例如 Abelson and Sussman, 1985; Friedman, Wand, and Haynes, 2001; Peyton Jones and Lester, 1992）与程序设计语言语义教材（例如 Schmidt, 1986; Gunter, 1992; Winskel, 1993; Mitchell, 1996）中找到。]

#bi[A systematic method for encoding a wide variety of data structures as lambda-terms can be found in Böhm and Berarducci (1985).][把各种各样的数据结构编码为 lambda 项的系统方法可见于 Böhm 与 Berarducci（1985）。]

#p2[Despite its name, Curry denied inventing the idea of currying.][尽管柯里化以他的名字命名，Curry 却否认自己发明了柯里化的想法。]

#bi[It is commonly credited to Schönfinkel (1924), but the underlying idea was familiar to a number of 19th-century mathematicians, including Frege and Cantor.][它通常被归功于 Schönfinkel（1924），但其背后的想法对包括 Frege 与 Cantor 在内的若干 19 世纪数学家来说并不陌生。]

#epigraph[There may, indeed, be other applications of the system than its use as a logic. —Alonzo Church, 1932][这个系统确实还可能有别的用途，而不只是被当作一种逻辑来使用。——Alonzo Church，1932]


