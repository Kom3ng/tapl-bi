#import "../template.typ": *

#chapter("3", [Untyped Arithmetic Expressions], [无类型的算术表达式])

#bi[To talk rigorously about type systems and their properties, we need to start by dealing formally with some more basic aspects of programming languages.][要严格地讨论类型系统及其性质，我们必须从形式化地处理程序设计语言的一些更为基本的方面入手。]

#bi[In particular, we need clear, precise, and mathematically tractable tools for expressing and reasoning about the syntax and semantics of programs.][特别地，我们需要清晰、精确、在数学上易于处理的工具，用来表达和推理程序的语法与语义。]

#p2[This chapter and the next develop the required tools for a small language of numbers and booleans.][本章与下一章将为一个由数值与布尔值构成的小语言开发所需的工具。]

#bi[This language is so trivial as to be almost beneath consideration, but it serves as a straightforward vehicle for the introduction of several fundamental concepts—abstract syntax, inductive definitions and proofs, evaluation, and the modeling of run-time errors.][这个语言简单到几乎不值一提，但它充当了一个直截了当的载体，用来引入若干基本概念——抽象语法、归纳定义与归纳证明、求值，以及运行时错误的建模。]

#bi[Chapters 5 through 7 elaborate the same story for a much more powerful language, the untyped lambda-calculus, where we must also deal with name binding and substitution.][第 5 章到第 7 章把同样的故事展开到一个强大得多的语言——无类型 lambda 演算——上，在那里我们还必须处理名字绑定与替换。]

#bi[Looking further ahead, Chapter 8 commences the study of type systems proper, returning to the simple language of the present chapter and using it to introduce basic concepts of static typing.][再往后看，第 8 章开始正式研究类型系统：它回到本章这个简单的语言，用它引入静态类型的基本概念。]

#bi[Chapter 9 extends these concepts to the lambda-calculus.][第 9 章把这些概念推广到 lambda 演算。]

#sec("3.1", [Introduction], [引言])

#bi[The language used in this chapter contains just a handful of syntactic forms: the boolean constants $"true"$ and $"false"$, conditional expressions, the numeric constant $0$, the arithmetic operators $"succ"$ (successor) and $"pred"$ (predecessor), and a testing operation $"iszero"$ that returns $"true"$ when it is applied to $0$ and $"false"$ when it is applied to some other number.][本章使用的语言只有寥寥几种语法形式：布尔常量 $"true"$ 与 $"false"$、条件表达式、数值常量 $0$、算术运算符 $"succ"$（后继）与 $"pred"$（前驱），以及一个测试运算 $"iszero"$——它作用于 $0$ 时返回 $"true"$，作用于其他数值时返回 $"false"$。]

#bi[These forms can be summarized compactly by the following grammar.][这些形式可以用下面的语法紧凑地概括。]

#grammar((
  ([$t$], [#grid(columns: (auto, auto, auto), column-gutter: 1.5em, row-gutter: 3.5pt,
      [$"true"$], [_constant true_], [常量 $"true"$],
      [$"false"$], [_constant false_], [常量 $"false"$],
      [$"if" t "then" t "else" t$], [_conditional_], [条件表达式],
      [$0$], [_constant zero_], [常量零],
      [$"succ" t$], [_successor_], [后继],
      [$"pred" t$], [_predecessor_], [前驱],
      [$"iszero" t$], [_zero test_], [零测试],
    )]),
))

#bi[The conventions used in this grammar (and throughout the book) are close to those of standard BNF (cf. Aho, Sethi, and Ullman, 1986).][本语法（以及全书）所用的约定接近标准 BNF 的约定（参看 Aho、Sethi 与 Ullman，1986）。]

#bi[The first line ($t ::=$) declares that we are defining the set of terms, and that we are going to use the letter $t$ to range over terms.][第一行（$t ::=$）声明我们正在定义项的集合，并将用字母 $t$ 来代表项。]

#bi[Each line that follows gives one alternative syntactic form for terms. At every point where the symbol $t$ appears, we may substitute any term.][随后每一行给出项的一种候选语法形式。凡出现符号 $t$ 的地方，我们都可以代入任意项。]

#bi[The italicized phrases on the right are just comments.][右侧的斜体短语只是注释。]

#p2[The symbol $t$ in the right-hand sides of the rules of this grammar is called a *metavariable*.][本语法各规则右部出现的符号 $t$ 称为*元变量*。]

#bi[It is a variable in the sense that it is a place-holder for some particular term, and “meta” in the sense that it is not a variable of the object language—the simple programming language whose syntax we are currently describing—but rather of the metalanguage—the notation in which the description is given.][它之所以是变量，是因为它充当某个特定项的占位符；它之所以冠以「元」，是因为它不是对象语言——我们当前正在描述其语法的这个简单程序设计语言——的变量，而是元语言——用来给出该描述的那套记号——的变量。]

#bi[(In fact, the present object language doesn't even have variables; we'll introduce them in Chapter 5.)][（事实上，眼前这个对象语言甚至没有变量；我们将在第 5 章引入它们。）]

#bi[The prefix meta- comes from meta-mathematics, the subfield of logic whose subject matter is the mathematical properties of systems for mathematical and logical reasoning (which includes programming languages).][前缀「元」（meta-）来自元数学，这是逻辑学的一个分支，其研究对象是用于数学与逻辑推理的系统（其中包括程序设计语言）的数学性质。]

#bi[This field also gives us the term *metatheory*, meaning the collection of true statements that we can make about some particular logical system (or programming language)—and, by extension, the study of such statements.][这个领域还给了我们*元理论*一词，意即我们能够就某个特定逻辑系统（或程序设计语言）作出的全部真陈述的集合——引申而言，也指对这些陈述的研究。]

#bi[Thus, phrases like “metatheory of subtyping” in this book can be understood as, “the formal study of the properties of systems with subtyping.”][因此，本书中诸如「子类型化的元理论」这样的短语，可以理解为「对带子类型化的系统的性质所作的形式研究」。]

#p2[Throughout the book, we use the metavariable $t$, as well as nearby letters such as $s$, $u$, and $r$ and variants such as $t_1$ and $s'$, to stand for terms of whatever object language we are discussing at the moment; other letters will be introduced as we go along, standing for expressions drawn from other syntactic categories.][在全书范围内，我们用元变量 $t$，以及 $s$、$u$、$r$ 等邻近字母和 $t_1$、$s'$ 等变体，来代表我们当下所讨论的任意对象语言中的项；随着讨论的展开，我们还会引入其他字母，用来代表取自其他语法范畴的表达式。]

#bi[A complete summary of metavariable conventions can be found in Appendix B.][元变量约定的完整汇总见附录 B。]

#p2[For the moment, the words *term* and *expression* are used interchangeably.][眼下，*项*与*表达式*这两个词可以互换使用。]

#bi[Starting in Chapter 8, when we begin discussing calculi with additional syntactic categories such as types, we will use *expression* for all sorts of syntactic phrases (including term expressions, type expressions, kind expressions, etc.), reserving *term* for the more specialized sense of phrases representing computations (i.e., phrases that can be substituted for the metavariable $t$).][从第 8 章开始，当我们讨论带有类型这类额外语法范畴的演算时，我们将用*表达式*泛指各种语法短语（包括项表达式、类型表达式、种类表达式等等），而把*项*保留给更专门的含义，即表示计算的短语（也就是可以代入元变量 $t$ 的短语）。]

#p2[A program in the present language is just a term built from the forms given by the grammar above. Here are some examples of programs, along with the results of evaluating them:][本语言中的程序，就是由上述语法给出的形式构造起来的项。下面是一些程序的例子，以及对它们求值的结果：]

```
if false then 0 else 1;
   ▶ 1
iszero (pred (succ 0));
   ▶ true
```

#bi[Throughout the book, the symbol $triangle.filled.r$ is used to display the results of evaluating examples. (For brevity, results will be elided when they are obvious or unimportant.)][在全书范围内，符号 $triangle.filled.r$ 用来展示各例子的求值结果。（为简洁起见，当结果显而易见或不重要时，将省略不写。）]

#bi[During typesetting, examples are automatically processed by the implementation corresponding to the formal system under discussion ($"arith"$ here); the displayed responses are the implementation's actual output.][在排版过程中，各例子会交由所讨论的形式系统对应的实现（这里是 $"arith"$）自动处理；所展示的响应就是该实现的实际输出。]

#p2[In examples, compound arguments to $"succ"$, $"pred"$, and $"iszero"$ are enclosed in parentheses for readability.][在例子中，为便于阅读，$"succ"$、$"pred"$ 与 $"iszero"$ 的复合参数都用括号括起来。]

#bi[Parentheses are not mentioned in the grammar of terms, which defines only their abstract syntax.][项的语法中并未提到括号，它只定义项的抽象语法。]

#bi[Of course, the presence or absence of parentheses makes little difference in the extremely simple language that we are dealing with at the moment: parentheses are usually used to resolve ambiguities in the grammar, but this grammar does not have any ambiguities—each sequence of tokens can be parsed as a term in at most one way.][当然，在我们眼下所处理的这个极其简单的语言里，括号的有无并没有多大区别：括号通常用来消解语法中的歧义，而本语法没有任何歧义——每个词法单元序列至多只有一种方式被解析为项。]

#bi[We will return to the discussion of parentheses and abstract syntax in Chapter 5 (p. 52).][我们将在第 5 章（第 52 页）回到关于括号与抽象语法的讨论。]

#p2[For brevity in examples, we use standard arabic numerals for numbers, which are represented formally as nested applications of $"succ"$ to $0$.][为在例子中保持简洁，数值我们用标准的阿拉伯数字书写，而在形式上一律表示为一层层嵌套作用于 $0$ 的 $"succ"$。]

#bi[For example, $"succ"("succ"("succ"(0)))$ is written as $3$.][例如，$"succ"("succ"("succ"(0)))$ 写作 $3$。]

#p2[The results of evaluation are terms of a particularly simple form: they will always be either boolean constants or numbers (nested applications of zero or more instances of $"succ"$ to $0$).][求值的结果是形式特别简单的项：它们总是布尔常量或数值（零个或多个 $"succ"$ 嵌套作用于 $0$）。]

#bi[Such terms are called *values*, and they will play a special role in our formalization of the evaluation order of terms.][这样的项称为*值*，它们将在我们对项求值顺序的形式化中扮演特殊角色。]

#p2[Notice that the syntax of terms permits the formation of some dubious-looking terms like $"succ true"$ and $"if 0 then 0 else 0"$.][请注意，项的语法允许构造一些看起来可疑的项，例如 $"succ true"$ 和 $"if 0 then 0 else 0"$。]

#bi[We shall have more to say about such terms later—indeed, in a sense they are precisely what makes this tiny language interesting for our purposes, since they are examples of the sorts of nonsensical programs we will want a type system to exclude.][后面我们会更多地谈论这类项——从某种意义上说，正是这类项使这个微小的语言对我们的目的而言变得有意思，因为它们正是我们希望类型系统排除掉的那类无意义程序的实例。]

#sec("3.2", [Syntax], [语法])

#bi[There are several equivalent ways of defining the syntax of our language. We have already seen one in the grammar on page 24.][定义本语言语法有若干等价的方式。我们已经在第 24 页的语法中看到了一种。]

#bi[This grammar is actually just a compact notation for the following inductive definition:][这个语法实际上只是下述归纳定义的一种紧凑记号：]

#thm("Definition", "定义", "3.2.1", [Terms, inductively], [项，归纳定义])

#bi[The set of terms is the smallest set $T$ such that][项集是满足下列条件的最小集合 $T$：]

#bi[1. ${"true", "false", 0} subset.eq T$;][1. ${"true", "false", 0} subset.eq T$；]

#bi[2. if $t_1 in T$, then ${"succ" t_1, "pred" t_1, "iszero" t_1} subset.eq T$;][2. 若 $t_1 in T$，则 ${"succ" t_1, "pred" t_1, "iszero" t_1} subset.eq T$；]

#bi[3. if $t_1 in T$, $t_2 in T$, and $t_3 in T$, then $"if" t_1 "then" t_2 "else" t_3 in T$. #h(1fr) □][3. 若 $t_1 in T$、$t_2 in T$ 且 $t_3 in T$，则 $"if" t_1 "then" t_2 "else" t_3 in T$。#h(1fr) □]

#p2[Since inductive definitions are ubiquitous in the study of programming languages, it is worth pausing for a moment to examine this one in detail.][由于归纳定义在程序设计语言研究中无处不在，值得花点时间仔细考察这个定义。]

#bi[The first clause tells us three simple expressions that are in $T$.][第一条告诉我们三个属于 $T$ 的简单表达式。]

#bi[The second and third clauses give us rules by which we can judge that certain compound expressions are in $T$.][第二、三条则给出一些规则，据此可以判定某些复合表达式属于 $T$。]

#bi[Finally, the word “smallest” tells us that $T$ has no elements besides the ones required by these three clauses.][最后，「最小」一词告诉我们：除了这三条所要求的元素之外，$T$ 没有别的元素。]

#p2[Like the grammar on page 24, this definition says nothing about the use of parentheses to mark compound subterms. Formally, what's really going on is that we are defining $T$ as a set of trees, not as a set of strings.][与第 24 页的语法一样，这个定义没有提及用括号标记复合子项。形式地说，这里真正发生的事情是：我们把 $T$ 定义为一个树集，而不是一个字符串集。]

#bi[The use of parentheses in examples is just a way of clarifying the relation between the linearized form of terms that we write on the page and the real underlying tree form.][例子中使用括号，只是为了澄清我们在纸面上写下的项的线性化形式与真正底层的树形形式之间的关系。]

#p2[A different shorthand for the same inductive definition of terms employs the two-dimensional inference rule format commonly used in “natural deduction style” presentations of logical systems:][同一套项归纳定义还有另一种简写，它采用在逻辑系统的「自然演绎风格」表述中常用的二维推理规则格式：]

#thm("Definition", "定义", "3.2.2", [Terms, by inference rules], [项，由推理规则定义])

#bi[The set of terms is defined by the following rules:][项集由下列规则定义：]

#rule-box(
  conclusion: (([$"true" in T$], [$"false" in T$], [$0 in T$]),),
)

#rule-box(
  premises: (([$t_1 in T$], [$t_1 in T$], [$t_1 in T$]),),
  conclusion: (([$"succ" t_1 in T$], [$"pred" t_1 in T$], [$"iszero" t_1 in T$]),),
)

#rule-box(
  premises: (([$t_1 in T$], [$t_2 in T$], [$t_3 in T$]),),
  conclusion: ([$"if" t_1 "then" t_2 "else" t_3 in T$],),
)

#p2[The first three rules here restate the first clause of Definition 3.2.1; the next four capture clauses (2) and (3).][这里前三条规则重述了定义 3.2.1 的第一条；接下来的四条则对应第（2）、（3）条。]

#bi[Each rule is read, “If we have established the statements in the premise(s) listed above the line, then we may derive the conclusion below the line.”][每条规则读作：「如果我们已经确立了横线上方所列前提中的陈述，那么就可以导出横线下方的结论。」]

#bi[The fact that $T$ is the smallest set satisfying these rules is often (as here) not stated explicitly.][「$T$ 是满足这些规则的最小集合」这一事实往往（如这里一样）并不明确写出。]

#p2[Two points of terminology deserve mention.][有两点术语值得一提。]

#bi[First, rules with no premises (like the first three above) are often called *axioms*.][第一，没有前提的规则（如上面前三条）常称为*公理*。]

#bi[In this book, the term *inference rule* is used generically to include both axioms and “proper rules” with one or more premises.][在本书中，*推理规则*一词作泛称使用，既包括公理，也包括带一个或多个前提的「真正规则」。]

#bi[Axioms are usually written with no bar, since there is nothing to go above it.][公理通常不画横线，因为横线上方没有东西可写。]

#bi[Second, to be completely pedantic, what we are calling “inference rules” are actually *rule schemas*, since their premises and conclusions may include metavariables.][第二，完全吹毛求疵地说，我们所谓的「推理规则」其实是*规则模式*，因为其前提与结论中可能含有元变量。]

#bi[Formally, each schema represents the infinite set of concrete rules that can be obtained by replacing each metavariable consistently by all phrases from the appropriate syntactic category—i.e., in the rules above, replacing each $t$ by every possible term.][形式地说，每个模式代表一个无限的规则集：把每个元变量一致地替换为相应语法范畴中的任意短语，就得到其中的具体规则——也就是在上面的规则中，把每个 $t$ 替换为任意一个项。]

#p2[Finally, here is yet another definition of the same set of terms in a slightly different, more “concrete” style that gives an explicit procedure for generating the elements of $T$.][最后，这里还有同一项集的另一种定义，风格略有不同、更为「具体」，它给出了生成 $T$ 中元素的明确步骤。]

#thm("Definition", "定义", "3.2.3", [Terms, concretely], [项，具体定义])

#bi[For each natural number $i$, define a set $S_i$ as follows:][对每个自然数 $i$，如下定义一个集合 $S_i$：]

#align(center)[$ S_0 = emptyset $]

#align(center)[$
  S_(i+1) &= {"true", "false", 0} \
  &union {"succ" t_1, "pred" t_1, "iszero" t_1 | t_1 in S_i} \
  &union {"if" t_1 "then" t_2 "else" t_3 | t_1, t_2, t_3 in S_i}.
$]

#bi[Finally, let][最后，令]

#align(center)[$ S = union.big_i S_i. $]

#p2[$S_0$ is empty; $S_1$ contains just the constants; $S_2$ contains the constants plus the phrases that can be built with constants and just one $"succ"$, $"pred"$, $"iszero"$, or $"if"$; $S_3$ contains these and all phrases that can be built using $"succ"$, $"pred"$, $"iszero"$, and $"if"$ on phrases in $S_2$; and so on.][$S_0$ 是空集；$S_1$ 只含常量；$S_2$ 含有这些常量，再加上用常量和恰好一个 $"succ"$、$"pred"$、$"iszero"$ 或 $"if"$ 能够构造出的短语；$S_3$ 含有这些，再加上对 $S_2$ 中的短语施用 $"succ"$、$"pred"$、$"iszero"$ 与 $"if"$ 所能构造出的一切短语；如此类推。]

#bi[$S$ collects together all the phrases that can be built in this way—i.e., all phrases built by some finite number of arithmetic and conditional operators, beginning with just constants. #h(1fr) □][$S$ 汇集了以这种方式能够构造出的一切短语——也就是从常量出发、经过有限多次算术与条件运算符构造出的一切短语。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 3.2.4 [« «]]: How many elements does $S_3$ have? #h(1fr) □][#text(weight: "bold")[练习 3.2.4 [« «]]：$S_3$ 有多少个元素？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 3.2.5 [« «]]: Show that the sets $S_i$ are cumulative—that is, that for each $i$ we have $S_i subset.eq S_(i+1)$. #h(1fr) □][#text(weight: "bold")[练习 3.2.5 [« «]]：证明集合序列 $S_i$ 是累积的——即对每个 $i$ 都有 $S_i subset.eq S_(i+1)$。#h(1fr) □]

#p2[The definitions we have seen characterize the same set of terms from different directions: Definitions 3.2.1 and 3.2.2 simply characterize the set as the smallest set satisfying certain “closure properties”; Definition 3.2.3 shows how to actually construct the set as the limit of a sequence.][我们见到的这些定义从不同方向刻画了同一个项集：定义 3.2.1 与 3.2.2 只是把该集合刻画为满足某些「闭包性质」的最小集合；定义 3.2.3 则说明如何真正把该集合作为一列集合的极限构造出来。]

#p2[To finish off the discussion, let us verify that these two views actually define the same set. We'll do the proof in quite a bit of detail, to show how all the pieces fit together.][为结束这一讨论，我们来验证这两种视角确实定义了同一个集合。这个证明我们会写得相当详细，以展示各部分是如何拼合起来的。]

#thm("Proposition", "命题", "3.2.6", [$T = S$], [$T = S$])

#bi[*Proof:* $T$ was defined as the smallest set satisfying certain conditions. So it suffices to show (a) that $S$ satisfies these conditions, and (b) that any set satisfying the conditions has $S$ as a subset (i.e., that $S$ is the smallest set satisfying the conditions).][*证明：*$T$ 被定义为满足某些条件的最小集合。因此只需证明：(a) $S$ 满足这些条件；(b) 任何满足这些条件的集合都以 $S$ 为子集（也就是说，$S$ 是满足这些条件的最小集合）。]

#p2[For part (a), we must check that each of the three conditions in Definition 3.2.1 holds of $S$.][对于 (a) 部分，我们必须检验定义 3.2.1 中的三个条件对 $S$ 均成立。]

#bi[First, since $S_1 = {"true", "false", 0}$, it is clear that the constants are in $S$.][第一，由于 $S_1 = {"true", "false", 0}$，常量显然在 $S$ 中。]

#bi[Second, if $t_1 in S$, then (since $S = union.big_i S_i$) there must be some $i$ such that $t_1 in S_i$.][第二，若 $t_1 in S$，则（由于 $S = union.big_i S_i$）必存在某个 $i$ 使得 $t_1 in S_i$。]

#bi[But then, by the definition of $S_(i+1)$, we must have $"succ" t_1 in S_(i+1)$, hence $"succ" t_1 in S$; similarly, we see that $"pred" t_1 in S$ and $"iszero" t_1 in S$.][但这样一来，由 $S_(i+1)$ 的定义必有 $"succ" t_1 in S_(i+1)$，从而 $"succ" t_1 in S$；同理可得 $"pred" t_1 in S$ 与 $"iszero" t_1 in S$。]

#bi[Third, if $t_1 in S$, $t_2 in S$, and $t_3 in S$, then $"if" t_1 "then" t_2 "else" t_3 in S$, by a similar argument.][第三，若 $t_1 in S$、$t_2 in S$ 且 $t_3 in S$，则用类似的论证可得 $"if" t_1 "then" t_2 "else" t_3 in S$。]

#p2[For part (b), suppose that some set $S'$ satisfies the three conditions in Definition 3.2.1. We will argue, by complete induction on $i$, that every $S_i subset.eq S'$, from which it clearly follows that $S subset.eq S'$.][对于 (b) 部分，设某个集合 $S'$ 满足定义 3.2.1 中的三个条件。我们将对 $i$ 作完全归纳，证明每个 $S_i subset.eq S'$，由此显然可得 $S subset.eq S'$。]

#p2[Suppose that $S_j subset.eq S'$ for all $j < i$; we must show that $S_i subset.eq S'$.][设对所有 $j < i$ 都有 $S_j subset.eq S'$；我们要证 $S_i subset.eq S'$。]

#bi[Since the definition of $S_i$ has two clauses (for $i = 0$ and $i > 0$), there are two cases to consider.][由于 $S_i$ 的定义有两个子句（分别对应 $i = 0$ 与 $i > 0$），需要考虑两种情形。]

#bi[If $i = 0$, then $S_i = emptyset$; but $emptyset subset.eq S'$ trivially.][若 $i = 0$，则 $S_i = emptyset$；而 $emptyset subset.eq S'$ 是平凡成立的。]

#bi[Otherwise, $i = j + 1$ for some $j$. Let $t$ be some element of $S_(j+1)$.][否则，对某个 $j$ 有 $i = j + 1$。任取 $S_(j+1)$ 中的元素 $t$。]

#bi[Since $S_(j+1)$ is defined as the union of three smaller sets, $t$ must come from one of these sets; there are three possibilities to consider.][由于 $S_(j+1)$ 定义为三个更小集合的并，$t$ 必来自其中之一；因此有三种可能的情形。]

#bi[(1) If $t$ is a constant, then $t in S'$ by condition 1.][（1）若 $t$ 是常量，则由条件 1 得 $t in S'$。]

#bi[(2) If $t$ has the form $"succ" t_1$, $"pred" t_1$, or $"iszero" t_1$, for some $t_1 in S_j$, then, by the induction hypothesis, $t_1 in S'$, and so, by condition (2), $t in S'$.][（2）若 $t$ 形如 $"succ" t_1$、$"pred" t_1$ 或 $"iszero" t_1$，其中 $t_1 in S_j$，则由归纳假设 $t_1 in S'$，于是由条件（2）得 $t in S'$。]

#bi[(3) If $t$ has the form $"if" t_1 "then" t_2 "else" t_3$, for some $t_1, t_2, t_3 in S_j$, then again, by the induction hypothesis, $t_1$, $t_2$, and $t_3$ are all in $S'$, and, by condition 3, so is $t$.][（3）若 $t$ 形如 $"if" t_1 "then" t_2 "else" t_3$，其中 $t_1, t_2, t_3 in S_j$，则同样由归纳假设，$t_1$、$t_2$、$t_3$ 都在 $S'$ 中，再由条件 3，$t$ 也在 $S'$ 中。]

#bi[Thus, we have shown that each $S_i subset.eq S'$. By the definition of $S$ as the union of all the $S_i$, this gives $S subset.eq S'$, completing the argument. #h(1fr) □][于是我们证明了每个 $S_i subset.eq S'$。按 $S$ 为所有 $S_i$ 之并的定义，即得 $S subset.eq S'$，论证完成。#h(1fr) □]

#p2[It is worth noting that this proof goes by complete induction on the natural numbers, not the more familiar “base case / induction case” form.][值得注意的是，这个证明是对自然数作完全归纳，而不是更常见的「基础情形／归纳情形」形式。]

#bi[For each $i$, we suppose that the desired predicate holds for all numbers strictly less than $i$ and prove that it then holds for $i$ as well.][我们对每个 $i$ 假定所需谓词对所有严格小于 $i$ 的数成立，然后证明它对 $i$ 也成立。]

#bi[In essence, every step here is an induction step; the only thing that is special about the case where $i = 0$ is that the set of smaller values of $i$, for which we can invoke the induction hypothesis, happens to be empty.][本质上，这里的每一步都是归纳步；$i = 0$ 这一情形的特殊之处仅在于：可用来援引归纳假设的那些更小的 $i$ 值所构成的集合恰好是空的。]

#bi[The same remark will apply to most induction proofs we will see throughout the book—particularly proofs by “structural induction.”][同样的评述适用于全书我们将见到的大多数归纳证明——尤其是「结构归纳」证明。]

#sec("3.3", [Induction on Terms], [对项作归纳])

#bi[The explicit characterization of the set of terms $T$ in Proposition 3.2.6 justifies an important principle for reasoning about its elements.][命题 3.2.6 对项集 $T$ 的明确刻画，为推理其元素提供了一个重要的原则。]

#bi[If $t in T$, then one of three things must be true about $t$: (1) $t$ is a constant, or (2) $t$ has the form $"succ" t_1$, $"pred" t_1$, or $"iszero" t_1$ for some smaller term $t_1$, or (3) $t$ has the form $"if" t_1 "then" t_2 "else" t_3$ for some smaller terms $t_1$, $t_2$, and $t_3$.][若 $t in T$，则关于 $t$ 必有下列三种情况之一成立：（1）$t$ 是常量；或（2）$t$ 形如 $"succ" t_1$、$"pred" t_1$ 或 $"iszero" t_1$，其中 $t_1$ 是更小的项；或（3）$t$ 形如 $"if" t_1 "then" t_2 "else" t_3$，其中 $t_1$、$t_2$、$t_3$ 是更小的项。]

#bi[We can put this observation to work in two ways: we can give inductive definitions of functions over the set of terms, and we can give inductive proofs of properties of terms.][这一观察有两种用法：我们可以给出定义在项集上的函数的归纳定义，也可以给出项的性质的归纳证明。]

#bi[For example, here is a simple inductive definition of a function mapping each term $t$ to the set of constants used in $t$.][例如，下面是一个简单的归纳定义，它把每个项 $t$ 映射到 $t$ 中所用常量的集合。]

#thm("Definition", "定义", "3.3.1", [], [])

#bi[The set of constants appearing in a term $t$, written $"Consts"(t)$, is defined as follows:][项 $t$ 中出现的常量集合记作 $"Consts"(t)$，定义如下：]

#align(center)[$
  "Consts"("true") &= {"true"} \
  "Consts"("false") &= {"false"} \
  "Consts"(0) &= {0} \
  "Consts"("succ" t_1) &= "Consts"(t_1) \
  "Consts"("pred" t_1) &= "Consts"(t_1) \
  "Consts"("iszero" t_1) &= "Consts"(t_1) \
  "Consts"("if" t_1 "then" t_2 "else" t_3) &= "Consts"(t_1) union "Consts"(t_2) union "Consts"(t_3). #h(2em) □
$]

#p2[Another property of terms that can be calculated by an inductive definition is their size.][项的另一个可以用归纳定义计算的属性是它的大小。]

#thm("Definition", "定义", "3.3.2", [], [])

#bi[The size of a term $t$, written $"size"(t)$, is defined as follows:][项 $t$ 的大小记作 $"size"(t)$，定义如下：]

#align(center)[$
  "size"("true") &= 1 \
  "size"("false") &= 1 \
  "size"(0) &= 1 \
  "size"("succ" t_1) &= "size"(t_1) + 1 \
  "size"("pred" t_1) &= "size"(t_1) + 1 \
  "size"("iszero" t_1) &= "size"(t_1) + 1 \
  "size"("if" t_1 "then" t_2 "else" t_3) &= "size"(t_1) + "size"(t_2) + "size"(t_3) + 1.
$]

#bi[That is, the size of $t$ is the number of nodes in its abstract syntax tree.][也就是说，$t$ 的大小就是其抽象语法树中结点的个数。]

#bi[Similarly, the depth of a term $t$, written $"depth"(t)$, is defined as follows:][类似地，项 $t$ 的深度记作 $"depth"(t)$，定义如下：]

#align(center)[$
  "depth"("true") &= 1 \
  "depth"("false") &= 1 \
  "depth"(0) &= 1 \
  "depth"("succ" t_1) &= "depth"(t_1) + 1 \
  "depth"("pred" t_1) &= "depth"(t_1) + 1 \
  "depth"("iszero" t_1) &= "depth"(t_1) + 1 \
  "depth"("if" t_1 "then" t_2 "else" t_3) &= max("depth"(t_1), "depth"(t_2), "depth"(t_3)) + 1.
$]

#bi[Equivalently, $"depth"(t)$ is the smallest $i$ such that $t in S_i$ according to Definition 3.2.3. #h(1fr) □][等价地，$"depth"(t)$ 就是按定义 3.2.3 使 $t in S_i$ 成立的最小 $i$。#h(1fr) □]

#p2[Here is an inductive proof of a simple fact relating the number of constants in a term to its size. (The property in itself is entirely obvious, of course. What's interesting is the form of the inductive proof, which we'll see repeated many times as we go along.)][下面是对一个简单事实的归纳证明，该事实把项中常量的个数与它的大小联系起来。（当然，这条性质本身完全显而易见。有意思的是这个归纳证明的形式，往后我们会反复见到它。）]

#thm("Lemma", "引理", "3.3.3", [], [])

#bi[The number of distinct constants in a term $t$ is no greater than the size of $t$ (i.e., $|"Consts"(t)| <= "size"(t)$). #h(1fr) □][项 $t$ 中不同常量的个数不大于 $t$ 的大小（即 $|"Consts"(t)| <= "size"(t)$）。#h(1fr) □]

#bi[*Proof:* By induction on the depth of $t$. Assuming the desired property for all terms smaller than $t$, we must prove it for $t$ itself. There are three cases to consider:][*证明：*对 $t$ 的深度作归纳。假定所需性质对所有比 $t$ 小的项成立，我们要对 $t$ 本身证明它。有三种情形需要考虑：]

#bi[*Case:* $t$ is a constant #h(1em) Immediate: $|"Consts"(t)| = |{t}| = 1 = "size"(t)$.][*情形：*$t$ 是常量 #h(1em) 直接可得：$|"Consts"(t)| = |{t}| = 1 = "size"(t)$。]

#bi[*Case:* $t = "succ" t_1$, $"pred" t_1$, or $"iszero" t_1$ #h(1em) By the induction hypothesis, $|"Consts"(t_1)| <= "size"(t_1)$. We now calculate as follows:][*情形：*$t = "succ" t_1$、$"pred" t_1$ 或 $"iszero" t_1$ #h(1em) 由归纳假设，$|"Consts"(t_1)| <= "size"(t_1)$。现在计算如下：]

#align(center)[$ |"Consts"(t)| = |"Consts"(t_1)| <= "size"(t_1) < "size"(t). $]

#bi[*Case:* $t = "if" t_1 "then" t_2 "else" t_3$ #h(1em) By the induction hypothesis, $|"Consts"(t_1)| <= "size"(t_1)$, $|"Consts"(t_2)| <= "size"(t_2)$, and $|"Consts"(t_3)| <= "size"(t_3)$. We now calculate as follows:][*情形：*$t = "if" t_1 "then" t_2 "else" t_3$ #h(1em) 由归纳假设，$|"Consts"(t_1)| <= "size"(t_1)$、$|"Consts"(t_2)| <= "size"(t_2)$ 且 $|"Consts"(t_3)| <= "size"(t_3)$。现在计算如下：]

#align(center)[$
  |"Consts"(t)| &= |"Consts"(t_1) union "Consts"(t_2) union "Consts"(t_3)| \
  &<= |"Consts"(t_1)| + |"Consts"(t_2)| + |"Consts"(t_3)| \
  &<= "size"(t_1) + "size"(t_2) + "size"(t_3) \
  &< "size"(t). #h(2em) □
$]

#p2[The form of this proof can be clarified by restating it as a general reasoning principle. For good measure, we include two similar principles that are often used in proofs about terms.][把这个证明重新表述为一条一般的推理原则，可以使它的形式更清楚。作为补充，我们一并给出另外两条在关于项的证明中常用的类似原则。]

#thm("Theorem", "定理", "3.3.4", [Principles of induction on terms], [对项作归纳的原则])

#bi[Suppose $P$ is a predicate on terms.][设 $P$ 是定义在项上的一个谓词。]

#bi[Induction on depth:][对深度作归纳：]

#align(center)[$
  "If, for each term" s, \
  "given" P(r) "for all" r "such that" "depth"(r) < "depth"(s) \
  "we can show" P(s), \
  "then" P(s) "holds for all" s.
$]

#bi[Induction on size:][对大小作归纳：]

#align(center)[$
  "If, for each term" s, \
  "given" P(r) "for all" r "such that" "size"(r) < "size"(s) \
  "we can show" P(s), \
  "then" P(s) "holds for all" s.
$]

#bi[Structural induction:][结构归纳：]

#align(center)[$
  "If, for each term" s, \
  "given" P(r) "for all immediate subterms" r "of" s \
  "we can show" P(s), \
  "then" P(s) "holds for all" s. #h(2em) □
$]

#bi[*Proof:* Exercise (« «). #h(1fr) □][*证明：*练习（« «）。#h(1fr) □]

#p2[Induction on depth or size of terms is analogous to complete induction on natural numbers (2.4.2).][对项的深度或大小作归纳，类似于对自然数作完全归纳（2.4.2）。]

#bi[Ordinary structural induction corresponds to the ordinary natural number induction principle (2.4.1) where the induction step requires that $P(n + 1)$ be established from just the assumption $P(n)$.][通常的结构归纳则对应通常的自然数归纳原则（2.4.1），其归纳步只要求从假定 $P(n)$ 出发建立 $P(n + 1)$。]

#p2[Like the different styles of natural-number induction, the choice of one term induction principle over another is determined by which one leads to a simpler structure for the proof at hand—formally, they are inter-derivable.][与自然数归纳的不同风格一样，在这些对项的归纳原则之间作选择，取决于哪一种能给手头的证明带来更简单的结构——从形式上说，它们是可以相互导出的。]

#bi[For simple proofs, it generally makes little difference whether we argue by induction on size, depth, or structure.][对于简单的证明，无论按大小、深度还是结构作归纳，通常都没有多大区别。]

#bi[As a matter of style, it is common practice to use structural induction wherever possible, since it works on terms directly, avoiding the detour via numbers.][就风格而言，通常的做法是尽可能使用结构归纳，因为它直接在项上操作，避免了绕道自然数。]

#p2[Most proofs by induction on terms have a similar structure.][大多数对项作归纳的证明都有相似的结构。]

#bi[At each step of the induction, we are given a term $t$ for which we are to show some property $P$, assuming that $P$ holds for all subterms (or all smaller terms).][在归纳的每一步，我们拿到一个项 $t$，要在假定 $P$ 对所有子项（或所有更小的项）成立的前提下，证明某个性质 $P$ 对它成立。]

#bi[We do this by separately considering each of the possible forms that $t$ could have ($"true"$, $"false"$, conditional, $0$, etc.), arguing in each case that $P$ must hold for any $t$ of this form.][做法是分别考察 $t$ 可能具有的每一种形式（$"true"$、$"false"$、条件表达式、$0$ 等等），并在每种情形下论证 $P$ 对任何具有该形式的 $t$ 都成立。]

#bi[Since the only parts of this structure that vary from one inductive proof to another are the details of the arguments for the individual cases, it is common practice to elide the unvarying parts and write the proof as follows.][由于这一结构中随证明而变化的只有各情形论证的具体细节，通常的做法是省略不变的部分，把证明写成下面这样。]

#bi[*Proof:* By induction on $t$.][*证明：*对 $t$ 作归纳。]

#bi[*Case:* $t = "true"$][*情形：*$t = "true"$]

#bi[#h(1.2em) . . . show $P("true")$ . . .][#h(1.2em) …… 证明 $P("true")$ ……]

#bi[*Case:* $t = "false"$][*情形：*$t = "false"$]

#bi[#h(1.2em) . . . show $P("false")$ . . .][#h(1.2em) …… 证明 $P("false")$ ……]

#bi[*Case:* $t = "if" t_1 "then" t_2 "else" t_3$][*情形：*$t = "if" t_1 "then" t_2 "else" t_3$]

#bi[#h(1.2em) . . . show $P("if" t_1 "then" t_2 "else" t_3)$, using $P(t_1)$, $P(t_2)$, and $P(t_3)$ . . .][#h(1.2em) …… 证明 $P("if" t_1 "then" t_2 "else" t_3)$，其间用到 $P(t_1)$、$P(t_2)$ 与 $P(t_3)$ ……]

#bi[(And similarly for the other syntactic forms.) #h(1fr) □][（其他语法形式与此类似。）#h(1fr) □]

#p2[For many inductive arguments (including the proof of 3.3.3), it is not really worth writing even this much detail: in the base cases (for terms $t$ with no subterms) $P(t)$ is immediate, while in the inductive cases $P(t)$ is obtained by applying the induction hypothesis to the subterms of $t$ and combining the results in some completely obvious way.][对许多归纳论证（包括 3.3.3 的证明）而言，即便写到这种详细程度其实也不值得：在基础情形（$t$ 没有子项）中 $P(t)$ 直接成立；而在归纳情形中，$P(t)$ 则由对 $t$ 的子项施用归纳假设、再以某种完全显然的方式合并结果而得到。]

#bi[It is actually easier for the reader simply to regenerate the proof on the fly (by examining the grammar while keeping the induction hypothesis in mind) than to check a written-out argument.][实际上，读者一边看着语法、一边想着归纳假设，随手把证明重新生成出来，反倒比核对一段写出来的论证更容易。]

#bi[In such cases, simply writing “by induction on $t$” constitutes a perfectly acceptable proof.][在这种情况下，只写「对 $t$ 作归纳」，就已经是完全可接受的证明了。]

#sec("3.4", [Semantic Styles], [语义风格])

#bi[Having formulated the syntax of our language rigorously, we next need a similarly precise definition of how terms are evaluated—i.e., the semantics of the language.][在严格地表述了本语言的语法之后，我们接下来需要同样精确地定义项如何求值——也就是语言的语义。]

#bi[There are three basic approaches to formalizing semantics:][形式化语义有三种基本途径：]

#p2[1. *Operational semantics* specifies the behavior of a programming language by defining a simple abstract machine for it.][1. *操作语义*通过为一个程序设计语言定义一个简单的抽象机来规定该语言的行为。]

#bi[This machine is “abstract” in the sense that it uses the terms of the language as its machine code, rather than some low-level microprocessor instruction set.][这台机器之所以是「抽象的」，是因为它把语言的项当作自己的机器码，而不是采用某种低层的微处理器指令集。]

#bi[For simple languages, a state of the machine is just a term, and the machine's behavior is defined by a transition function that, for each state, either gives the next state by performing a step of simplification on the term or declares that the machine has halted.][对于简单的语言，机器的一个状态就是一个项；机器的行为由一个转移函数定义：对每个状态，该函数或者通过对项作一步化简给出下一个状态，或者宣布机器已经停机。]

#bi[The meaning of a term $t$ can be taken to be the final state that the machine reaches when started with $t$ as its initial state.][项 $t$ 的含义可以取作：以 $t$ 为初始状态启动机器后，机器所到达的最终状态。]

#bi[It is sometimes useful to give two or more different operational semantics for a single language—some more abstract, with machine states that look similar to the terms that the programmer writes, others closer to the structures manipulated by an actual interpreter or compiler for the language.][有时为同一个语言给出两种或更多种不同的操作语义是有用的——有些更抽象，其机器状态看起来与程序员书写的项相似；另一些则更接近该语言的实际解释器或编译器所操作的结构。]

#bi[Proving that the behaviors of these different machines correspond in some suitable sense when executing the same program amounts to proving the correctness of an implementation of the language.][证明这些不同的机器在执行同一程序时的行为在某种适当的意义上相互对应，就等于证明了该语言某个实现的正确性。]

#p2[2. *Denotational semantics* takes a more abstract view of meaning: instead of just a sequence of machine states, the meaning of a term is taken to be some mathematical object, such as a number or a function.][2. *指称语义*对含义采取更抽象的看法：项的含义不是一串机器状态，而是被取作某种数学对象，例如一个数或一个函数。]

#bi[Giving denotational semantics for a language consists of finding a collection of semantic domains and then defining an interpretation function mapping terms into elements of these domains.][为一个语言给出指称语义，就是找出一族语义域，然后定义一个把项映射到这些域中元素的解释函数。]

#bi[The search for appropriate semantic domains for modeling various language features has given rise to a rich and elegant research area known as *domain theory*.][为各种语言特征寻找恰当的语义域来建模，催生了一个丰富而优雅的研究领域，称为*域理论*。]

#bi[One major advantage of denotational semantics is that it abstracts from the gritty details of evaluation and highlights the essential concepts of the language.][指称语义的一大优点是：它从求值的琐碎细节中抽象出来，凸显语言的核心概念。]

#bi[Also, the properties of the chosen collection of semantic domains can be used to derive powerful laws for reasoning about program behaviors—laws for proving that two programs have exactly the same behavior, for example, or that a program's behavior satisfies some specification.][此外，所选定的语义域族的性质可以用来导出推理程序行为的强有力定律——例如证明两个程序行为完全相同，或证明某程序的行为满足某个规约。]

#bi[Finally, from the properties of the chosen collection of semantic domains, it is often immediately evident that various (desirable or undesirable) things are impossible in a language.][最后，由所选语义域族的性质，往往可以立刻看出某些（人们想要的或不想要的）事情在一个语言中是不可能的。]

#p2[3. *Axiomatic semantics* takes a more direct approach to these laws: instead of first defining the behaviors of programs (by giving some operational or denotational semantics) and then deriving laws from this definition, axiomatic methods take the laws themselves as the definition of the language.][3. *公理语义*则更直接地处理这些定律：它不先定义程序的行为（通过给出某种操作语义或指称语义）、再从该定义导出定律，而是把定律本身当作语言的定义。]

#bi[The meaning of a term is just what can be proved about it.][项的含义就是关于它所能证明的东西。]

#bi[The beauty of axiomatic methods is that they focus attention on the process of reasoning about programs.][公理方法之美在于，它把注意力集中在推理程序的过程上。]

#bi[It is this line of thought that has given computer science such powerful ideas as *invariants*.][正是这条思路给计算机科学带来了诸如*不变式*这样强有力的思想。]

#p2[During the '60s and '70s, operational semantics was generally regarded as inferior to the other two styles—useful for quick and dirty definitions of language features, but inelegant and mathematically weak.][在 60 与 70 年代，操作语义通常被认为不如另外两种风格——它对于快速而粗糙地定义语言特征是有用的，但不优雅，数学上也薄弱。]

#bi[But in the '80s, the more abstract methods began to encounter increasingly thorny technical problems, and the simplicity and flexibility of operational methods came to seem more and more attractive by comparison—especially in the light of new developments in the area by a number of researchers, beginning with Plotkin's Structural Operational Semantics (1981), Kahn's Natural Semantics (1987), and Milner's work on CCS (1980; 1989; 1999), which introduced more elegant formalisms and showed how many of the powerful mathematical techniques developed in the context of denotational semantics could be transferred to an operational setting.][但到了 80 年代，那些更抽象的方法开始遇到越来越棘手的技术问题，相比之下，操作方法的简洁与灵活就显得越来越有吸引力——尤其是考虑到若干研究者在该领域带来的新进展，其发端包括 Plotkin 的结构操作语义（1981）、Kahn 的自然语义（1987）以及 Milner 关于 CCS 的工作（1980；1989；1999）；这些工作引入了更优雅的形式体系，并表明在指称语义背景下发展起来的许多强有力数学技术都可以移植到操作语义的环境中来。]

#bi[Operational semantics has become an energetic research area in its own right and is often the method of choice for defining programming languages and studying their properties.][操作语义本身已经成为一个充满活力的研究领域，并且常常是定义程序设计语言、研究其性质时的首选方法。]

#bi[It is used exclusively in this book.][本书只使用这种方法。]

#sec("3.5", [Evaluation], [求值])

#bi[Leaving numbers aside for the moment, let us begin with the operational semantics of just boolean expressions. Figure 3-1 summarizes the definition. We now examine its parts in detail.][暂时把数值放在一边，我们先从纯布尔表达式的操作语义开始。图 3-1 汇总了这一部分定义。下面我们详细考察它的各个部分。]

#fig("assets/fig/fig_p056_0.png", [Figure 3-1: Booleans (B)], [图 3-1：布尔值（B）], 100)

#bi[The left-hand column of Figure 3-1 is a grammar defining two sets of expressions.][图 3-1 的左栏是一个语法，定义了两个表达式集合。]

#bi[The first is just a repetition (for convenience) of the syntax of terms.][第一个（为了便利）只是重述了项的语法。]

#bi[The second defines a subset of terms, called *values*, that are possible final results of evaluation.][第二个定义了项的一个子集，称为*值*，它们是求值可能得到的最终结果。]

#bi[Here, the values are just the constants $"true"$ and $"false"$. The metavariable $v$ is used throughout the book to stand for values.][在这里，值只有常量 $"true"$ 与 $"false"$。全书用元变量 $v$ 来代表值。]

#bi[The right-hand column defines an *evaluation relation* on terms, written $t -> t'$ and pronounced “$t$ evaluates to $t'$ in one step.”][右栏在项上定义了一个*求值关系*，写作 $t -> t'$，读作「$t$ 一步求值为 $t'$」。]

#bi[The intuition is that, if $t$ is the state of the abstract machine at a given moment, then the machine can make a step of computation and change its state to $t'$.][其直观含义是：若 $t$ 是抽象机在某一时刻的状态，则机器可以走一步计算，把状态变为 $t'$。]

#bi[This relation is defined by three inference rules (or, if you prefer, two axioms and a rule, since the first two have no premises).][这个关系由三条推理规则定义（或者，如果你愿意，也可以说是两条公理加一条规则，因为前两条没有前提）。]

#bi[The first rule, $"E-IfTrue"$, says that, if the term being evaluated is a conditional whose guard is literally the constant $"true"$, then the machine can throw away the conditional expression and leave the then part, $t_2$, as the new state of the machine (i.e., the next term to be evaluated).][第一条规则 $"E-IfTrue"$ 说的是：若正在求值的项是一个条件表达式，且其守卫字面上就是常量 $"true"$，则机器可以丢掉整个条件表达式，把 then 部分 $t_2$ 留作机器的新状态（也就是下一个待求值的项）。]

#bi[Similarly, $"E-IfFalse"$ says that a conditional whose guard is literally $"false"$ evaluates in one step to its else branch, $t_3$.][类似地，$"E-IfFalse"$ 说的是：守卫字面上为 $"false"$ 的条件表达式，一步求值为其 else 分支 $t_3$。]

#bi[The E- in the names of these rules is a reminder that they are part of the evaluation relation; rules for other relations will have different prefixes.][这些规则名字中的 E- 提示它们属于求值关系；其他关系的规则将使用别的前缀。]

#bi[The third evaluation rule, $"E-If"$, is more interesting.][第三条求值规则 $"E-If"$ 更有意思。]

#bi[It says that, if the guard $t_1$ evaluates to $t'_1$, then the whole conditional $"if" t_1 "then" t_2 "else" t_3$ evaluates to $"if" t'_1 "then" t_2 "else" t_3$.][它说的是：若守卫 $t_1$ 求值为 $t'_1$，则整个条件表达式 $"if" t_1 "then" t_2 "else" t_3$ 求值为 $"if" t'_1 "then" t_2 "else" t_3$。]

#bi[In terms of abstract machines, a machine in state $"if" t_1 "then" t_2 "else" t_3$ can take a step to state $"if" t'_1 "then" t_2 "else" t_3$ if another machine whose state is just $t_1$ can take a step to state $t'_1$.][用抽象机的话说，处于状态 $"if" t_1 "then" t_2 "else" t_3$ 的机器能走到状态 $"if" t'_1 "then" t_2 "else" t_3$，当且仅当另一台状态恰为 $t_1$ 的机器能走到状态 $t'_1$。]

#p2[What these rules do not say is just as important as what they do say.][这些规则没有说什么，与它们说了什么同样重要。]

#bi[The constants $"true"$ and $"false"$ do not evaluate to anything, since they do not appear as the left-hand sides of any of the rules.][常量 $"true"$ 与 $"false"$ 不求值为任何东西，因为它们没有作为任何规则的左部出现。]

#bi[Moreover, there is no rule allowing the evaluation of a then- or else-subexpression of an $"if"$ before evaluating the $"if"$ itself: for example, the term][此外，也没有任何规则允许在求值 $"if"$ 本身之前先求值它的 then 或 else 子表达式：例如，项]

#align(center)[$ "if" "true" "then" ("if" "false" "then" "false" "else" "false") "else" "true" $]

#bi[does not evaluate to $"if" "true" "then" "false" "else" "true"$.][并不求值为 $"if" "true" "then" "false" "else" "true"$。]

#bi[Our only choice is to evaluate the outer conditional first, using $"E-If"$.][我们唯一的选择是用 $"E-If"$ 先求值外层条件表达式。]

#bi[This interplay between the rules determines a particular *evaluation strategy* for conditionals, corresponding to the familiar order of evaluation in common programming languages: to evaluate a conditional, we must first evaluate its guard; if the guard is itself a conditional, we must first evaluate its guard; and so on.][规则之间的这种相互作用，决定了条件表达式的一种特定*求值策略*，它对应于常见程序设计语言中我们所熟悉的求值顺序：要计算一个条件表达式，必须先求值它的守卫；若守卫本身又是一个条件表达式，就必须先求值它的守卫；如此下去。]

#bi[The $"E-IfTrue"$ and $"E-IfFalse"$ rules tell us what to do when we reach the end of this process and find ourselves with a conditional whose guard is already fully evaluated.][当我们走到这一过程的尽头，手上是一个守卫已被完全求值的条件表达式时，$"E-IfTrue"$ 与 $"E-IfFalse"$ 告诉我们该做什么。]

#bi[In a sense, $"E-IfTrue"$ and $"E-IfFalse"$ do the real work of evaluation, while $"E-If"$ helps determine where the work is to be done.][从某种意义上说，真正的求值工作由 $"E-IfTrue"$ 与 $"E-IfFalse"$ 完成，而 $"E-If"$ 只是帮助确定该在哪里做这些工作。]

#bi[The different character of the rules is sometimes emphasized by referring to $"E-IfTrue"$ and $"E-IfFalse"$ as *computation rules* and $"E-If"$ as a *congruence rule*.][这些规则性质上的差别，有时通过把 $"E-IfTrue"$ 与 $"E-IfFalse"$ 称为*计算规则*、把 $"E-If"$ 称为*同余规则*来加以强调。]

#p2[To be a bit more precise about these intuitions, we can define the evaluation relation formally as follows.][为了把这些直观想法说得更精确一些，我们可以如下形式地定义求值关系。]

#thm("Definition", "定义", "3.5.1", [], [])

#bi[An *instance* of an inference rule is obtained by consistently replacing each metavariable by the same term in the rule's conclusion and all its premises (if any). #h(1fr) □][一条推理规则的*实例*，是把该规则结论及其所有前提（如果有的话）中的每个元变量都一致地替换为同一个项而得到的。#h(1fr) □]

#bi[For example,][例如，]

#align(center)[$ "if" "true" "then" "true" "else" ("if" "false" "then" "false" "else" "false") -> "true" $]

#bi[is an instance of $"E-IfTrue"$, where both occurrences of $t_2$ have been replaced by $"true"$ and $t_3$ has been replaced by $"if" "false" "then" "false" "else" "false"$.][就是 $"E-IfTrue"$ 的一个实例，其中 $t_2$ 的两次出现都替换为 $"true"$，$t_3$ 替换为 $"if" "false" "then" "false" "else" "false"$。]

#thm("Definition", "定义", "3.5.2", [], [])

#bi[A rule is *satisfied* by a relation if, for each instance of the rule, either the conclusion is in the relation or one of the premises is not. #h(1fr) □][若对一条规则的每个实例，其结论属于该关系或者其某个前提不属于该关系，则称该关系*满足*这条规则。#h(1fr) □]

#thm("Definition", "定义", "3.5.3", [], [])

#bi[The one-step evaluation relation $->$ is the smallest binary relation on terms satisfying the three rules in Figure 3-1. When the pair $(t, t')$ is in the evaluation relation, we say that “the evaluation statement (or judgment) $t -> t'$ is derivable.” #h(1fr) □][单步求值关系 $->$ 是项上满足图 3-1 中三条规则的最小二元关系。当序对 $(t, t')$ 属于该求值关系时，我们说「求值陈述（或判定）$t -> t'$ 是可导出的」。#h(1fr) □]

#p2[The force of the word “smallest” here is that a statement $t -> t'$ is derivable iff it is justified by the rules: either it is an instance of one of the axioms $"E-IfTrue"$ and $"E-IfFalse"$, or else it is the conclusion of an instance of rule $"E-If"$ whose premise is derivable.][这里「最小」一词的作用在于：陈述 $t -> t'$ 可导出，当且仅当它由规则所证成——它要么是公理 $"E-IfTrue"$ 或 $"E-IfFalse"$ 的一个实例，要么是规则 $"E-If"$ 的某个前提可导出的实例的结论。]

#bi[The derivability of a given statement can be justified by exhibiting a derivation tree whose leaves are labeled with instances of $"E-IfTrue"$ or $"E-IfFalse"$ and whose internal nodes are labeled with instances of $"E-If"$.][要证成某个陈述的可导出性，可以展示一棵推导树，其叶结点标以 $"E-IfTrue"$ 或 $"E-IfFalse"$ 的实例，内部结点标以 $"E-If"$ 的实例。]

#bi[For example, if we abbreviate][例如，我们缩写]

#align(center)[$
  s &= "if" "true" "then" "false" "else" "false" \
  t &= "if" s "then" "true" "else" "true" \
  u &= "if" "false" "then" "true" "else" "true"
$]

#bi[to avoid running off the edge of the page, then the derivability of the statement][以免写到纸面之外；于是下述陈述的可导出性：]

#align(center)[$ "if" t "then" "false" "else" "false" -> "if" u "then" "false" "else" "false" $]

#bi[is witnessed by the following derivation tree:][由下面的推导树所见证：]

#rule-box(
  premises: (
    ([$s -> "false"$ #h(2pt) $"E-IfTrue"$],),
    ([$t -> u$ #h(2pt) $"E-If"$],),
  ),
  conclusion: ([$"if" t "then" "false" "else" "false" -> "if" u "then" "false" "else" "false"$],),
)

#p2[Calling this structure a tree may seem a bit strange, since it doesn't contain any branches.][把这种结构称为树可能显得有点奇怪，因为它没有任何分支。]

#bi[Indeed, the derivation trees witnessing evaluation statements will always have this slender form: since no evaluation rule has more than one premise, there is no way to construct a branching derivation tree.][确实，见证求值陈述的推导树总是这种细长的形态：由于没有哪条求值规则具有多于一个前提，也就无法构造出有分支的推导树。]

#bi[The terminology will make more sense when we consider derivations for other inductively defined relations, such as typing, where some of the rules do have multiple premises.][当我们考虑其他归纳定义关系的推导（例如定型，其中某些规则确实有多个前提）时，这个术语就更有意义了。]

#p2[The fact that an evaluation statement $t -> t'$ is derivable iff there is a derivation tree with $t -> t'$ as the label at its root is often useful when reasoning about properties of the evaluation relation.][「求值陈述 $t -> t'$ 可导出，当且仅当存在一棵以 $t -> t'$ 为根结点标号的推导树」这一事实，在推理求值关系的性质时常常很有用。]

#bi[In particular, it leads directly to a proof technique called *induction on derivations*. The proof of the following theorem illustrates this technique.][特别地，它直接引出一种称为*对推导作归纳*的证明技术。下面定理的证明演示了这一技术。]

#thm("Theorem", "定理", "3.5.4", [Determinacy of one-step evaluation], [单步求值的确定性])

#bi[If $t -> t'$ and $t -> t''$, then $t' = t''$. #h(1fr) □][若 $t -> t'$ 且 $t -> t''$，则 $t' = t''$。#h(1fr) □]

#bi[*Proof:* By induction on a derivation of $t -> t'$. At each step of the induction, we assume the desired result for all smaller derivations, and proceed by a case analysis of the evaluation rule used at the root of the derivation.][*证明：*对 $t -> t'$ 的推导作归纳。在归纳的每一步，我们假定所需结果对所有更小的推导成立，然后对推导根部所用的求值规则作情形分析。]

#bi[(Notice that the induction here is not on the length of an evaluation sequence: we are looking just at a single step of evaluation. We could just as well say that we are performing induction on the structure of $t$, since the structure of an “evaluation derivation” directly follows the structure of the term being reduced. Alternatively, we could just as well perform the induction on the derivation of $t -> t''$ instead.)][（请注意，这里的归纳不是对求值序列的长度作归纳：我们只看单步求值。也完全可以把这个归纳说成是对 $t$ 的结构作归纳，因为「求值推导」的结构直接跟随着被归约项的结构。或者，我们同样也可以改对 $t -> t''$ 的推导作归纳。）]

#bi[If the last rule used in the derivation of $t -> t'$ is $"E-IfTrue"$, then we know that $t$ has the form $"if" t_1 "then" t_2 "else" t_3$, where $t_1 = "true"$.][若 $t -> t'$ 的推导中最后使用的规则是 $"E-IfTrue"$，则我们知道 $t$ 形如 $"if" t_1 "then" t_2 "else" t_3$，其中 $t_1 = "true"$。]

#bi[But now it is obvious that the last rule in the derivation of $t -> t''$ cannot be $"E-IfFalse"$, since we cannot have both $t_1 = "true"$ and $t_1 = "false"$.][但此时显然 $t -> t''$ 的推导中最后一条规则不可能是 $"E-IfFalse"$，因为我们不可能同时有 $t_1 = "true"$ 与 $t_1 = "false"$。]

#bi[Moreover, the last rule in the second derivation cannot be $"E-If"$ either, since the premise of this rule demands that $t_1 -> t'_1$ for some $t'_1$, but we have already observed that $"true"$ does not evaluate to anything.][此外，第二个推导中的最后一条规则也不可能是 $"E-If"$，因为该规则的前提要求对某个 $t'_1$ 有 $t_1 -> t'_1$，而我们已经看到 $"true"$ 不求值为任何东西。]

#bi[So the last rule in the second derivation can only be $"E-IfTrue"$, and it immediately follows that $t' = t''$.][于是第二个推导中的最后一条规则只能是 $"E-IfTrue"$，立刻可得 $t' = t''$。]

#bi[Similarly, if the last rule used in the derivation of $t -> t'$ is $"E-IfFalse"$, then the last rule in the derivation of $t -> t''$ must be the same and the result is immediate.][类似地，若 $t -> t'$ 的推导中最后使用的规则是 $"E-IfFalse"$，则 $t -> t''$ 的推导中最后一条规则必与它相同，结果直接可得。]

#bi[Finally, if the last rule used in the derivation of $t -> t'$ is $"E-If"$, then the form of this rule tells us that $t$ has the form $"if" t_1 "then" t_2 "else" t_3$, where $t_1 -> t'_1$ for some $t'_1$.][最后，若 $t -> t'$ 的推导中最后使用的规则是 $"E-If"$，则由该规则的形式可知 $t$ 形如 $"if" t_1 "then" t_2 "else" t_3$，且对某个 $t'_1$ 有 $t_1 -> t'_1$。]

#bi[By the same reasoning as above, the last rule in the derivation of $t -> t''$ can only be $"E-If"$, which tells us that $t$ has the form $"if" t_1 "then" t_2 "else" t_3$ (which we already know) and that $t_1 -> t''_1$ for some $t''_1$.][按与上面相同的推理，$t -> t''$ 的推导中最后一条规则只能是 $"E-If"$，它告诉我们 $t$ 形如 $"if" t_1 "then" t_2 "else" t_3$（这我们已经知道），且对某个 $t''_1$ 有 $t_1 -> t''_1$。]

#bi[But now the induction hypothesis applies (since the derivations of $t_1 -> t'_1$ and $t_1 -> t''_1$ are subderivations of the original derivations of $t -> t'$ and $t -> t''$), yielding $t'_1 = t''_1$.][但此时归纳假设适用（因为 $t_1 -> t'_1$ 与 $t_1 -> t''_1$ 的推导分别是 $t -> t'$ 与 $t -> t''$ 原推导的子推导），于是得到 $t'_1 = t''_1$。]

#bi[This tells us that $t' = "if" t'_1 "then" t_2 "else" t_3 = "if" t''_1 "then" t_2 "else" t_3 = t''$, as required. #h(1fr) □][这就告诉我们 $t' = "if" t'_1 "then" t_2 "else" t_3 = "if" t''_1 "then" t_2 "else" t_3 = t''$，这正是所需。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 3.5.5 [«]]: Spell out the induction principle used in the preceding proof, in the style of Theorem 3.3.4. #h(1fr) □][#text(weight: "bold")[练习 3.5.5 [«]]：仿照定理 3.3.4 的风格，把上述证明中所用的归纳原则明确写出来。#h(1fr) □]

#p2[Our one-step evaluation relation shows how an abstract machine moves from one state to the next while evaluating a given term. But as programmers we are just as interested in the final results of evaluation—i.e., in states from which the machine cannot take a step.][我们的单步求值关系说明了抽象机在求值给定项时如何从一个状态走到下一个状态。但作为程序员，我们同样关心求值的最终结果——也就是机器无法再走一步的那些状态。]

#thm("Definition", "定义", "3.5.6", [], [])

#bi[A term $t$ is in *normal form* if no evaluation rule applies to it—i.e., if there is no $t'$ such that $t -> t'$. (We sometimes say “$t$ is a normal form” as shorthand for “$t$ is a term in normal form.”) #h(1fr) □][若没有求值规则适用于项 $t$——即不存在 $t'$ 使得 $t -> t'$——则称 $t$ 处于*范式*。（我们有时说「$t$ 是一个范式」，作为「$t$ 是一个处于范式的项」的简写。）#h(1fr) □]

#p2[We have already observed that $"true"$ and $"false"$ are normal forms in the present system (since all the evaluation rules have left-hand sides whose outermost constructor is an $"if"$, there is obviously no way to instantiate any of the rules so that its left-hand side becomes $"true"$ or $"false"$).][我们已经看到，在当前系统中 $"true"$ 与 $"false"$ 都是范式（由于所有求值规则的左部其最外层构造子都是 $"if"$，显然无法把任何规则实例化得使左部成为 $"true"$ 或 $"false"$）。]

#bi[We can rephrase this observation in more general terms as a fact about values:][我们可以用更一般的说法把这一观察表述为一条关于值的事实：]

#thm("Theorem", "定理", "3.5.7", [], [])

#bi[Every value is in normal form. #h(1fr) □][每个值都处于范式。#h(1fr) □]

#p2[When we enrich the system with arithmetic expressions (and, in later chapters, other constructs), we will always arrange that Theorem 3.5.7 remains valid: being in normal form is part of what it is to be a value (i.e., a fully evaluated result), and any language definition in which this is not the case is simply broken.][当我们用算术表达式（以及后面各章中的其他构造）来扩充这个系统时，我们总会设法让定理 3.5.7 依然成立：处于范式是成为值（即完全求值的结果）的一部分，而任何不满足这一点的语言定义根本就是坏的。]

#p2[In the present system, the converse of Theorem 3.5.7 is also true: every normal form is a value.][在当前系统中，定理 3.5.7 的逆命题也成立：每个范式都是值。]

#bi[This will not be the case in general; in fact, normal forms that are not values play a critical role in our analysis of run-time errors, as we shall see when we get to arithmetic expressions later in this section.][一般情形下这并不成立；事实上，不是值的范式在我们分析运行时错误时起着关键作用，本节稍后讨论算术表达式时我们就会看到。]

#thm("Theorem", "定理", "3.5.8", [], [])

#bi[If $t$ is in normal form, then $t$ is a value. #h(1fr) □][若 $t$ 处于范式，则 $t$ 是值。#h(1fr) □]

#bi[*Proof:* Suppose that $t$ is not a value. It is easy to show, by structural induction on $t$, that it is not a normal form.][*证明：*设 $t$ 不是值。通过对 $t$ 作结构归纳，容易证明它不是范式。]

#bi[Since $t$ is not a value, it must have the form $"if" t_1 "then" t_2 "else" t_3$ for some $t_1$, $t_2$, and $t_3$. Consider the possible forms of $t_1$.][由于 $t$ 不是值，它必形如 $"if" t_1 "then" t_2 "else" t_3$，其中 $t_1$、$t_2$、$t_3$ 为某些项。考察 $t_1$ 可能的形式。]

#bi[If $t_1 = "true"$, then clearly $t$ is not a normal form, since it matches the left-hand side of $"E-IfTrue"$. Similarly if $t_1 = "false"$.][若 $t_1 = "true"$，则显然 $t$ 不是范式，因为它与 $"E-IfTrue"$ 的左部匹配。$t_1 = "false"$ 时同理。]

#bi[If $t_1$ is neither $"true"$ nor $"false"$, then it is not a value. The induction hypothesis then applies, telling us that $t_1$ is not a normal form—that is, that there is some $t'_1$ such that $t_1 -> t'_1$. But this means we can use $"E-If"$ to derive $t -> "if" t'_1 "then" t_2 "else" t_3$, so $t$ is not a normal form either. #h(1fr) □][若 $t_1$ 既不是 $"true"$ 也不是 $"false"$，则它不是值。此时归纳假设适用，告诉我们 $t_1$ 不是范式——也就是说，存在某个 $t'_1$ 使得 $t_1 -> t'_1$。但这意味着我们可以用 $"E-If"$ 导出 $t -> "if" t'_1 "then" t_2 "else" t_3$，所以 $t$ 也不是范式。#h(1fr) □]

#p2[It is sometimes convenient to be able to view many steps of evaluation as one big state transition.][有时，把许多步求值看成一次大的状态转移会很方便。]

#bi[We do this by defining a *multi-step evaluation relation* that relates a term to all of the terms that can be derived from it by zero or more single steps of evaluation.][为此我们定义一个*多步求值关系*，它把一个项与由它出发经零步或多步单步求值所能导出的所有项联系起来。]

#thm("Definition", "定义", "3.5.9", [], [])

#bi[The multi-step evaluation relation $->^*$ is the reflexive, transitive closure of one-step evaluation.][多步求值关系 $->^*$ 是单步求值的自反传递闭包。]

#bi[That is, it is the smallest relation such that (1) if $t -> t'$ then $t ->^* t'$, (2) $t ->^* t$ for all $t$, and (3) if $t ->^* t'$ and $t' ->^* t''$, then $t ->^* t''$. #h(1fr) □][也就是说，它是满足下列条件的最小关系：（1）若 $t -> t'$，则 $t ->^* t'$；（2）对所有 $t$ 有 $t ->^* t$；（3）若 $t ->^* t'$ 且 $t' ->^* t''$，则 $t ->^* t''$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 3.5.10 [«]]: Rephrase Definition 3.5.9 as a set of inference rules. #h(1fr) □][#text(weight: "bold")[练习 3.5.10 [«]]：把定义 3.5.9 改写为一组推理规则。#h(1fr) □]

#bi[Having an explicit notation for multi-step evaluation makes it easy to state facts like the following:][有了多步求值的显式记号，就容易陈述下面这样的事实：]

#thm("Theorem", "定理", "3.5.11", [Uniqueness of normal forms], [范式的唯一性])

#bi[If $t ->^* u$ and $t ->^* u'$, where $u$ and $u'$ are both normal forms, then $u = u'$. #h(1fr) □][若 $t ->^* u$ 且 $t ->^* u'$，其中 $u$ 与 $u'$ 都是范式，则 $u = u'$。#h(1fr) □]

#bi[*Proof:* Corollary of the determinacy of single-step evaluation (3.5.4). #h(1fr) □][*证明：*单步求值确定性（3.5.4）的推论。#h(1fr) □]

#p2[The last property of evaluation that we consider before turning our attention to arithmetic expressions is the fact that every term can be evaluated to a value.][在把注意力转向算术表达式之前，我们最后考察的求值性质是：每个项都能求值成一个值。]

#bi[Clearly, this is another property that need not hold in richer languages with features like recursive function definitions.][显然，这也是一条在带有递归函数定义这类特征的更丰富的语言中未必成立的性质。]

#bi[Even in situations where it does hold, its proof is generally much more subtle than the one we are about to see. In Chapter 12 we will return to this point, showing how a type system can be used as the backbone of a termination proof for certain languages.][即便在它成立的情形下，其证明通常也比我们即将看到的这个要微妙得多。第 12 章我们会回到这一点，说明如何用类型系统作为某些语言终止性证明的骨架。]

#p2[Most termination proofs in computer science have the same basic form: First, we choose some well-founded set $S$ and give a function $f$ mapping “machine states” (here, terms) into $S$.][计算机科学中的大多数终止性证明都有相同的基本形式：首先，选取某个良基集合 $S$，并给出一个把「机器状态」（这里是项）映射到 $S$ 的函数 $f$。]

#bi[Next, we show that, whenever a machine state $t$ can take a step to another state $t'$, we have $f(t') < f(t)$.][接着，我们证明：只要机器状态 $t$ 能走到另一个状态 $t'$，就有 $f(t') < f(t)$。]

#bi[We now observe that an infinite sequence of evaluation steps beginning from $t$ can be mapped, via $f$, into an infinite decreasing chain of elements of $S$.][于是我们看到，从 $t$ 出发的一条无限求值步序列，可以通过 $f$ 映射为 $S$ 中元素的一条无限递减链。]

#bi[Since $S$ is well founded, there can be no such infinite decreasing chain, and hence no infinite evaluation sequence.][由于 $S$ 是良基的，不可能存在这样的无限递减链，因此也不可能有无限的求值序列。]

#bi[The function $f$ is often called a *termination measure* for the evaluation relation.][函数 $f$ 常被称为该求值关系的*终止测度*。]

#thm("Theorem", "定理", "3.5.12", [Termination of Evaluation], [求值的终止性])

#bi[For every term $t$ there is some normal form $t'$ such that $t ->^* t'$. #h(1fr) □][对每个项 $t$，都存在某个范式 $t'$ 使得 $t ->^* t'$。#h(1fr) □]

#bi[*Proof:* Just observe that each evaluation step reduces the size of the term and that $"size"$ is a termination measure because the usual order on the natural numbers is well founded. #h(1fr) □][*证明：*只需注意每步求值都减小项的大小，而由于自然数上的通常序是良基的，$"size"$ 就是一个终止测度。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 3.5.13 [Recommended, « «]]: 1. Suppose we add a new rule][#text(weight: "bold")[练习 3.5.13［推荐，« «］]：1. 假设我们加入一条新规则]

#align(center)[$ "if" "true" "then" t_2 "else" t_3 -> t_3 $]

#bi[to the ones in Figure 3-1. Which of the above theorems (3.5.4, 3.5.7, 3.5.8, 3.5.11, and 3.5.12) remain valid?][加在图 3-1 的规则之外。上述定理（3.5.4、3.5.7、3.5.8、3.5.11 与 3.5.12）中哪些仍然成立？]

#bi[2. Suppose instead that we add this rule:][2. 改为假设我们加入下面这条规则：]

#rule-box(
  label: "E-Funny2",
  premises: (([$t_2 -> t'_2$],),),
  conclusion: ([$"if" t_1 "then" t_2 "else" t_3 -> "if" t_1 "then" t'_2 "else" t_3$],),
)

#bi[Now which of the above theorems remain valid? Do any of the proofs need to change? #h(1fr) □][那么上述定理中哪些仍然成立？是否有证明需要改动？#h(1fr) □]

#p2[Our next job is to extend the definition of evaluation to arithmetic expressions. Figure 3-2 summarizes the new parts of the definition.][我们的下一项工作是把求值的定义扩充到算术表达式。图 3-2 汇总了定义中新增的部分。]

#bi[(The notation in the upper-right corner of 3-2 reminds us to regard this figure as an extension of 3-1, not a free-standing language in its own right.)][（3-2 右上角的记号提醒我们：应把该图看作 3-1 的扩充，而不是一个独立自足的语言。）]

#fig("assets/fig/fig_p063_0.png", [Figure 3-2: Arithmetic expressions (NB)], [图 3-2：算术表达式（NB）], 100)

#bi[Again, the definition of terms is just a repetition of the syntax we saw in §3.1.][同样，项的定义只是重述了我们在 §3.1 见到的语法。]

#bi[The definition of values is a little more interesting, since it requires introducing a new syntactic category of numeric values.][值的定义则有几分意思，因为它需要引入一个新的语法范畴：数值。]

#bi[The intuition is that the final result of evaluating an arithmetic expression can be a number, where a number is either $0$ or the successor of a number (but not the successor of an arbitrary value: we will want to say that $"succ"("true")$ is an error, not a value).][其直观含义是：算术表达式求值的最终结果可以是一个数，而一个数要么是 $0$，要么是某个数的后继（但不是任意值的后继：我们会希望说 $"succ"("true")$ 是一个错误，而不是一个值）。]

#p2[The evaluation rules in the right-hand column of Figure 3-2 follow the same pattern as we saw in Figure 3-1.][图 3-2 右栏的求值规则沿用我们在图 3-1 中见到的同一模式。]

#bi[There are four computation rules ($"E-PredZero"$, $"E-PredSucc"$, $"E-IszeroZero"$, and $"E-IszeroSucc"$) showing how the operators $"pred"$ and $"iszero"$ behave when applied to numbers, and three congruence rules ($"E-Succ"$, $"E-Pred"$, and $"E-Iszero"$) that direct evaluation into the “first” subterm of a compound term.][其中有四条计算规则（$"E-PredZero"$、$"E-PredSucc"$、$"E-IszeroZero"$ 与 $"E-IszeroSucc"$），说明 $"pred"$ 与 $"iszero"$ 作用于数值时的行为；另有三条同余规则（$"E-Succ"$、$"E-Pred"$ 与 $"E-Iszero"$），它们把求值引导到复合项的「第一个」子项中去。]

#p2[Strictly speaking, we should now repeat Definition 3.5.3 (“the one-step evaluation relation on arithmetic expressions is the smallest relation satisfying all instances of the rules in Figures 3-1 and 3-2...”).][严格说来，我们现在应当重复一遍定义 3.5.3（「算术表达式上的单步求值关系，是满足图 3-1 与图 3-2 中所有规则实例的最小关系……」）。]

#bi[To avoid wasting space on this kind of boilerplate, it is common practice to take the inference rules as constituting the definition of the relation all by themselves, leaving “the smallest relation containing all instances...” as understood.][为避免在这类套话上浪费篇幅，通常的做法是直接把推理规则本身当作该关系的定义，而把「包含所有实例的最小关系……」视为不言而喻。]

#p2[The syntactic category of numeric values ($n v$) plays an important role in these rules.][数值这一语法范畴（$n v$）在这些规则中起着重要作用。]

#bi[In $"E-PredSucc"$, for example, the fact that the left-hand side is $"pred" ("succ" n v_1)$ (rather than $"pred" ("succ" t_1)$, for example) means that this rule cannot be used to evaluate $"pred" ("succ" ("pred" 0))$ to $"pred" 0$, since this would require instantiating the metavariable $n v_1$ with $"pred" 0$, which is not a numeric value.][例如在 $"E-PredSucc"$ 中，其左部是 $"pred" ("succ" n v_1)$（而不是像 $"pred" ("succ" t_1)$ 那样），这一事实意味着该规则不能用来把 $"pred" ("succ" ("pred" 0))$ 求值为 $"pred" 0$，因为那将需要用 $"pred" 0$ 来实例化元变量 $n v_1$，而它不是数值。]

#bi[Instead, the unique next step in the evaluation of the term $"pred" ("succ" ("pred" 0))$ has the following derivation tree:][取而代之，项 $"pred" ("succ" ("pred" 0))$ 求值中唯一的下一步有如下推导树：]

#rule-box(
  premises: (
    ([$"pred" 0 -> 0$ #h(2pt) $"E-PredZero"$],),
    ([$"succ" ("pred" 0) -> "succ" 0$ #h(2pt) $"E-Succ"$],),
  ),
  conclusion: ([$"pred" ("succ" ("pred" 0)) -> "pred" ("succ" 0)$],),
)

#bi[#text(weight: "bold")[Exercise 3.5.14 [« «]]: Show that Theorem 3.5.4 is also valid for the evaluation relation on arithmetic expressions: if $t -> t'$ and $t -> t''$, then $t' = t''$. #h(1fr) □][#text(weight: "bold")[练习 3.5.14 [« «]]：证明定理 3.5.4 对算术表达式上的求值关系同样成立：若 $t -> t'$ 且 $t -> t''$，则 $t' = t''$。#h(1fr) □]

#p2[Formalizing the operational semantics of a language forces us to specify the behavior of all terms, including, in the case at hand, terms like $"pred" 0$ and $"succ" "false"$.][形式化一个语言的操作语义，迫使我们规定所有项的行为，就本例而言，包括 $"pred" 0$ 与 $"succ false"$ 这样的项。]

#bi[Under the rules in Figure 3-2, the predecessor of $0$ is defined to be $0$.][按图 3-2 的规则，$0$ 的前驱被定义为 $0$。]

#bi[The successor of $"false"$, on the other hand, is not defined to evaluate to anything (i.e., it is a normal form).][而 $"false"$ 的后继则没有被定义为求值成任何东西（也就是说，它是一个范式）。]

#bi[We call such terms *stuck*.][我们把这样的项称为*停滞*的。]

#thm("Definition", "定义", "3.5.15", [], [])

#bi[A closed term is *stuck* if it is in normal form but not a value. #h(1fr) □][若闭项处于范式但不是值，则称它是*停滞*的。#h(1fr) □]

#p2[“Stuckness” gives us a simple notion of run-time error for our simple machine.][「停滞」为我们这台简单的机器提供了一个简单的运行时错误概念。]

#bi[Intuitively, it characterizes the situations where the operational semantics does not know what to do because the program has reached a “meaningless state.”][直观地说，它刻画的是这样的情形：由于程序到达了一个「无意义的状态」，操作语义不知道该做什么。]

#bi[In a more concrete implementation of the language, these states might correspond to machine failures of various kinds: segmentation faults, execution of illegal instructions, etc.][在该语言更具体的实现中，这些状态可能对应于各种机器故障：段错误、执行非法指令，等等。]

#bi[Here, we collapse all these kinds of bad behavior into the single concept of “stuck state.”][在这里，我们把所有这些种类的坏行为统统归并到「停滞状态」这一个概念之中。]

#bi[#text(weight: "bold")[Exercise 3.5.16 [Recommended, « « «]]: A different way of formalizing meaningless states of the abstract machine is to introduce a new term called $"wrong"$ and augment the operational semantics with rules that explicitly generate $"wrong"$ in all the situations where the present semantics gets stuck.][#text(weight: "bold")[练习 3.5.16［推荐，« « «］]：形式化抽象机无意义状态的另一种方式，是引入一个新项 $"wrong"$，并在操作语义中增加规则，在现有语义停滞的所有情形下显式地生成 $"wrong"$。]

#bi[To do this in detail, we introduce two new syntactic categories][为详细做到这一点，我们引入两个新的语法范畴]

#grammar((
  ([$"badnat"$], [#grid(columns: (4em, auto, auto), column-gutter: 1.2em, row-gutter: 3.5pt,
      [$"wrong"$], [run-time error], [运行时错误],
      [$"true"$], [constant true], [常量 $"true"$],
      [$"false"$], [constant false], [常量 $"false"$],
    )]),
  ([$"badbool"$], [#grid(columns: (4em, auto, auto), column-gutter: 1.2em, row-gutter: 3.5pt,
      [$"wrong"$], [run-time error], [运行时错误],
      [$n v$], [numeric value], [数值],
    )]),
))

#bi[and we augment the evaluation relation with the following rules:][并用如下规则扩充求值关系：]

#rule-box(
  conclusion: (
    ([$"if" "badbool" "then" t_1 "else" t_2 -> "wrong"$],),
    ([$"succ" "badnat" -> "wrong"$],),
    ([$"pred" "badnat" -> "wrong"$],),
    ([$"iszero" "badnat" -> "wrong"$ #h(2pt) $"(E-IsZero-Wrong)"$],),
  ),
)

#bi[Show that these two treatments of run-time errors agree by (1) finding a precise way of stating the intuition that “the two treatments agree,” and (2) proving it.][请证明这两种处理运行时错误的方式是一致的：（1）找到一种精确的方式来陈述「两种处理方式一致」这一直观想法；（2）证明它。]

#bi[As is often the case when proving things about programming languages, the tricky part here is formulating a precise statement to be proved—the proof itself should be straightforward. #h(1fr) □][正如证明关于程序设计语言的事情时常见的那样，这里棘手的部分在于表述出待证命题的精确形式——证明本身应当很直接。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 3.5.17 [Recommended, « « «]]: Two styles of operational semantics are in common use.][#text(weight: "bold")[练习 3.5.17［推荐，« « «］]：操作语义有两种常用的风格。]

#bi[The one used in this book is called the *small-step style*, because the definition of the evaluation relation shows how individual steps of computation are used to rewrite a term, bit by bit, until it eventually becomes a value.][本书所用的那种称为*小步风格*，因为其求值关系的定义展示了计算的各个单步如何把一个项一点一点地重写，直到它最终成为一个值。]

#bi[On top of this, we define a multi-step evaluation relation that allows us to talk about terms evaluating (in many steps) to values.][在此之上，我们定义一个多步求值关系，使我们可以谈论项（经许多步）求值成值。]

#bi[An alternative style, called *big-step semantics* (or sometimes *natural semantics*), directly formulates the notion of “this term evaluates to that final value,” written $t ⇓ v$.][另一种风格称为*大步语义*（有时也叫*自然语义*），它直接表述「这个项求值成那个最终值」这一概念，写作 $t ⇓ v$。]

#bi[The big-step evaluation rules for our language of boolean and arithmetic expressions look like this:][对于我们的布尔与算术表达式语言，大步求值规则如下：]

#rule-box(
  conclusion: ([$v ⇓ v$],),
)

#rule-box(
  premises: (([$t_1 ⇓ "true"$], [$t_2 ⇓ v_2$]),),
  conclusion: ([$"if" t_1 "then" t_2 "else" t_3 ⇓ v_2$],),
)

#rule-box(
  premises: (([$t_1 ⇓ "false"$], [$t_3 ⇓ v_3$]),),
  conclusion: ([$"if" t_1 "then" t_2 "else" t_3 ⇓ v_3$],),
)

#rule-box(
  premises: (([$t_1 ⇓ n v_1$],),),
  conclusion: ([$"succ" t_1 ⇓ "succ" n v_1$],),
)

#rule-box(
  premises: (([$t_1 ⇓ 0$],),),
  conclusion: ([$"pred" t_1 ⇓ 0$],),
)

#rule-box(
  premises: (([$t_1 ⇓ "succ" n v_1$],),),
  conclusion: ([$"pred" t_1 ⇓ n v_1$],),
)

#rule-box(
  premises: (([$t_1 ⇓ 0$],),),
  conclusion: ([$"iszero" t_1 ⇓ "true"$],),
)

#rule-box(
  premises: (([$t_1 ⇓ "succ" n v_1$],),),
  conclusion: ([$"iszero" t_1 ⇓ "false"$ #h(3pt) $"(B-IszeroSucc)"$],),
)

#bi[Show that the small-step and big-step semantics for this language coincide, i.e. $t ->^* v$ iff $t ⇓ v$. #h(1fr) □][证明本语言的小步语义与大步语义相互吻合，即 $t ->^* v$ 当且仅当 $t ⇓ v$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 3.5.18 [« « 3]]: Suppose we want to change the evaluation strategy of our language so that the then and else branches of an $"if"$ expression are evaluated (in that order) before the guard is evaluated.][#text(weight: "bold")[练习 3.5.18 [« « 3]]：假设我们想改变本语言的求值策略，使得 $"if"$ 表达式的 then 与 else 分支先于守卫被求值（按此顺序）。]

#bi[Show how the evaluation rules need to change to achieve this effect. #h(1fr) □][请说明求值规则应如何改动才能达到这一效果。#h(1fr) □]

#sec("3.6", [Notes], [注记])

#bi[The ideas of abstract and concrete syntax, parsing, etc., are explained in dozens of textbooks on compilers.][抽象语法与具体语法、语法分析等概念，在几十本编译原理教科书中都有讲解。]

#bi[Inductive definitions, systems of inference rules, and proofs by induction are covered in more detail by Winskel (1993) and Hennessy (1990).][归纳定义、推理规则系统以及归纳证明，在 Winskel（1993）与 Hennessy（1990）中有更详细的讨论。]

#bi[The style of operational semantics that we are using here goes back to a technical report by Plotkin (1981).][我们这里所使用的操作语义风格，可以追溯到 Plotkin（1981）的一份技术报告。]

#bi[The big-step style (Exercise 3.5.17) was developed by Kahn (1987).][大步风格（练习 3.5.17）由 Kahn（1987）发展而来。]

#bi[See Astesiano (1991) and Hennessy (1990) for more detailed developments.][更详细的展开可参看 Astesiano（1991）与 Hennessy（1990）。]

#bi[Structural induction was introduced to computer science by Burstall (1969).][结构归纳是由 Burstall（1969）引入计算机科学的。]

#epigraph[Q: Why bother doing proofs about programming languages? They are almost always boring if the definitions are right. #linebreak() A: The definitions are almost always wrong. #h(1em) —Anonymous][问：何必费劲去作关于程序设计语言的证明呢？只要定义是对的，它们几乎总是乏味的。#linebreak() 答：定义几乎总是错的。 #h(1em) ——佚名]
