#import "../template.typ": *

#chapter("4", [An ML Implementation of Arithmetic Expressions], [算术表达式的 ML 实现])

// 模板中的 #code 在 Typst 0.13 下把 leading 作为命名参数传给 text()，会报错；
// 这里按原样式（等宽、8.2pt、行距 0.5em、左缩进 1.2em、通栏）在本地重定义。
#let code(lines) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em),
  breakable: false,
  {
    set par(leading: 0.5em)
    text(font: mono-font, size: 8.2pt,
      lines.map(l => l).join(linebreak()))
  }
)

#p2[Working with formal definitions such as those in the previous chapter is often easier when the intuitions behind the definitions are “grounded” by a connection to a concrete implementation.][与上一章那样的形式化定义打交道时，如果把定义背后的直觉通过一个具体实现「落到实处」，往往会更容易。]

#bi[We describe here the key components of an implementation of our language of booleans and arithmetic expressions.][这里我们描述布尔表达式与算术表达式这套语言的一个实现中的关键组成部分。]

#bi[(Readers who do not intend to work with the implementations of the typecheckers described later can skip this chapter and all later chapters with the phrase “ML Implementation” in their titles.)][（不打算使用后面介绍的类型检查器实现的读者，可以跳过本章以及所有标题中含有「ML 实现」字样的后续章节。）]

#p2[The code presented here (and in the implementation sections throughout the book) is written in a popular language from the ML family (Gordon, Milner, and Wadsworth, 1979) called Objective Caml, or OCaml for short (Leroy, 2000; Cousineau and Mauny, 1998).][本书给出的代码（以及全书中各实现章节的代码）都用 ML 家族中一种流行的语言写成（Gordon、Milner 与 Wadsworth，1979），这种语言叫 Objective Caml，简称 OCaml（Leroy，2000；Cousineau 与 Mauny，1998）。]

#bi[Only a small subset of the full OCaml language is used; it should be easy to translate the examples here into most other languages.][这里只用到完整 OCaml 语言的一小部分；把这里的例子移植到大多数其他语言应当都不难。]

#bi[The most important requirements are automatic storage management (garbage collection) and easy facilities for defining recursive functions by pattern matching over structured data types.][最重要的要求是自动存储管理（垃圾回收），以及便于通过对结构化数据类型作模式匹配来定义递归函数。]

#bi[Other functional languages such as Standard ML (Milner, Tofte, Harper, and MacQueen, 1997), Haskell (Hudak et al., 1992; Thompson, 1999), and Scheme (Kelsey, Clinger, and Rees, 1998; Dybvig, 1996) (with some pattern-matching extension) are fine choices.][其他函数式语言，如 Standard ML（Milner、Tofte、Harper 与 MacQueen，1997）、Haskell（Hudak 等，1992；Thompson，1999）和带某种模式匹配扩展的 Scheme（Kelsey、Clinger 与 Rees，1998；Dybvig，1996），都是不错的选择。]

#bi[Languages with garbage collection but without pattern matching, such as Java (Arnold and Gosling, 1996) and pure Scheme, are somewhat heavy for the sorts of programming we’ll be doing.][有垃圾回收但不支持模式匹配的语言，如 Java（Arnold 与 Gosling，1996）和纯 Scheme，对我们要做的这类编程来说稍显笨重。]

#bi[Languages with neither, such as C (Kernighan and Ritchie, 1988), are even less suitable.][两者都没有的语言，如 C（Kernighan 与 Ritchie，1988），就更不合适了。]

#sec("4.1", [Syntax], [语法])

#p2[Our first job is to define a type of OCaml values representing terms.][我们的第一项任务是定义一个表示项的 OCaml 值类型。]

#bi[OCaml’s datatype definition mechanism makes this easy: the following declaration is a straightforward transliteration of the grammar on page 24.][OCaml 的数据类型定义机制使这变得很容易：下面这个声明是对第 24 页语法的直接转写。]

#code((
  "type term =",
  "    TmTrue of info",
  "  | TmFalse of info",
  "  | TmIf of info * term * term * term",
  "  | TmZero of info",
  "  | TmSucc of info * term",
  "  | TmPred of info * term",
  "  | TmIsZero of info * term",
))

#p2[The constructors #raw("TmTrue") to #raw("TmIsZero") name the different sorts of nodes in the abstract syntax trees of type #raw("term")#text(";") the type following #raw("of") in each case specifies the number of subtrees that will be attached to that type of node.][构造子 #raw("TmTrue") 至 #raw("TmIsZero") 命名了类型为 #raw("term") 的抽象语法树中不同种类的结点；每种构造子中 #raw("of") 后面的类型规定了将挂到该类结点上的子树数目。]

#p2[Each abstract syntax tree node is annotated with a value of type #raw("info"), which describes where (what character position in which source file) the node originated.][每个抽象语法树结点都带有一个类型为 #raw("info") 的值的标注，它说明该结点源自何处（哪个源文件的哪个字符位置）。]

#bi[This information is created by the parser when it scans the input file, and it is used by printing functions to indicate to the user where an error occurred.][这一信息由语法分析器在扫描输入文件时创建，并被打印函数用来向用户指出错误发生的位置。]

#bi[For purposes of understanding the basic algorithms of evaluation, typechecking, etc., this information could just as well be omitted; it is included here only so that readers who wish to experiment with the implementations themselves will see the code in exactly the same form as discussed in the book.][就理解求值、类型检查等基本算法而言，这一信息完全可以省略；这里把它包含进来，只是为了让想要亲手试验这些实现的读者看到的代码与书中讨论的代码形式完全一致。]

#p2[In the definition of the evaluation relation, we’ll need to check whether a term is a numeric value:][在定义求值关系时，我们需要检查一个项是否为数值：]

#code((
  "let rec isnumericval t = match t with",
  "    TmZero(_) → true",
  "  | TmSucc(_,t1) → isnumericval t1",
  "  | _ → false",
))

#p2[This is a typical example of recursive definition by pattern matching in OCaml: #raw("isnumericval") is defined as the function that, when applied to #raw("TmZero"), returns #raw("true")#text(";") when applied to #raw("TmSucc") with subtree #raw("t1") makes a recursive call to check whether #raw("t1") is a numeric value; and when applied to any other term returns #raw("false").][这是 OCaml 中通过模式匹配作递归定义的一个典型例子：#raw("isnumericval") 定义为一个函数，作用于 #raw("TmZero") 时返回 #raw("true")；作用于带子树 #raw("t1") 的 #raw("TmSucc") 时递归调用，检查 #raw("t1") 是否为数值；作用于任何其他项时返回 #raw("false")。]

#bi[The underscores in some of the patterns are “don’t care” entries that match anything in the term at that point; they are used in the first two clauses to ignore the #raw("info") annotations and in the final clause to match any term whatsoever.][有些模式中的下划线是「不关心」条目，可以匹配该位置上项中的任何内容；它们在前两个子句中用来忽略 #raw("info") 标注，在最后一个子句中用来匹配任意项。]

#bi[The #raw("rec") keyword tells the compiler that this is a recursive function definition—i.e., that the reference to #raw("isnumericval") in its body refers to the function now being defined, rather than to some earlier binding with the same name.][关键字 #raw("rec") 告诉编译器这是一个递归函数定义——也就是说，函数体中对 #raw("isnumericval") 的引用指的是当前正在定义的函数，而不是同名的某个更早的绑定。]

#p2[Note that the ML code in the above definition has been “prettified” in some small ways during typesetting, both for ease of reading and for consistency with the lambda-calculus examples.][注意，上面定义中的 ML 代码在排版时做了一些小的「美化」，既是为了便于阅读，也是为了与 lambda 演算的例子保持一致。]

#bi[For instance, we use a real arrow symbol (→) instead of the two-character sequence #raw("->").][例如，我们用真正的箭头符号（→）代替两字符序列 #raw("->")。]

#bi[A complete list of these prettifications can be found on the book’s web site.][这些美化处理的完整列表可以在本书的网站上找到。]

#p2[The function that checks whether a term is a value is similar:][检查一个项是否为值的函数与此类似：]

#code((
  "let rec isval t = match t with",
  "    TmTrue(_)  → true",
  "  | TmFalse(_) → true",
  "  | t when isnumericval t → true",
  "  | _ → false",
))

#p2[The third clause is a “conditional pattern”: it matches any term #raw("t"), but only so long as the boolean expression #raw("isnumericval t") yields #raw("true").][第三个子句是一个「条件模式」：它匹配任何项 #raw("t")，但仅当布尔表达式 #raw("isnumericval t") 求值为 #raw("true") 时才匹配。]

#sec("4.2", [Evaluation], [求值])

#p2[The implementation of the evaluation relation closely follows the single-step evaluation rules in Figures 3-1 and 3-2.][求值关系的实现紧密遵循图 3-1 与图 3-2 中的单步求值规则。]

#bi[As we have seen, these rules define a partial function that, when applied to a term that is not yet a value, yields the next step of evaluation for that term.][如我们已经看到的，这些规则定义了一个部分函数：作用于一个还不是值的项时，它给出该项求值的下一步。]

#bi[When applied to a value, the result of the evaluation function yields no result.][作用于一个值时，求值函数不给出任何结果。]

#bi[To translate the evaluation rules into OCaml, we need to make a decision about how to handle this case.][要把求值规则转写成 OCaml，我们需要决定如何处理这种情形。]

#bi[One straightforward approach is to write the single-step evaluation function #raw("eval1") so that it raises an exception when none of the evaluation rules apply to the term that it is given.][一种直接的做法是把单步求值函数 #raw("eval1") 写成这样：当没有任何求值规则适用于给定的项时，它抛出一个异常。]

#bi[(Another possibility would be to make the single-step evaluator return a #raw("term option") indicating whether it was successful and, if so, giving the resulting term; this would also work fine, but would require a little more bookkeeping.)][（另一种做法是让单步求值器返回一个 #raw("term option")，用以表明是否成功，若成功则给出所得项；这同样可行，但需要多做一些簿记工作。）]

#bi[We begin by defining the exception to be raised when no evaluation rule applies:][我们首先定义在没有求值规则适用时要抛出的异常：]

#code((
  "exception NoRuleApplies",
))

#bi[Now we can write the single-step evaluator itself.][现在可以写出单步求值器本身了。]

#code((
  "let rec eval1 t = match t with",
  "    TmIf(_,TmTrue(_),t2,t3) →",
  "      t2",
  "  | TmIf(_,TmFalse(_),t2,t3) →",
  "      t3",
  "  | TmIf(fi,t1,t2,t3) →",
  "      let t1' = eval1 t1 in",
  "      TmIf(fi, t1', t2, t3)",
  "  | TmSucc(fi,t1) →",
  "      let t1' = eval1 t1 in",
  "      TmSucc(fi, t1')",
  "  | TmPred(_,TmZero(_)) →",
  "      TmZero(dummyinfo)",
  "  | TmPred(_,TmSucc(_,nv1)) when (isnumericval nv1) →",
  "      nv1",
  "  | TmPred(fi,t1) →",
  "      let t1' = eval1 t1 in",
  "      TmPred(fi, t1')",
  "  | TmIsZero(_,TmZero(_)) →",
  "      TmTrue(dummyinfo)",
  "  | TmIsZero(_,TmSucc(_,nv1)) when (isnumericval nv1) →",
  "      TmFalse(dummyinfo)",
  "  | TmIsZero(fi,t1) →",
  "      let t1' = eval1 t1 in",
  "      TmIsZero(fi, t1')",
  "  | _ →",
  "      raise NoRuleApplies",
))

#p2[Note that there are several places where we are constructing terms from scratch rather than reorganizing existing terms.][注意，有几处我们是从零开始构造项，而不是重新组织已有的项。]

#bi[Since these new terms do not exist in the user’s original source file, their #raw("info") annotations are not useful.][由于这些新项并不存在于用户的原始源文件中，它们的 #raw("info") 标注没有用处。]

#bi[The constant #raw("dummyinfo") is used as the #raw("info") annotation in such terms.][在这种项中，常量 #raw("dummyinfo") 被用作 #raw("info") 标注。]

#bi[The variable name #raw("fi") (for “file information”) is consistently used to match #raw("info") annotations in patterns.][变量名 #raw("fi")（表示「文件信息」）始终用来匹配模式中的 #raw("info") 标注。]

#p2[Another point to notice in the definition of #raw("eval1") is the use of explicit #raw("when") clauses in patterns to capture the effect of metavariable names like #raw("v") and #raw("nv") in the presentation of the evaluation relation in Figures 3-1 and 3-2.][#raw("eval1") 的定义中另一点值得注意的是模式里显式 #raw("when") 子句的使用，它们用来体现图 3-1 与图 3-2 中求值关系表述里诸如 #raw("v") 与 #raw("nv") 这类元变量名所起的作用。]

#bi[In the clause for evaluating #raw("TmPred(_,TmSucc(_,nv1))"), for example, the semantics of OCaml patterns will allow #raw("nv1") to match any term whatsoever, which is not what we want; adding #raw("when (isnumericval nv1)") restricts the rule so that it can fire only when the term matched by #raw("nv1") is actually a numeric value.][例如，在求值 #raw("TmPred(_,TmSucc(_,nv1))") 的子句中，OCaml 模式的语义会允许 #raw("nv1") 匹配任何项，这不是我们想要的；加上 #raw("when (isnumericval nv1)") 就限制了该规则，使它只在 #raw("nv1") 匹配的项确实是数值时才能触发。]

#bi[(We could, if we wanted, rewrite the original inference rules in the same style as the ML patterns, turning the implicit constraints arising from metavariable names into explicit side conditions on the rules, at some cost in compactness and readability.)][（如果愿意，我们也可以按 ML 模式那样的风格重写原来的推理规则，把由元变量名引起的隐式约束变成规则上的显式边条件，代价是牺牲一些紧凑性与可读性。）]

#rule-box(
  label: "E-PredSucc",
  premises: (
    ([$t_1$ is a numeric value],),
  ),
  conclusion: ([$"pred" ("succ" t_1) -> t_1$],),
)

#p2[Finally, the #raw("eval") function takes a term and finds its normal form by repeatedly calling #raw("eval1").][最后，#raw("eval") 函数接受一个项，通过反复调用 #raw("eval1") 求出它的范式。]

#bi[Whenever #raw("eval1") returns a new term #raw("t")′, we make a recursive call to #raw("eval") to continue evaluating from #raw("t")′.][每当 #raw("eval1") 返回一个新项 #raw("t")′，我们就递归调用 #raw("eval") 从 #raw("t")′ 继续求值。]

#bi[When #raw("eval1") finally reaches a point where no rule applies, it raises the exception #raw("NoRuleApplies"), causing #raw("eval") to break out of the loop and return the final term in the sequence.#footnote[We write #raw("eval") this way for the sake of simplicity, but putting a #raw("try") handler in a recursive loop is not actually very good style in ML. #text(font: cjk-font)[我们这样写 #raw("eval") 是为了简单，但把 #raw("try") 处理器放在递归循环里，在 ML 中其实并不是很好的风格。]]][每当 #raw("eval1") 最终到达没有规则可用的地步时，它抛出异常 #raw("NoRuleApplies")，使 #raw("eval") 跳出循环并返回序列中的最后一个项。]

#code((
  "let rec eval t =",
  "  try let t' = eval1 t",
  "     in eval t'",
  "     with NoRuleApplies → t",
))

#p2[Obviously, this simple evaluator is tuned for easy comparison with the mathematical definition of evaluation, not for finding normal forms as quickly as possible.][显然，这个简单的求值器是为了便于与求值的数学定义作比较而设计的，而不是为了尽可能快地求出范式。]

#bi[A somewhat more efficient algorithm can be obtained by starting instead from the “big-step” evaluation rules in Exercise 4.2.2.][若改为从练习 4.2.2 的「大步」求值规则出发，可以得到效率更高一些的算法。]

#bi[#text(weight: "bold")[Exercise 4.2.1 [« «]]: Why not? What is a better way to write #raw("eval")? #h(1fr) □][#text(weight: "bold")[练习 4.2.1 [« «]]：为什么这样写不好？编写 #raw("eval") 的更好方式是什么？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 4.2.2 [Recommended, « « «]]: Change the definition of the #raw("eval") function in the #raw("arith") implementation to the big-step style introduced in Exercise 3.5.17. #h(1fr) □][#text(weight: "bold")[练习 4.2.2［推荐，« « «］]：把 #raw("arith") 实现中 #raw("eval") 函数的定义改为练习 3.5.17 引入的大步风格。#h(1fr) □]

#sec("4.3", [The Rest of the Story], [其余部分])

#p2[Of course, there are many parts to an interpreter or compiler—even a very simple one—besides those we have discussed explicitly here.][当然，一个解释器或编译器——即便非常简单——除了我们这里明确讨论的部分之外，还有许多其他部分。]

#bi[In reality, terms to be evaluated start out as sequences of characters in files.][现实中，待求值的项最初是文件中的字符序列。]

#bi[They must be read from the file system, processed into streams of tokens by a lexical analyzer, and further processed into abstract syntax trees by a parser, before they can actually be evaluated by the functions that we have seen.][它们必须先从文件系统读入，由词法分析器处理成词元流，再由语法分析器进一步处理成抽象语法树，然后才能由我们看到的这些函数真正求值。]

#bi[Furthermore, after evaluation, the results need to be printed out.][此外，求值之后还需要把结果打印出来。]

#block(width: 100%, above: 0.85em, below: 0.85em)[
  #grid(columns: (68pt, 40pt, 68pt, 40pt, 68pt, 40pt, 68pt, 40pt, 68pt),
    align: center + horizon, column-gutter: 0pt,
    box(width: 68pt, stroke: 0.5pt, inset: (x: 3pt, y: 4pt))[#align(center)[file I/O #linebreak() #text(font: cjk-font, size: 7.6pt)[文件 I/O]]],
    stack(spacing: 0.8pt, align(center, text(size: 6.5pt)[chars]), align(center, text(font: cjk-font, size: 6.5pt)[字符]), align(center, $arrow.r$)),
    box(width: 68pt, stroke: 0.5pt, inset: (x: 3pt, y: 4pt))[#align(center)[lexing #linebreak() #text(font: cjk-font, size: 7.6pt)[词法分析]]],
    stack(spacing: 0.8pt, align(center, text(size: 6.5pt)[tokens]), align(center, text(font: cjk-font, size: 6.5pt)[词元]), align(center, $arrow.r$)),
    box(width: 68pt, stroke: 0.5pt, inset: (x: 3pt, y: 4pt))[#align(center)[parsing #linebreak() #text(font: cjk-font, size: 7.6pt)[语法分析]]],
    stack(spacing: 0.8pt, align(center, text(size: 6.5pt)[terms]), align(center, text(font: cjk-font, size: 6.5pt)[项]), align(center, $arrow.r$)),
    box(width: 68pt, stroke: 0.5pt, inset: (x: 3pt, y: 4pt))[#align(center)[evaluation #linebreak() #text(font: cjk-font, size: 7.6pt)[求值]]],
    stack(spacing: 0.8pt, align(center, text(size: 6.5pt)[values]), align(center, text(font: cjk-font, size: 6.5pt)[值]), align(center, $arrow.r$)),
    box(width: 68pt, stroke: 0.5pt, inset: (x: 3pt, y: 4pt))[#align(center)[printing #linebreak() #text(font: cjk-font, size: 7.6pt)[打印]]],
  )
]

#bi[Interested readers are encouraged to have a look at the on-line OCaml code for the whole interpreter.][有兴趣的读者不妨看一看整个解释器的在线 OCaml 代码。]
