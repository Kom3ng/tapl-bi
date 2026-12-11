#import "../template.typ": *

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

#chapter("7", [An ML Implementation of the Lambda-Calculus], [Lambda 演算的 ML 实现])

#bi[In this chapter we construct an interpreter for the untyped lambda-calculus, based on the interpreter for arithmetic expressions in Chapter 4 and on the treatment of variable binding and substitution in Chapter 6.][本章我们构造一个无类型 lambda 演算的解释器，它基于第 4 章算术表达式的解释器，以及第 6 章对变量绑定与替换的处理。]

#p2[An executable evaluator for untyped lambda-terms can be obtained by a straightforward translation of the foregoing definitions into OCaml.][把前面的定义直截了当地翻译成 OCaml，就能得到一个可执行的无类型 lambda 项求值器。]

#bi[As in Chapter 4, we show just the core algorithms, ignoring issues of lexical analysis, parsing, printing, and so forth.][与第 4 章一样，我们只展示核心算法，忽略词法分析、语法分析、打印等问题。]

#sec("7.1", [Terms and Contexts], [项与上下文])

#bi[We can obtain a datatype representing abstract syntax trees for terms by directly transliterating Definition 6.1.2:][把定义 6.1.2 直接转写过来，就能得到表示项之抽象语法树的数据类型：]

#code((
  "type term =",
  "  TmVar of int",
  "  | TmAbs of term",
  "  | TmApp of term * term",
))

#bi[The representation of a variable is a number—its de Bruijn index.][变量的表示是一个数——它的 de Bruijn 索引。]

#bi[The representation of an abstraction carries just a subterm for the abstraction’s body.][抽象的表示只携带抽象体这一个子项。]

#bi[An application carries the two subterms being applied.][应用的表示携带被应用的那两个子项。]

#p2[The definition actually used in our implementation, however, will carry a little bit more information.][不过，我们实现中实际使用的定义会多携带一点信息。]

#bi[First, as before, it is useful to annotate every term with an element of the type `info` recording the file position where that term was originally found, so that error printing routines can direct the user (or even the user’s text editor, automatically) to the precise point where the error occurred.][首先，和之前一样，给每个项标注一个 `info` 类型的元素是有用的：它记录该项最初在文件中出现的位置，这样错误打印例程就能把用户（甚至自动地把用户的文本编辑器）引向错误发生的准确位置。]

#code((
  "type term =",
  "  TmVar of info * int",
  "  | TmAbs of info * term",
  "  | TmApp of info * term * term",
))

#p2[Second, for purposes of debugging, it is helpful to carry an extra number on each variable node, as a consistency check.][其次，为了调试，在每个变量结点上额外携带一个数作为一致性检查是有帮助的。]

#bi[The convention will be that this second number will always contain the total length of the context in which the variable occurs.][约定是：第二个数始终保存该变量所在上下文的整体长度。]

#code((
  "type term =",
  "  TmVar of info * int * int",
  "  | TmAbs of info * term",
  "  | TmApp of info * term * term",
))

#bi[Whenever a variable is printed, we will verify that this number corresponds to the actual size of the current context; if it does not, then a shift operation has been forgotten someplace.][每当打印一个变量时，我们都会核验这个数是否与当前上下文的实际大小相符；若不相符，就说明某处漏掉了一次移位操作。]

#p2[One last refinement also concerns printing.][最后一项改进同样与打印有关。]

#bi[Although terms are represented internally using de Bruijn indices, this is obviously not how they should be presented to the user: we should convert from the ordinary representation to nameless terms during parsing, and convert back to ordinary form during printing.][虽然项在内部用 de Bruijn 索引表示，但这显然不是应当呈现给用户的形式：我们应在语法分析时把通常的表示转换为无名项，在打印时再转换回通常形式。]

#bi[There is nothing very hard about this, but we should not do it completely naively (for example, generating completely fresh symbols for the names of variables), since then the names of the bound variables in the terms that are printed would have nothing to do with the names in the original program.][这件事并不难，但我们不应完全天真地去做（例如为变量名生成全新的符号），否则打印出来的项中约束变量的名字将与原程序中的名字毫无关系。]

#bi[This can be fixed by annotating each abstraction with a string to be used as a hint for the name of the bound variable.][解决办法是给每个抽象标注一个字符串，作为该约束变量名字的提示。]

#code((
  "type term =",
  "  TmVar of info * int * int",
  "  | TmAbs of info * string * term",
  "  | TmApp of info * term * term",
))

#bi[The basic operations on terms (substitution in particular) do not do anything fancy with these strings: they are simply carried along in their original form, with no checks for name clashes, capture, etc.][项上的基本操作（尤其是替换）不会对这些字符串做任何花哨的处理：它们只是按原样被携带，不检查名字冲突、捕获等。]

#bi[When the printing routine needs to generate a fresh name for a bound variable, it tries first to use the supplied hint; if this turns out to clash with a name already used in the current context, it tries similar names, adding primes until it finds one that is not currently being used.][当打印例程需要为约束变量生成一个新鲜名字时，它首先尝试使用提供的提示；若该名字与当前上下文中已有的名字冲突，就尝试相似的名字，不断添加撇号，直到找到一个当前未使用的名字。]

#bi[This ensures that the printed term will be similar to what the user expects, modulo a few primes.][这确保打印出的项与用户预期相近，至多相差几个撇号。]

#p2[The printing routine itself looks like this:][打印例程本身如下：]

#code((
  "let rec printtm ctx t = match t with",
  "    TmAbs(fi,x,t1) ->",
  "      let (ctx',x') = pickfreshname ctx x in",
  "      pr \"(lambda \"; pr x'; pr \". \"; printtm ctx' t1; pr \")\"",
  "  | TmApp(fi, t1, t2) ->",
  "      pr \"(\"; printtm ctx t1; pr \" \"; printtm ctx t2; pr \")\"",
  "  | TmVar(fi,x,n) ->",
  "      if ctxlength ctx = n then",
  "        pr (index2name fi ctx x)",
  "      else",
  "        pr \"[bad index]\"",
))

#bi[It uses the datatype `context`,][它使用数据类型 `context`，]

#code((
  "type context = (string * binding) list",
))

#bi[which is just a list of strings and associated bindings.][它只是一个字符串与关联绑定的列表。]

#bi[For the moment, the bindings themselves are completely trivial][眼下，绑定本身完全是平凡的]

#code((
  "type binding = NameBind",
))

#bi[carrying no interesting information.][不携带任何有趣的信息。]

#bi[Later on (in Chapter 10), we’ll introduce other clauses of the `binding` type that will keep track of the type assumptions associated with variables and other similar information.][后面（第 10 章）我们会引入 `binding` 类型的其他子句，用来记录与变量相关联的类型假设以及其他类似信息。]

#p2[The printing function also relies on several lower-level functions: `pr` sends a string to the standard output stream; `ctxlength` returns the length of a context; `index2name` looks up the string name of a variable from its index.][打印函数还依赖几个较低层的函数：`pr` 把字符串送到标准输出流；`ctxlength` 返回上下文的长度；`index2name` 由变量的索引查出其字符串名字。]

#bi[The most interesting one is `pickfreshname`, which takes a context `ctx` and a string hint `x`, finds a name `x'` similar to `x` such that `x'` is not already listed in `ctx`, adds `x'` to `ctx` to form a new context `ctx'`, and returns both `ctx'` and `x'` as a pair.][最有意思的是 `pickfreshname`：它接受上下文 `ctx` 与字符串提示 `x`，找出一个与 `x` 相似且尚未列在 `ctx` 中的名字 `x'`，把 `x'` 加入 `ctx` 得到新上下文 `ctx'`，并以二元组的形式返回 `ctx'` 与 `x'`。]

#p2[The actual printing function found in the untyped implementation on the book’s web site is somewhat more complicated than this one, taking into account two additional issues.][本书网站提供的无类型实现中，实际的打印函数比这个要复杂一些，它额外考虑了两个问题。]

#bi[First, it leaves out as many parentheses as possible, following the conventions that application associates to the left and the bodies of abstractions extend as far to the right as possible.][第一，它尽可能省略括号，遵循应用左结合、抽象体尽可能向右延伸的约定。]

#bi[Second, it generates formatting instructions for a low-level pretty printing module (the OCaml Format library) that makes decisions about line breaking and indentation.][第二，它为低层的美化打印模块（OCaml 的 Format 库）生成格式化指令，由该模块决定换行与缩进。]

#sec("7.2", [Shifting and Substitution], [移位与替换])

#bi[The definition of shifting (6.2.1) can be translated almost symbol for symbol into OCaml.][移位（6.2.1）的定义几乎可以逐符号翻译成 OCaml。]

#code((
  "let termShift d t =",
  "  let rec walk c t = match t with",
  "      TmVar(fi,x,n) -> if x>=c then TmVar(fi,x+d,n+d)",
  "                       else TmVar(fi,x,n+d)",
  "    | TmAbs(fi,x,t1) -> TmAbs(fi, x, walk (c+1) t1)",
  "    | TmApp(fi,t1,t2) -> TmApp(fi, walk c t1, walk c t2)",
  "  in walk 0 t",
))

#bi[The internal shifting $arrow.t^d_c (t)$ is here represented by a call to the inner function `walk c t`.][内部的移位 $arrow.t^d_c (t)$ 在这里表示为对内部函数 `walk c t` 的调用。]

#bi[Since $d$ never changes, there is no need to pass it along to each call to `walk`: we just use the outer binding of $d$ when we need it in the variable case of `walk`.][由于 $d$ 从不改变，无需把它传给每次对 `walk` 的调用：在 `walk` 的变量情形中需要它时，直接使用外层的 $d$ 绑定即可。]

#bi[The top-level shift $arrow.t^d (t)$ is represented by `termShift d t`.][顶层的移位 $arrow.t^d (t)$ 由 `termShift d t` 表示。]

#bi[(Note that `termShift` itself is not marked recursive, since all it does is call `walk` once.)][（注意 `termShift` 本身并未标为递归，因为它所做的只是调用一次 `walk`。）]

#p2[Similarly, the substitution function comes almost directly from Definition 6.2.4:][类似地，替换函数几乎直接来自定义 6.2.4：]

#code((
  "let termSubst j s t =",
  "  let rec walk c t = match t with",
  "      TmVar(fi,x,n) -> if x=j+c then termShift c s else TmVar(fi,x,n)",
  "    | TmAbs(fi,x,t1) -> TmAbs(fi, x, walk (c+1) t1)",
  "    | TmApp(fi,t1,t2) -> TmApp(fi, walk c t1, walk c t2)",
  "  in walk 0 t",
))

#bi[The substitution $[j |-> s] t$ of term $s$ for the variable numbered $j$ in term $t$ is written as `termSubst j s t` here.][把项 $s$ 替换项 $t$ 中编号为 $j$ 的变量，记作 $[j |-> s] t$，在这里写作 `termSubst j s t`。]

#bi[The only difference from the original definition of substitution is that here we do all the shifting of $s$ at once, in the `TmVar` case, rather than shifting $s$ up by one every time we go through a binder.][与原来的替换定义相比，唯一的区别是：这里在 `TmVar` 情形中一次性完成对 $s$ 的全部移位，而不是每穿过一层绑定就把它上移一位。]

#bi[This means that the argument $j$ is the same in every call to `walk`, and we can omit it from the inner definition.][这意味着实参 $j$ 在每次调用 `walk` 时都相同，因此可以从内部定义中省略它。]

#p2[The reader may note that the definitions of `termShift` and `termSubst` are very similar, differing only in the action that is taken when a variable is reached.][读者可能注意到，`termShift` 与 `termSubst` 的定义非常相似，只在到达变量时所采取的动作上不同。]

#bi[The untyped implementation available from the book’s web site exploits this observation to express both shifting and substitution operations as special cases of a more general function called `tmmap`.][本书网站提供的无类型实现利用这一点，把移位与替换两种操作都表达为一个更一般的函数 `tmmap` 的特例。]

#bi[Given a term $t$ and a function `onvar`, the result of `tmmap onvar t` is a term of the same shape as $t$ in which every variable has been replaced by the result of calling `onvar` on that variable.][给定项 $t$ 与函数 `onvar`，`tmmap onvar t` 的结果是一个与 $t$ 形状相同的项，其中每个变量都被替换为对该变量调用 `onvar` 的结果。]

#bi[This notational trick saves quite a bit of tedious repetition in some of the larger calculi; §25.2 explains it in more detail.][这一记号技巧在某些较大的演算中省去了相当多乏味的重复；§25.2 会更详细地解释它。]

#p2[In the operational semantics of the lambda-calculus, the only place where substitution is used is in the beta-reduction rule.][在 lambda 演算的操作语义中，唯一用到替换的地方是 $beta$-归约规则。]

#bi[As we noted before, this rule actually performs several operations: the term being substituted for the bound variable is first shifted up by one, then the substitution is made, and then the whole result is shifted down by one to account for the fact that the bound variable has been used up.][如前所述，这条规则实际上执行了好几个操作：先将被替换约束变量的项上移一位，再进行替换，最后把整个结果下移一位，以补偿该约束变量已被用掉这一事实。]

#bi[The following definition encapsulates this sequence of steps:][下面的定义把这一系列步骤封装起来：]

#code((
  "let termSubstTop s t =",
  "  termShift (-1) (termSubst 0 (termShift 1 s) t)",
))

#sec("7.3", [Evaluation], [求值])

#bi[As in Chapter 3, the evaluation function depends on an auxiliary predicate `isval`:][与第 3 章一样，求值函数依赖一个辅助谓词 `isval`：]

#code((
  "let rec isval ctx t = match t with",
  "    TmAbs(_,_,_) -> true",
  "  | _ -> false",
))

#bi[The single-step evaluation function is a direct transcription of the evaluation rules, except that we pass a context `ctx` along with the term.][单步求值函数是求值规则的直接转写，只是我们随项一起传入一个上下文 `ctx`。]

#bi[This argument is not used in the present `eval1` function, but it is needed by some of the more complex evaluators later on.][这个参数在现在的 `eval1` 函数中没有用到，但后面的某些更复杂的求值器会需要它。]

#code((
  "let rec eval1 ctx t = match t with",
  "    TmApp(fi,TmAbs(_,x,t12),v2) when isval ctx v2 ->",
  "      termSubstTop v2 t12",
  "  | TmApp(fi,v1,t2) when isval ctx v1 ->",
  "      let t2' = eval1 ctx t2 in",
  "      TmApp(fi, v1, t2')",
  "  | TmApp(fi,t1,t2) ->",
  "      let t1' = eval1 ctx t1 in",
  "      TmApp(fi, t1', t2)",
  "  | _ ->",
  "      raise NoRuleApplies",
))

#bi[The multi-step evaluation function is the same as before, except for the `ctx` argument:][多步求值函数与之前相同，只是多了 `ctx` 参数：]

#code((
  "let rec eval ctx t =",
  "  try let t' = eval1 ctx t",
  "      in eval ctx t'",
  "  with NoRuleApplies -> t",
))

#block(breakable: false)[
  #bi[#text(weight: "bold")[Exercise 7.3.1 [Recommended, « « « 3]]: Change this implementation to use the “big-step” style of evaluation introduced in Exercise 5.3.8. #h(1fr) □][
    #text(weight: "bold")[练习 7.3.1［推荐，« « « 3］]：请修改这一实现，改用练习 5.3.8 中引入的「大步」求值风格。#h(1fr) □
  ]
]

#sec("7.4", [Notes], [注记])

#bi[The treatment of substitution presented in this chapter, though sufficient for our purposes in this book, is far from the final word on the subject.][本章给出的替换处理，虽然足以满足本书的目的，但远不是这个课题的最终结论。]

#bi[In particular, the beta-reduction rule in our evaluator “eagerly” substitutes the argument value for the bound variable in the function’s body.][特别地，我们的求值器中的 $beta$-归约规则「急切地」把参数值替换到函数体中的约束变量处。]

#bi[Interpreters (and compilers) for functional languages that are tuned for speed instead of simplicity use a different strategy: instead of actually performing the substitution, we simply record an association between the bound variable name and the argument value in an auxiliary data structure called the environment, which is carried along with the term being evaluated.][为速度而非简洁性调优的函数式语言解释器（以及编译器）采用另一种策略：并不真正执行替换，而是在一个称为环境的辅助数据结构中记录约束变量名与参数值之间的关联，该结构随被求值的项一起传递。]

#bi[When we reach a variable, we look up its value in the current environment.][当到达一个变量时，我们在当前环境中查找它的值。]

#bi[This strategy can be modeled by regarding the environment as a kind of explicit substitution—i.e., by moving the mechanism of substitution from the meta-language into the object language, making it a part of the syntax of the terms manipulated by the evaluator, rather than an external operation on terms.][可以把环境看作一种显式替换，从而对这一策略建模——也就是说，把替换机制从元语言移入对象语言，使它成为求值器所操作的项之语法的一部分，而不是项上的一种外部操作。]

#bi[Explicit substitutions were first studied by Abadi, Cardelli, Curien, and Lévy (1991a) and have since become an active research area.][显式替换最早由 Abadi、Cardelli、Curien 与 Lévy（1991a）研究，此后一直是一个活跃的研究领域。]

#epigraph[Just because you’ve implemented something doesn’t mean you understand it. — Brian Cantwell Smith][仅仅因为你实现了某个东西，并不意味着你理解了它。—— Brian Cantwell Smith]
