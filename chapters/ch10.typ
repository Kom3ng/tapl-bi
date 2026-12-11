#import "../template.typ": *

// Typst 0.13 把 leading 从 text 移到了 par；模板 #code 仍向 text 传入 leading，
// 这里提供一个版式完全相同的本地替代，保证本章可独立编译（template.typ 未改动）。
#let code(lines) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em),
  text(font: mono-font, size: 8.2pt, {
    set par(leading: 0.5em)
    lines.map(l => l).join(linebreak())
  }),
)

#chapter("10", [An ML Implementation of Simple Types], [简单类型的 ML 实现])

#bi[The concrete realization of $lambda_arrow$ as an ML program follows the same lines as our implementation of the untyped lambda-calculus in Chapter 7.][把 $lambda_arrow$ 具体实现为 ML 程序，其做法与我们第 7 章对无类型 lambda 演算的实现相同。]

#bi[The main addition is a function `typeof` for calculating the type of a given term in a given context.][主要的增补是一个函数 `typeof`，用来计算给定项在给定类型上下文中的类型。]

#bi[Before we get to it, though, we need a little low-level machinery for manipulating contexts.][不过在着手它之前，我们还需要一点操作类型上下文的底层机制。]

#sec("10.1", [Contexts], [类型上下文])

#bi[Recall from Chapter 7 (p. 85) that a context is just a list of pairs of variable names and bindings:][回忆第 7 章（第 85 页）：类型上下文不过是一个由变量名与绑定构成的序对列表：]

#code((
  "type context = (string * binding) list",
))

#bi[In Chapter 7, we used contexts just for converting between named and nameless forms of terms during parsing and printing.][在第 7 章中，我们使用类型上下文只是为了在语法分析与打印时，在项的具名形式与无名形式之间作转换。]

#bi[For this, we needed to know just the names of the variables; the binding type was defined as a trivial one-constructor datatype carrying no information at all:][为此，我们只需要知道变量的名字；绑定类型被定义为一个平凡的、只有一个构造子且完全不携带信息的数据类型：]

#code((
  "type binding = NameBind",
))

#bi[To implement the typechecker, we will need to use the context to carry typing assumptions about variables.][要实现类型检查器，我们需要让类型上下文携带关于变量的定型假设。]

#bi[We support this by adding a new constructor called `VarBind` to the binding type:][为此，我们在绑定类型中新增一个名为 `VarBind` 的构造子：]

#code((
  "type binding =",
  "  NameBind",
  "  | VarBind of ty",
))

#bi[Each `VarBind` constructor carries a typing assumption for the corresponding variable.][每个 `VarBind` 构造子携带相应变量的一个定型假设。]

#bi[We keep the old `NameBind` constructor in addition to `VarBind`, for the convenience of the printing and parsing functions, which don't care about typing assumptions.][除了 `VarBind` 之外，我们保留了原来的 `NameBind` 构造子，以便打印与语法分析函数使用——它们并不关心定型假设。]

#bi[(A different implementation strategy would be to define two completely different context types—one for parsing and printing and another for typechecking.)][（另一种实现策略是定义两种完全不同的上下文类型——一种用于语法分析与打印，另一种用于类型检查。）]

#p2[The `typeof` function uses a function `addbinding` to extend a context `ctx` with a new variable binding `(x,bind)`; since contexts are represented as lists, `addbinding` is essentially just cons:][`typeof` 函数使用函数 `addbinding`，把一个新变量绑定 `(x,bind)` 加入类型上下文 `ctx`；由于类型上下文表示为列表，`addbinding` 本质上就是 cons：]

#code((
  "let addbinding ctx x bind = (x,bind)::ctx",
))

#bi[Conversely, we use the function `getTypeFromContext` to extract the typing assumption associated with a particular variable `i` in a context `ctx` (the file information `fi` is used for printing an error message if `i` is out of range):][反过来，我们用函数 `getTypeFromContext` 取出类型上下文 `ctx` 中与特定变量 `i` 相关联的定型假设（若 `i` 超出范围，则用文件信息 `fi` 打印一条错误消息）：]

#code((
  "let getTypeFromContext fi ctx i =",
  "  match getbinding fi ctx i with",
  "    VarBind(tyT) → tyT",
  "  | _ → error fi",
  "      (\"getTypeFromContext: Wrong kind of binding for variable \"",
  "       ^ (index2name fi ctx i))",
))

#bi[The `match` provides some internal consistency checking: under normal circumstances, `getTypeFromContext` should always be called with a context where the `i`th binding is in fact a `VarBind`.][这个 `match` 提供了一定的内部一致性检查：正常情况下，调用 `getTypeFromContext` 时，类型上下文中第 `i` 个绑定应当确实是 `VarBind`。]

#bi[In later chapters, though, we will add other forms of bindings (in particular, bindings for type variables), and it is possible that `getTypeFromContext` will get called with the wrong kind of variable.][不过在后面几章中，我们会加入其他形式的绑定（特别是类型变量的绑定），那时 `getTypeFromContext` 有可能被错误种类的变量调用。]

#block(above: 0pt, below: 0pt, breakable: false)[#bi[In this case, it uses the low-level `error` function to print a message, passing it an `info` so that it can report the file position where the error occurred.][这种情况下，它用底层的 `error` 函数打印一条消息，并向其传入一个 `info`，以便报告错误发生的文件位置。]] // 防止该对照块在分页处被拆散

#code((
  "val error : info → string → ’a",
))

#bi[The result type of the `error` function is the variable type `'a`, which can be instantiated to any ML type (this makes sense because it is never going to return anyway: it prints a message and halts the program).][`error` 函数的结果类型是变量类型 `'a`，它可以实例化为任何 ML 类型（这是合理的，因为它根本不会返回：它打印一条消息并终止程序）。]

#bi[Here, we need to assume that the result of `error` is a `ty`, since that is what the other branch of the `match` returns.][在这里，我们需要假定 `error` 的结果是一个 `ty`，因为 `match` 另一分支返回的正是它。]

#p2[Note that we look up typing assumptions by index, since terms are represented internally in nameless form, with variables represented as numerical indices.][注意，我们按索引查找定型假设，因为项在内部以无名形式表示，变量用数值索引表示。]

#bi[The `getbinding` function simply looks up the `i`th binding in the given context:][`getbinding` 函数只是在给定类型上下文中查找第 `i` 个绑定：]

#code((
  "val getbinding : info → context → int → binding",
))

#bi[Its definition can be found in the `simplebool` implementation on the book's web site.][它的定义可以在本书网站上的 `simplebool` 实现中找到。]

#sec("10.2", [Terms and Types], [项与类型])

#bi[The syntax of types is transcribed directly into an ML datatype from the abstract syntax in Figures 8-1 and 9-1.][类型的语法由图 8-1 与图 9-1 中的抽象语法直接转写成 ML 数据类型。]

#code((
  "type ty =",
  "  TyBool",
  "  | TyArr of ty * ty",
))

#bi[The representation of terms is the same as we used for the untyped lambda-calculus (p. 84), just adding a type annotation to the `TmAbs` clause.][项的表示与我们在无类型 lambda 演算中使用的表示相同（第 84 页），只是给 `TmAbs` 子句加上了一个类型标注。]

#code((
  "type term =",
  "  TmTrue of info",
  "  | TmFalse of info",
  "  | TmIf of info * term * term * term",
  "  | TmVar of info * int * int",
  "  | TmAbs of info * string * ty * term",
  "  | TmApp of info * term * term",
))

#sec("10.3", [Typechecking], [类型检查])

#bi[The typechecking function `typeof` can be viewed as a direct translation of the typing rules for $lambda_arrow$ (Figures 8-1 and 9-1), or, more accurately, as a transcription of the inversion lemma (9.3.1).][类型检查函数 `typeof` 可以看作 $lambda_arrow$ 的定型规则（图 8-1 与图 9-1）的直接翻译，或者更准确地说，是反演引理（9.3.1）的转写。]

#bi[The second view is more accurate because it is the inversion lemma that tells us, for every syntactic form, exactly what conditions must hold in order for a term of this form to be well typed.][第二种看法更准确，因为正是反演引理告诉我们：对每一种语法形式，一个这种形式的项要成为良类型的，究竟必须满足哪些条件。]

#bi[The typing rules tell us that terms of certain forms are well typed under certain conditions, but by looking at an individual typing rule, we can never conclude that some term is not well typed, since it is always possible that another rule could be used to type this term.][定型规则告诉我们，某些形式的项在某些条件下是良类型的；但只看单独一条定型规则，我们永远无法断定某个项不是良类型的，因为总有可能是另一条规则被用来给这个项定型。]

#bi[(At the moment, this may appear to be a difference without a distinction, since the inversion lemma follows so directly from the typing rules. The difference becomes important, though, in later systems where proving the inversion lemma requires more work than in $lambda_arrow$.)][（目前这看起来像是一个没有实际差别的区分，因为反演引理如此直接地由定型规则推出。但在后面的系统中，证明反演引理比在 $lambda_arrow$ 中需要更多工作，那时这一区别就变得重要了。）]

#code((
  "let rec typeof ctx t =",
  "  match t with",
  "    TmTrue(fi) →",
  "      TyBool",
  "  | TmFalse(fi) →",
  "      TyBool",
  "  | TmIf(fi,t1,t2,t3) →",
  "      if (=) (typeof ctx t1) TyBool then",
  "        let tyT2 = typeof ctx t2 in",
  "        if (=) tyT2 (typeof ctx t3) then tyT2",
  "        else error fi \"arms of conditional have different types\"",
  "      else error fi \"guard of conditional not a boolean\"",
  "  | TmVar(fi,i,_) → getTypeFromContext fi ctx i",
  "  | TmAbs(fi,x,tyT1,t2) →",
  "      let ctx’ = addbinding ctx x (VarBind(tyT1)) in",
  "      let tyT2 = typeof ctx’ t2 in",
  "      TyArr(tyT1, tyT2)",
  "  | TmApp(fi,t1,t2) →",
  "      let tyT1 = typeof ctx t1 in",
  "      let tyT2 = typeof ctx t2 in",
  "      (match tyT1 with",
  "        TyArr(tyT11,tyT12) →",
  "          if (=) tyT2 tyT11 then tyT12",
  "          else error fi \"parameter type mismatch\"",
  "        | _ → error fi \"arrow type expected\")",
))

#p2[A couple of details of the OCaml language are worth mentioning here.][这里 OCaml 语言的几个细节值得一提。]

#bi[First, the OCaml equality operator `=` is written in parentheses because we are using it in prefix position, rather than its normal infix position, to facilitate comparison with later versions of `typeof` where the operation of comparing types will need to be something more refined than simple equality.][首先，OCaml 的相等运算符 `=` 写在括号中，是因为我们以前缀位置而非通常的中缀位置使用它，以便与 `typeof` 的后继版本相比较——在那些版本中，比较类型的操作将需要某种比简单相等更精细的东西。]

#bi[Second, the equality operator computes a structural equality on compound values, not a pointer equality.][其次，相等运算符计算的是复合值上的结构相等，而不是指针相等。]

#bi[That is, the expression][也就是说，表达式]

#code((
  "let t = TmApp(t1,t2) in",
  "let t’ = TmApp(t1,t2) in",
  "(=) t t’",
))

#bi[is guaranteed to yield `true`, even though the two instances of `TmApp` bound to `t` and `t′` are allocated at different times and live at different addresses in memory.][必定得到 `true`，尽管绑定到 `t` 与 `t′` 的两个 `TmApp` 实例是在不同时间分配的，位于内存中的不同地址。]
