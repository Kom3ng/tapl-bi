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

#chapter("17", [An ML Implementation of Subtyping], [子类型化的 ML 实现])

#bi[This chapter extends the OCaml implementation of the simply typed lambda-calculus developed in Chapter 10 with the extra mechanisms needed to support subtyping—in particular, a function for checking the subtype relation.][本章在第 10 章所开发的简单类型 lambda 演算的 OCaml 实现基础上，加入支持子类型化所需的额外机制——特别是一个用于检查子类型关系的函数。]

#sec("17.1", [Syntax], [语法])

#bi[The datatype definitions for types and terms follow the abstract syntax in Figures 15-1 and 15-3.][类型与项的数据类型定义沿用图 15-1 与图 15-3 中的抽象语法。]

#code((
  "type ty =",
  "  TyRecord of (string * ty) list",
  "  | TyTop",
  "  | TyArr of ty * ty",
  "type term =",
  "  TmRecord of info * (string * term) list",
  "  | TmProj of info * term * string",
  "  | TmVar of info * int * int",
  "  | TmAbs of info * string * ty * term",
  "  | TmApp of info * term * term",
))

#bi[The new constructors, compared with the pure simply typed lambda-calculus, are the type TyTop, the type constructor TyRecord, and the term constructors TmRecord and TmProj.][与纯粹的简单类型 lambda 演算相比，新增的构造子是类型 `TyTop`、类型构造子 `TyRecord`，以及项构造子 `TmRecord` 与 `TmProj`。]

#bi[We represent records and their types in the simplest possible way, as a list of field names and associated terms or types.][我们以尽可能简单的方式表示记录及其类型：一个由字段名与相关联的项或类型组成的列表。]

#sec("17.2", [Subtyping], [子类型化])

#bi[The pseudocode presentation of the algorithmic subtype relation on page 212 can be translated directly into OCaml as follows.][第 212 页给出的算法式子类型关系的伪代码表述，可以直接翻译为如下的 OCaml 代码。]

#code((
  "let rec subtype tyS tyT =",
  "  (=) tyS tyT ||",
  "  match (tyS,tyT) with",
  "    (TyRecord(fS), TyRecord(fT)) →",
  "      List.for_all",
  "        (fun (li,tyTi) →",
  "           try let tySi = List.assoc li fS in",
  "           subtype tySi tyTi",
  "           with Not_found → false)",
  "        fT",
  "  | (_,TyTop) →",
  "      true",
  "  | (TyArr(tyS1,tyS2),TyArr(tyT1,tyT2)) →",
  "      (subtype tyT1 tyS1) && (subtype tyS2 tyT2)",
  "  | (_,_) →",
  "      false",
))

#p2[We have made one slight change to the algorithm from the pseudocode presentation, adding a reflexivity check at the beginning.][我们对伪代码表述中的算法作了一处小改动：在开头增加一次自反性检查。]

#bi[(The (=) operator is ordinary equality; it is written in prefix position here because, in some of the other subtyping implementations, it is replaced by a call to a different comparison function.][（`(=)` 运算符就是普通的相等；这里把它写在前缀位置，是因为在另外一些子类型化实现中，它会被替换为对另一个比较函数的调用。]

#bi[The || operator is a short-circuiting boolean or: if the first branch yields true, the second is never evaluated.)][`||` 运算符是短路的布尔「或」：若第一个分支得到 true，则第二个分支根本不会被求值。）]

#bi[Strictly speaking, this check is not needed.][严格说来，这一检查并不需要。]

#bi[However, it is actually an important optimization in real compilers.][然而在实际编译器中，它其实是一项重要的优化。]

#bi[In the majority of real-world programs, subtyping is used quite rarely—that is, most times when the subtype checker is called, the two types being compared are actually equal.][在大多数实际程序中，子类型化用得相当少——也就是说，多数情况下调用子类型检查器时，被比较的两个类型实际上是相等的。]

#bi[Moreover, if types are represented so that structurally isomorphic types are guaranteed to have physically identical representations—for example, using hash consing (Goto, 1974; Appel and Gonçalves, 1993) when constructing types—then this check is just one instruction.][此外，若类型的表示方式保证结构同构的类型具有物理上相同的表示——例如在构造类型时使用哈希共享（hash consing，Goto, 1974；Appel and Gonçalves, 1993）——那么这个检查就只是一条指令。]

#p2[The subtyping rule for records naturally involves a certain amount of fussing around with lists.][记录的子类型化规则自然会牵扯到一些在列表上反复折腾的操作。]

#bi[List.for_all applies a predicate (its first argument) to every member of a list and returns true iff all these applications return true.][`List.for_all` 把一个谓词（它的第一个参数）应用于列表的每个成员，当且仅当所有这些应用都返回 true 时才返回 true。]

#bi[List.assoc li fS looks up the label li in the list of fields fS and returns the associated field type tySi; if li is not among the labels in fS, it raises Not_found, which we catch and convert into a false response.][`List.assoc li fS` 在字段列表 `fS` 中查找标签 `li`，并返回与之关联的字段类型 `tySi`；若 `li` 不在 `fS` 的标签之中，它便抛出 `Not_found`，我们捕获该异常并把它转换为 false 应答。]

#sec("17.3", [Typing], [定型])

#bi[The typechecking function is a straightforward extension of the typeof function from earlier implementations.][类型检查函数是对早先实现中 `typeof` 函数的直接扩展。]

#bi[The main change is the application clause, where we perform a subtype check between the argument type and the type expected by the function.][主要改动在应用子句：我们在参数类型与函数所期望的类型之间做一次子类型检查。]

#bi[We also add two new clauses for record construction and projection.][我们还为记录的构造与投影新增了两个子句。]

#code((
  "let rec typeof ctx t =",
  "  match t with",
  "    TmRecord(fi, fields) →",
  "      let fieldtys =",
  "        List.map (fun (li,ti) → (li, typeof ctx ti)) fields in",
  "      TyRecord(fieldtys)",
  "  | TmProj(fi, t1, l) →",
  "      (match (typeof ctx t1) with",
  "         TyRecord(fieldtys) →",
  "           (try List.assoc l fieldtys",
  "            with Not_found → error fi (\"label \"^l^\" not found\"))",
  "       | _ → error fi \"Expected record type\")",
  "  | TmVar(fi,i,_) → getTypeFromContext fi ctx i",
  "  | TmAbs(fi,x,tyT1,t2) →",
  "      let ctx’ = addbinding ctx x (VarBind(tyT1)) in",
  "      let tyT2 = typeof ctx’ t2 in",
  "      TyArr(tyT1, tyT2)",
  "  | TmApp(fi,t1,t2) →",
  "      let tyT1 = typeof ctx t1 in",
  "      let tyT2 = typeof ctx t2 in",
  "      (match tyT1 with",
  "         TyArr(tyT11,tyT12) →",
  "           if subtype tyT2 tyT11 then tyT12",
  "           else error fi \"parameter type mismatch\"",
  "       | _ → error fi \"arrow type expected\")",
))

#p2[The record clauses introduce a few features of OCaml that we have not seen before.][记录相关的子句引入了几个我们此前未曾见过的 OCaml 特性。]

#bi[In the TmRecord clause, we calculate the list of field names and types fieldtys from the list of names and terms fields by using List.map to apply the function][在 `TmRecord` 子句中，我们由「名字与项」构成的列表 `fields` 出发，用 `List.map` 把函数]

#code((
  "fun (li,ti) → (li, typeof ctx ti)",
))

#bi[to each name/term pair in turn.][依次应用于每个「名字/项」对，从而计算出「字段名与类型」构成的列表 `fieldtys`。]

#bi[In the TmProj clause, we use List.assoc again to look up the type of the selected field; if it raises Not_found, we raise our own error message (^ is string concatenation).][在 `TmProj` 子句中，我们再次用 `List.assoc` 查找被选中字段的类型；若它抛出 `Not_found`，我们就抛出自己的错误消息（`^` 是字符串连接）。]

#bi[#text(weight: "bold")[Exercise 17.3.1 [«««]]: §16.3 showed how adding booleans and conditionals to a language with subtyping required extra support functions for calculating the least upper bounds of a given pair of types.][#text(weight: "bold")[练习 17.3.1 [«««]]：§16.3 说明了在带子类型化的语言中加入布尔值与条件表达式为何需要额外的支撑函数，以计算给定一对类型的最小上界。]

#bi[The proof of Proposition 16.3.2 (see page 522) gave mathematical descriptions of the necessary algorithms.][命题 16.3.2 的证明（见第 522 页）给出了这些必要算法的数学描述。]

#p2[The joinexercise typechecker is an incomplete implementation of the simply typed lambda-calculus with subtyping, records, and conditionals: basic parsing and printing functions are provided, but the clause for TmIf is missing from the typeof function, as is the join function on which it depends.][joinexercise 类型检查器是带子类型化、记录与条件表达式的简单类型 lambda 演算的一个不完整实现：基本的语法分析与打印函数已经提供，但 `typeof` 函数中缺少处理 `TmIf` 的子句，它所依赖的 `join` 函数也同样缺失。]

#bi[Add booleans and conditionals (and joins and meets) to this implementation. #h(1fr) □][请为这个实现补上布尔值与条件表达式（以及 join 与 meet）。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 17.3.2 [««]]: Add a minimal Bot type to the rcdsub implementation, following the description in §16.4. #h(1fr) □][#text(weight: "bold")[练习 17.3.2 [««]]：按照 §16.4 的描述，为 rcdsub 实现加入一个最小的 `Bot` 类型。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 17.3.3 [««« 3]]: If the subtype check in the application rule fails, the error message that our typechecker prints may not be very helpful to the user.][#text(weight: "bold")[练习 17.3.3 [««« 3]]：如果应用规则中的子类型检查失败，我们的类型检查器所打印的错误消息对用户可能帮助不大。]

#bi[We can improve it by including the expected parameter type and the actual argument type in the error message, but even this may be hard to understand.][我们可以把期望的参数类型与实际参数类型都写进错误消息，以此改进它，但即便如此，消息也可能难以理解。]

#bi[For example, if the expected type is][例如，若期望的类型是]

#code((
  "{x:{},y:{},z:{},a:{},b:{},c:{},d:{},e:{},f:{},g:{}}",
))

#bi[and the actual type is][而实际的类型是]

#code((
  "{y:{},z:{},f:{},a:{},x:{},i:{},b:{},e:{},g:{},c:{},h:{}}",
))

#bi[it is not immediately obvious that what’s missing from the second type is a d field.][就不容易一眼看出第二个类型缺少的是一个 `d` 字段。]

#bi[Error reporting can be greatly improved by changing the subtype function so that, instead of returning true or false, it either returns a trivial value (the unit value ()) or else raises an exception.][只要修改 `subtype` 函数，使它不再返回 true 或 false，而是要么返回一个平凡的值（单位值 `()`），要么抛出异常，错误报告就能大为改善。]

#bi[Since the exception is raised at the point in the types where something actually failed to match, it can be more precise about what the problem was.][由于异常是在类型中真正发生匹配失败的那个位置抛出的，它能更精确地指出问题所在。]

#bi[Notice that this change doesn’t affect the “end-to-end” behavior of the checker: if the subtype checker returns false, the typechecker is always going to raise an exception (by calling error) anyway at that point.][请注意，这一改动不会影响检查器的「端到端」行为：若子类型检查器返回 false，类型检查器在该处反正总会（通过调用 `error`）抛出异常。]

#bi[Reimplement the typeof and subtype functions to make all of the error messages as informative as possible. #h(1fr) □][重新实现 `typeof` 与 `subtype` 函数，使所有错误消息都尽可能富有信息。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 17.3.4 [««« 3]]: In §15.6 we defined a coercion semantics for a language with records and subtyping using a translation from typing and subtyping derivations into terms of the pure simply typed lambda-calculus.][#text(weight: "bold")[练习 17.3.4 [««« 3]]：在 §15.6 中，我们为由记录与子类型化构成的语言定义了一种强制转换语义：把定型推导与子类型化推导翻译为纯简单类型 lambda 演算中的项。]

#bi[Implement these transformations by modifying the subtype function presented above so that it constructs and returns a coercion function (represented as a term), and similarly modifying the typeof function so that it returns both a type and a translated term.][请实现这些变换：修改上面给出的 `subtype` 函数，使它构造并返回一个强制转换函数（用项表示）；同样地修改 `typeof` 函数，使它同时返回一个类型与一个翻译后的项。]

#bi[The translated term (rather than the original input term) should then be evaluated, and the result printed as usual. #h(1fr) □][随后应当对翻译后的项（而非原来的输入项）求值，并照常打印结果。#h(1fr) □]
