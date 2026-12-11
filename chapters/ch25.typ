#import "../template.typ": *

#chapter("25", [An ML Implementation of System F], [System F 的 ML 实现])

#bi[We now extend our implementation of $lambda_arrow$ from Chapter 10 to include the universal and existential types from Chapters 23 and 24.][现在我们把第 10 章对 $lambda_arrow$ 的实现加以扩展，纳入第 23 章与第 24 章的全称类型与存在类型。]

#bi[Since the rules defining this system are syntax directed (like $lambda_arrow$ itself, but unlike calculi with subtyping or equi-recursive types), its OCaml realization is quite straightforward.][由于定义这个系统的规则是语法导向的（与 $lambda_arrow$ 本身一样，而与带子类型化或等价递归类型的演算不同），它的 OCaml 实现相当直接。]

#bi[The most interesting extension to the implementation of $lambda_arrow$ is a representation for types that may include variable bindings (in quantifiers).][对 $lambda_arrow$ 实现来说，最有意思的扩展是类型的一种表示，它要能包含（量词中的）变量绑定。]

#bi[For these, we use the technique of de Bruijn indices introduced in Chapter 6.][为此，我们采用第 6 章引入的 de Bruijn 索引技术。]

#sec("25.1", [Nameless Representation of Types], [类型的无名表示])

#bi[We begin by extending the syntax of types with type variables and universal and existential quantifiers.][我们从扩展类型的语法开始，加入类型变量以及全称量词与存在量词。]

#code("type ty =\n  TyVar of int * int\n  | TyArr of ty * ty\n  | TyAll of string * ty\n  | TySome of string * ty")

#bi[The conventions here are exactly the same as for the representation of terms in §7.1.][这里的约定与 §7.1 中项的表示完全相同。]

#bi[Type variables consist of two integers: the first specifies the distance to the variable’s binder, while the second, as a consistency check, specifies the expected total size of the context.][类型变量由两个整数构成：第一个指明到该变量绑定器的距离，第二个作为一致性检查，指明类型上下文应有的总长度。]

#bi[Quantifiers are annotated with a string name for the variable they bind, as a hint for the printing functions.][量词带有一个字符串名字的标注，表示它们所绑定的变量，作为打印函数的提示。]

#bi[We next extend contexts to carry bindings for type variables in addition to term variables, by adding a new constructor to the binding type:][接下来，我们扩展类型上下文，使它在项变量之外还能携带类型变量的绑定——在绑定类型中新增一个构造子：]

#code("type binding =\n  NameBind\n  | VarBind of ty\n  | TyVarBind")

#bi[As in our earlier implementations, the `NameBind` binder is used only by the parsing and printing functions.][与先前的实现一样，`NameBind` 绑定只供语法分析与打印函数使用。]

#bi[The `VarBind` constructor carries a type, as before.][`VarBind` 构造子像以前一样携带一个类型。]

#bi[The new `TyVarBind` constructor carries no additional data value, since (unlike term variables) type variables in this system are not annotated with any additional assumptions.][新的 `TyVarBind` 构造子不携带任何额外的数据值，因为（与项变量不同）这个系统中的类型变量不带任何额外假设的标注。]

#bi[In a system with bounded quantification (Chapter 26) or higher kinds (Chapter 29), we would add an appropriate annotation to each `TyVarBind`.][在带上有界量化（第 26 章）或高阶种类（第 29 章）的系统中，我们会给每个 `TyVarBind` 加上适当的标注。]

#sec("25.2", [Type Shifting and Substitution], [类型移位与替换])

#bi[Since types now contain variables, we need to define functions for shifting and substitution of types.][由于类型现在包含变量，我们需要为类型定义移位与替换函数。]

#bi[#text(weight: "bold")[Exercise 25.2.1 [«]]: Using the term-shifting function in Definition 6.2.1 (page 79) as a model, write down a mathematical definition of an analogous function that shifts the variables in types. #h(1fr) □][#text(weight: "bold")[练习 25.2.1 [«]]：以定义 6.2.1（第 79 页）中的项移位函数为范本，写出一个类似函数的数学定义，该函数对类型中的变量作移位。#h(1fr) □]

#bi[In §7.2, we showed shifting and substitution for terms as two separate functions, but remarked that the implementation available from the book’s web site actually uses a generic “mapping” function to perform both tasks.][在 §7.2 中，我们把项的移位与替换展示为两个独立的函数，但提到本书网站提供的实现实际上用一个通用的「映射」函数来完成这两项任务。]

#bi[A similar mapping function can be used to define shifting and substitution for types.][类似的映射函数可用来定义类型的移位与替换。]

#bi[Let us look, now, at these mapping functions.][现在我们就来看看这些映射函数。]

#bi[The basic observation is that shifting and substitution have exactly the same behavior on all constructors except variables.][基本的观察是：除变量之外，移位与替换在所有构造子上的行为完全相同。]

#bi[If we abstract out their behavior on variables, then they become identical.][如果把它们在变量上的行为抽象出去，两者就变得一样了。]

#bi[For example, here is the specialized shifting function for types that we get by mechanically transcribing the solution to Exercise 25.2.1 into OCaml:][例如，下面是把练习 25.2.1 的解答机械转写成 OCaml 后得到的、针对类型的专用移位函数：]

#code("let typeShiftAbove d c tyT =\n  let rec walk c tyT = match tyT with\n      TyVar(x,n) → if x>=c then TyVar(x+d,n+d) else TyVar(x,n+d)\n    | TyArr(tyT1,tyT2) → TyArr(walk c tyT1,walk c tyT2)\n    | TyAll(tyX,tyT2) → TyAll(tyX,walk (c+1) tyT2)\n    | TySome(tyX,tyT2) → TySome(tyX,walk (c+1) tyT2)\n  in walk c tyT")

#bi[The arguments to this function include an amount $d$ by which free variables should be shifted, a cutoff $c$ below which we should not shift (to avoid shifting variables bound by quantifiers within the type), and a type `tyT` to be shifted.][这个函数的参数包括：自由变量应当移位的量 $d$，一个截断参数 $c$——低于它的变量我们不作移位（以免移动类型内部由量词绑定的变量）——以及要移位的类型 `tyT`。]

#bi[Now, if we abstract out the `TyVar` clause from `typeShiftAbove` into a new argument `onvar` and drop the argument $d$, which was only mentioned in the `TyVar` clause, we obtain a generic mapping function][现在，如果把 `typeShiftAbove` 中的 `TyVar` 子句抽象成一个新参数 `onvar`，并去掉只在 `TyVar` 子句中提到的参数 $d$，我们就得到一个通用映射函数]

#code("let tymap onvar c tyT =\n  let rec walk c tyT = match tyT with\n      TyArr(tyT1,tyT2) → TyArr(walk c tyT1,walk c tyT2)\n    | TyVar(x,n) → onvar c x n\n    | TyAll(tyX,tyT2) → TyAll(tyX,walk (c+1) tyT2)\n    | TySome(tyX,tyT2) → TySome(tyX,walk (c+1) tyT2)\n  in walk c tyT")

#bi[from which we can recover the shifting function by supplying the `TyVar` clause (as a function abstracted on $c$, $x$, and $n$) as a parameter:][由此，只要把 `TyVar` 子句（作为对 $c$、$x$ 与 $n$ 抽象出的函数）作为参数传入，就能重新得到移位函数：]

#code("let typeShiftAbove d c tyT =\n  tymap\n    (fun c x n → if x>=c then TyVar(x+d,n+d) else TyVar(x,n+d))\n    c tyT")

#bi[It is also convenient to define a specialized version of `typeShiftAbove`, to be used when the initial cut-off is 0:][定义一个 `typeShiftAbove` 的专用版本也很方便，用于初始截断参数为 0 的情形：]

#code("let typeShift d tyT = typeShiftAbove d 0 tyT")

#bi[We can also instantiate `tymap` to implement the operation of substituting a type `tyS` for the type variable numbered $j$ in a type `tyT`:][我们还可以实例化 `tymap`，实现用类型 `tyS` 替换类型 `tyT` 中编号为 $j$ 的类型变量这一操作：]

#code("let typeSubst tyS j tyT =\n  tymap\n    (fun j x n → if x=j then (typeShift j tyS) else (TyVar(x,n)))\n    j tyT")

#bi[When we use type substitution during typechecking and evaluation, we will always be substituting for the 0th (outermost) variable, and we will want to shift the result so that that variable disappears.][在类型检查与求值中使用类型替换时，我们总是替换第 0 个（最外层的）变量，并且希望把结果移位，使该变量消失。]

#bi[The helper function `typeSubstTop` does this for us.][辅助函数 `typeSubstTop` 为我们完成这件事。]

#code("let typeSubstTop tyS tyT =\n  typeShift (-1) (typeSubst (typeShift 1 tyS) 0 tyT)")

#sec("25.3", [Terms], [项])

#bi[At the level of terms, the work to be done is similar.][在项的层面上，要做的工作类似。]

#bi[We begin by extending the term datatype from Chapter 10 with the introduction and elimination forms for universal and existential types.][我们先扩展第 10 章的项数据类型，加入全称类型与存在类型的引入形式与消去形式。]

#code("type term =\n  TmVar of info * int * int\n  | TmAbs of info * string * ty * term\n  | TmApp of info * term * term\n  | TmTAbs of info * string * term\n  | TmTApp of info * term * ty\n  | TmPack of info * ty * term * ty\n  | TmUnpack of info * string * string * term * term")

#bi[The definitions of shifting and substitution for terms are similar to those in Chapter 10.][项的移位与替换定义与第 10 章类似。]

#bi[However, let us write them here in terms of a common generic mapping function, as we did for types in the previous section.][不过，这里我们像上一节处理类型那样，用一个通用的映射函数来写它们。]

#bi[The mapping function looks like this:][这个映射函数如下：]

#code("let tmmap onvar ontype c t =\n  let rec walk c t = match t with\n      TmVar(fi,x,n) → onvar fi c x n\n    | TmAbs(fi,x,tyT1,t2) → TmAbs(fi,x,ontype c tyT1,walk (c+1) t2)\n    | TmApp(fi,t1,t2) → TmApp(fi,walk c t1,walk c t2)\n    | TmTAbs(fi,tyX,t2) → TmTAbs(fi,tyX,walk (c+1) t2)\n    | TmTApp(fi,t1,tyT2) → TmTApp(fi,walk c t1,ontype c tyT2)\n    | TmPack(fi,tyT1,t2,tyT3) →\n        TmPack(fi,ontype c tyT1,walk c t2,ontype c tyT3)\n    | TmUnpack(fi,tyX,x,t1,t2) →\n        TmUnpack(fi,tyX,x,walk c t1,walk (c+2) t2)\n  in walk c t")

#bi[Note that `tmmap` takes four arguments—one more than `tymap`.][注意 `tmmap` 接受四个参数——比 `tymap` 多一个。]

#bi[To see why, notice that terms may contain two different types of variables: term variables as well as type variables embedded in type annotations in terms.][要看清原因，注意项中可能含有两类不同的变量：项变量，以及嵌在项的类型标注中的类型变量。]

#bi[So during shifting, for example, there are two kinds of “leaves” where we may need to do some real work: term variables and types.][因此，例如在移位过程中，有两类「叶子」可能需要真正做点工作：项变量与类型。]

#bi[The `ontype` parameter tells the term mapper what to do when processing a term constructor containing a type annotation, as in the `TmAbs` case.][`ontype` 参数告诉项映射器：在处理含有类型标注的项构造子时该做什么，如 `TmAbs` 情形那样。]

#bi[If we were dealing with a larger language, there would be several more such cases.][如果我们处理的是更大的语言，这样的情形还会多出好几个。]

#bi[Term shifting can be defined by giving `tmmap` appropriate arguments.][项移位可以通过给 `tmmap` 传入适当的参数来定义。]

#code("let termShiftAbove d c t =\n  tmmap\n    (fun fi c x n → if x>=c then TmVar(fi,x+d,n+d)\n                    else TmVar(fi,x,n+d))\n    (typeShiftAbove d)\n    c t\nlet termShift d t = termShiftAbove d 0 t")

#bi[On term variables, we check the cutoff and construct a new variable, just as we did in `typeShiftAbove`.][对项变量，我们检查截断参数并构造一个新变量，正如在 `typeShiftAbove` 中所做的那样。]

#bi[For types, we call the type shifting function defined in the previous section.][对类型，我们调用上一节定义的移位函数。]

#bi[The function for substituting one term into another is similar.][把一个项替换到另一个项中的函数也类似。]

#code("let termSubst j s t =\n  tmmap\n    (fun fi j x n → if x=j then termShift j s else TmVar(fi,x,n))\n    (fun j tyT → tyT)\n    j t")

#bi[Note that type annotations are not changed by `termSubst` (types cannot contain term variables, so a term substitution will never affect them).][注意 `termSubst` 不会改变类型标注（类型不可能包含项变量，因此项替换永远不会影响它们）。]

#bi[We also need a function for substituting a type into a term—used, for example, in the evaluation rule for type applications:][我们还需要一个把类型替换到项中的函数——例如，用于类型应用的求值规则：]

#align(center)[$(lambda X . t_(12)) [T_2] -> [X |-> T_2] t_(12)$]

#bi[This one can also be defined using the term mapper:][这个函数也可以用项映射器来定义：]

#code("let rec tytermSubst tyS j t =\n  tmmap\n    (fun fi c x n → TmVar(fi,x,n))\n    (fun j tyT → typeSubst tyS j tyT)\n    j t")

#bi[This time, the function that we pass to `tmmap` for dealing with term variables is the identity (it just reconstructs the original term variable); when we reach a type annotation, we perform a type-level substitution on it.][这一次，我们传给 `tmmap` 处理项变量的函数是恒等函数（它只是重建原来的项变量）；当遇到类型标注时，我们对其作类型层面的替换。]

#bi[Finally, as we did for types, we define convenience functions packaging the basic substitution functions for use by `eval` and `typeof`.][最后，像对类型那样，我们定义一些便利函数，把基本替换函数打包，供 `eval` 与 `typeof` 使用。]

#code("let termSubstTop s t =\n  termShift (-1) (termSubst 0 (termShift 1 s) t)\nlet tytermSubstTop tyS t =\n  termShift (-1) (tytermSubst (typeShift 1 tyS) 0 t)")

#sec("25.4", [Evaluation], [求值])

#bi[The extensions to the `eval` function are straightforward transcriptions of the evaluation rules introduced in Figures 23-1 and 24-1.][对 `eval` 函数的扩展，是图 23-1 与图 24-1 所引入求值规则的直接转写。]

#bi[The hard work is done by the substitution functions defined in the previous section.][繁重的工作由上一节定义的替换函数完成。]

#code("let rec eval1 ctx t = match t with\n    ...\n  | TmTApp(fi,TmTAbs(_,x,t11),tyT2) →\n      tytermSubstTop tyT2 t11\n  | TmTApp(fi,t1,tyT2) →\n      let t1’ = eval1 ctx t1 in\n      TmTApp(fi, t1’, tyT2)\n  | TmUnpack(fi,_,_,TmPack(_,tyT11,v12,_),t2) when isval ctx v12 →\n      tytermSubstTop tyT11 (termSubstTop (termShift 1 v12) t2)\n  | TmUnpack(fi,tyX,x,t1,t2) →\n      let t1’ = eval1 ctx t1 in\n      TmUnpack(fi,tyX,x,t1’,t2)\n  | TmPack(fi,tyT1,t2,tyT3) →\n      let t2’ = eval1 ctx t2 in\n      TmPack(fi,tyT1,t2’,tyT3)\n  | ...")

#bi[#text(weight: "bold")[Exercise 25.4.1 [«]]: Why is the `termShift` needed in the first `TmUnpack` case? #h(1fr) □][#text(weight: "bold")[练习 25.4.1 [«]]：为什么第一个 `TmUnpack` 情形中需要 `termShift`？#h(1fr) □]

#pagebreak(weak: true)

#sec("25.5", [Typing], [定型])

#bi[The new clauses of the `typeof` function also follow directly from the typing rules for type abstraction and application and for packing and opening existentials.][`typeof` 函数的新子句也直接来自类型抽象与类型应用、以及存在类型的打包与打开的定型规则。]

#bi[We show the full definition of `typeof`, so that the new `TmTAbs` and `TmTApp` clauses may be compared with the old clauses for ordinary abstraction and application.][我们给出 `typeof` 的完整定义，以便把新的 `TmTAbs` 与 `TmTApp` 子句同普通抽象与应用的旧子句相比较。]

#code("let rec typeof ctx t =\n  match t with\n    TmVar(fi,i,_) → getTypeFromContext fi ctx i\n  | TmAbs(fi,x,tyT1,t2) →\n      let ctx’ = addbinding ctx x (VarBind(tyT1)) in\n      let tyT2 = typeof ctx’ t2 in\n      TyArr(tyT1, typeShift (-1) tyT2)\n  | TmApp(fi,t1,t2) →\n      let tyT1 = typeof ctx t1 in\n      let tyT2 = typeof ctx t2 in\n      (match tyT1 with\n        TyArr(tyT11,tyT12) →\n          if (=) tyT2 tyT11 then tyT12\n          else error fi \"parameter type mismatch\"\n        | _ → error fi \"arrow type expected\")\n  | TmTAbs(fi,tyX,t2) →\n      let ctx = addbinding ctx tyX TyVarBind in\n      let tyT2 = typeof ctx t2 in\n      TyAll(tyX,tyT2)\n  | TmTApp(fi,t1,tyT2) →\n      let tyT1 = typeof ctx t1 in\n      (match tyT1 with\n        TyAll(_,tyT12) → typeSubstTop tyT2 tyT12\n        | _ → error fi \"universal type expected\")\n  | TmPack(fi,tyT1,t2,tyT) →\n      (match tyT with\n        TySome(tyY,tyT2) →\n          let tyU = typeof ctx t2 in\n          let tyU’ = typeSubstTop tyT1 tyT2 in\n          if (=) tyU tyU’ then tyT\n          else error fi \"doesn’t match declared type\"\n        | _ → error fi \"existential type expected\")\n  | TmUnpack(fi,tyX,x,t1,t2) →\n      let tyT1 = typeof ctx t1 in\n      (match tyT1 with\n        TySome(tyY,tyT11) →\n          let ctx’ = addbinding ctx tyX TyVarBind in\n          let ctx” = addbinding ctx’ x (VarBind tyT11) in\n          let tyT2 = typeof ctx” t2 in\n          typeShift (-2) tyT2\n        | _ → error fi \"existential type expected\")")

#bi[The most interesting new clause is the one for `TmUnpack`.][最有意思的新子句是 `TmUnpack` 的子句。]

#bi[It involves the following steps.][它包含以下步骤。]

#bi[(1) We check the subexpression $t_1$ and ensure that it has an existential type ${exists X . T_(11)}$. (2) We extend the context $Gamma$ with a type-variable binding $X$ and a term-variable binding $x : T_(11)$, and check that $t_2$ has some type $T_2$. (3) We shift the indices of free variables in $T_2$ down by two, so that it makes sense with respect to the original $Gamma$. (4) We return the resulting type as the type of the whole `let...in...` expression.][（1）检查子表达式 $t_1$，确保它具有存在类型 ${exists X . T_(11)}$。（2）用类型变量绑定 $X$ 与项变量绑定 $x : T_(11)$ 扩展类型上下文 $Gamma$，并检查 $t_2$ 具有某个类型 $T_2$。（3）把 $T_2$ 中自由变量的索引向下移两位，使它相对于原来的 $Gamma$ 有意义。（4）把所得类型作为整个 `let...in...` 表达式的类型返回。]

#bi[Clearly, if $X$ occurs free in $T_2$, then the shift in step (3) will yield a nonsensical type containing free variables with negative indices; typechecking must fail at this point.][显然，若 $X$ 在 $T_2$ 中自由出现，第（3）步的移位将产生一个含有负索引自由变量的无意义类型；此时类型检查必须失败。]

#bi[We can ensure this by redefining `typeShiftAbove` so that it notices when it is about to construct a type variable with a negative index and signals an error instead of returning nonsense.][我们可以通过重新定义 `typeShiftAbove` 来保证这一点：让它察觉自己即将构造一个带负索引的类型变量，并报错，而不是返回无意义的结果。]

#code("let typeShiftAbove d c tyT =\n  tymap\n    (fun c x n → if x>=c then\n        if x+d<0 then err \"Scoping error!\"\n        else TyVar(x+d,n+d)\n      else TyVar(x,n+d))\n    c tyT")

#bi[This check will report a scoping error whenever the type that we calculate for the body $t_2$ of an existential elimination expression `let {X,x}=t1 in t2` contains the bound type variable $X$.][只要我们对存在类型消去表达式 `let {X,x}=t1 in t2` 的主体 $t_2$ 计算出的类型含有被绑定的类型变量 $X$，这个检查就会报告作用域错误。]

#code("let {X,x}=({*Nat,0} as {∃X,X}) in x;\n▶ Error: Scoping error!")
