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

#chapter("9", [Simply Typed Lambda-Calculus], [简单类型 Lambda 演算])

#bi[This chapter introduces the most elementary member of the family of typed languages that we shall be studying for the rest of the book: the simply typed lambda-calculus of Church (1940) and Curry (1958).][本章介绍我们在全书余下部分将要研究的有类型语言家族中最基本的成员：Church（1940）与 Curry（1958）的简单类型 lambda 演算。]

#sec("9.1", [Function Types], [函数类型])

#bi[In Chapter 8, we introduced a simple static type system for arithmetic expressions with two types: $"Bool"$, classifying terms whose evaluation yields a boolean, and $"Nat"$, classifying terms whose evaluation yields a number.][第 8 章为算术表达式引入了一个简单的静态类型系统，其中有两个类型：$"Bool"$ 对求值得到布尔值的项进行分类，$"Nat"$ 对求值得到数值的项进行分类。]

#bi[The “ill-typed” terms not belonging to either of these types include all the terms that reach stuck states during evaluation (e.g., $"if" 0 "then" 1 "else" 2$) as well as some terms that actually behave fine during evaluation, but for which our static classification is too conservative (like $"if" "true" "then" 0 "else" "false"$).][不属于这两个类型的「类型错误」项，既包括所有在求值过程中到达停滞状态的项（例如 $"if" 0 "then" 1 "else" 2$），也包括一些在求值时其实行为良好、只是我们的静态分类对它们过于保守的项（如 $"if" "true" "then" 0 "else" "false"$）。]

#p2[Suppose we want to construct a similar type system for a language combining booleans (for the sake of brevity, we'll ignore numbers in this chapter) with the primitives of the pure lambda-calculus.][假设我们要为一个把布尔值（为简洁起见，本章忽略数值）与纯 lambda 演算的基本构造结合起来的语言，构造一个类似的类型系统。]

#bi[That is, we want to introduce typing rules for variables, abstractions, and applications that (a) maintain type safety—i.e., satisfy the type preservation and progress theorems, 8.3.2 and 8.3.3—and (b) are not too conservative—i.e., they should assign types to most of the programs we actually care about writing.][也就是说，我们要为变量、抽象与应用引入定型规则，这些规则 (a) 保持类型安全——即满足维型性定理与可进性定理（8.3.2 与 8.3.3）——并且 (b) 不太保守——即应能为我们在实际写作中关心的大多数程序赋予类型。]

#bi[Of course, since the pure lambda-calculus is Turing complete, there is no hope of giving an exact type analysis for these primitives.][当然，由于纯 lambda 演算是图灵完备的，我们不可能为这些基本构造给出精确的类型分析。]

#bi[For example, there is no way of reliably determining whether a program like the following yields a boolean or a function without actually running the long and tricky computation and seeing whether it yields true or false.][例如，若不真正运行那段冗长而棘手的计算、看它到底得到 $"true"$ 还是 $"false"$，就无法可靠地判定下面这样的程序会得到一个布尔值还是一个函数。]

#code((
  "if <long and tricky computation> then true else (λx.x)",
))

#bi[But, in general, the long and tricky computation might even diverge, and any typechecker that tries to predict its outcome precisely will then diverge as well.][但一般而言，那段冗长而棘手的计算甚至可能发散；于是任何试图精确预测其结果的类型检查器，也会随之发散。]

#p2[To extend the type system for booleans to include functions, we clearly need to add a type classifying terms whose evaluation results in a function.][要把布尔值的类型系统扩展到包含函数，显然需要增加一个类型，对求值结果为函数的项进行分类。]

#bi[As a first approximation, let's call this type $arrow$.][作为初步近似，我们把这个类型记作 $arrow$。]

#bi[If we add a typing rule][如果我们增加这样一条定型规则：]

#rule-box(
  premises: (),
  conclusion: (([$lambda x . t : med arrow$],),),
)

#bi[giving every λ-abstraction the type →, we can classify both simple terms like λx.x and compound terms like if true then (λx.true) else (λx.λy.y) as yielding functions.][它给每个 λ-抽象都赋予类型 $arrow$；于是，像 $lambda x . x$ 这样的简单项，以及像 $"if" "true" "then" (lambda x . "true") "else" (lambda x . lambda y . y)$ 这样的复合项，都可以归类为求值得到函数的项。]

#p2[But this rough analysis is clearly too conservative: functions like λx.true and λx.λy.y are lumped together in the same type →, ignoring the fact that applying the first to true yields a boolean, while applying the second to true yields another function.][但这种粗略的分析显然过于保守：像 $lambda x . "true"$ 与 $lambda x . lambda y . y$ 这样的函数被归并到同一个类型 $arrow$ 中，忽略了这样一个事实——把前者应用于 $"true"$ 得到布尔值，而把后者应用于 $"true"$ 得到另一个函数。]

#bi[In general, in order to give a useful type to the result of an application, we need to know more about the left-hand side than just that it is a function: we need to know what type the function returns.][一般而言，要想为应用的结果赋予有用的类型，关于左侧部分，我们需要知道的就不仅仅是「它是一个函数」：我们还需要知道这个函数返回什么类型。]

#bi[Moreover, in order to be sure that the function will behave correctly when it is called, we need to keep track of what type of arguments it expects.][此外，为了确保函数在被调用时行为正确，我们还需要记录它期望什么类型的参数。]

#bi[To keep track of this information, we replace the bare type → by an infinite family of types of the form T1→T2, each classifying functions that expect arguments of type T1 and return results of type T2.][为记录这些信息，我们把裸类型 $arrow$ 替换成一个无限的类型族，形如 $T_1 -> T_2$；其中每个类型对期望 $T_1$ 类型参数、返回 $T_2$ 类型结果的函数进行分类。]

#thm("Definition", "定义", "9.1.1", "", "")

#bi[The set of simple types over the type Bool is generated by the following grammar:][以类型 $"Bool"$ 为基的简单类型集合由下面的文法生成：]

#grammar((
  ([$T$], [$"Bool"$ #h(1.1em) "type of booleans" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（布尔值的类型）] \
             $T -> T$ #h(1.1em) "type of functions" #h(0.5em) #text(font: cjk-font, size: 8.4pt)[（函数的类型）]]),
))

#p2[The type constructor → is right-associative—that is, the expression T1→T2→T3 stands for T1→(T2→T3).][类型构造器 $arrow$ 是右结合的——也就是说，表达式 $T_1 -> T_2 -> T_3$ 代表 $T_1 -> (T_2 -> T_3)$。]

#p2[For example Bool→Bool is the type of functions mapping boolean arguments to boolean results.][例如，$"Bool" -> "Bool"$ 是把布尔参数映射为布尔结果的函数类型。]

#bi[(Bool→Bool)→(Bool→Bool)—or, equivalently, (Bool→Bool)→Bool→Bool—is the type of functions that take boolean-to-boolean functions as arguments and return them as results.][$(("Bool" -> "Bool") -> ("Bool" -> "Bool"))$——或等价地，$(("Bool" -> "Bool") -> "Bool" -> "Bool")$——是把「布尔到布尔」的函数作为参数、并把它们作为结果返回的函数类型。]

#sec("9.2", [The Typing Relation], [定型关系])

#bi[In order to assign a type to an abstraction like λx.t, we need to calculate what will happen when the abstraction is applied to some argument.][为了给像 $lambda x . t$ 这样的抽象赋予类型，我们需要算出该抽象被应用到某个参数时会发生什么。]

#bi[The next question that arises is: how do we know what type of arguments to expect?][随之而来的问题是：我们怎么知道该期望什么类型的参数？]

#bi[There are two possible responses: either we can simply annotate the λ-abstraction with the intended type of its arguments, or else we can analyze the body of the abstraction to see how the argument is used and try to deduce, from this, what type it should have.][有两种可能的回答：要么直接给 λ-抽象标注其参数的预期类型；要么分析抽象体，看参数是如何被使用的，并由此推断它应当具有什么类型。]

#bi[For now, we choose the first alternative.][目前我们选择前一种做法。]

#bi[Instead of just λx.t, we will write λx:T1.t2, where the annotation on the bound variable tells us to assume that the argument will be of type T1.][我们将不写 $lambda x . t$，而写 $lambda x : T_1 . t_2$；约束变量上的标注告诉我们：假定参数具有类型 $T_1$。]

#p2[In general, languages in which type annotations in terms are used to help guide the typechecker are called explicitly typed.][一般而言，若语言通过在项中书写类型标注来帮助引导类型检查器，就称为显式类型化的。]

#bi[Languages in which we ask the typechecker to infer or reconstruct this information are called implicitly typed.][若我们要求类型检查器推断或重构这些信息，则称为隐式类型化的。]

#bi[(In the λ-calculus literature, the term type-assignment systems is also used.)][（在 λ 演算文献中，也会使用「类型赋值系统」这一说法。）]

#bi[Most of this book will concentrate on explicitly typed languages; implicit typing is explored in Chapter 22.][本书的大部分内容将集中在显式类型化的语言上；隐式类型化在第 22 章探讨。]

#p2[Once we know the type of the argument to the abstraction, it is clear that the type of the function's result will be just the type of the body t2, where occurrences of x in t2 are assumed to denote terms of type T1.][一旦知道抽象参数的类型，函数结果的类型显然就是抽象体 $t_2$ 的类型，其中 $t_2$ 中出现的 $x$ 都假定表示类型为 $T_1$ 的项。]

#bi[This intuition is captured by the following typing rule:][下面的定型规则刻画了这一直观：]

#rule-box(
  label: "T-Abs",
  premises: (([$x : T_1 tack t_2 : T_2$],),),
  conclusion: (([$tack lambda x : T_1 . t_2 : T_2$],),),
)

#p2[Since terms may contain nested λ-abstractions, we will need, in general, to talk about several such assumptions.][由于项中可能包含嵌套的 λ-抽象，一般而言我们需要讨论若干条这样的假定。]

#bi[This changes the typing relation from a two-place relation, $t : T$, to a three-place relation, $Gamma tack t : T$, where $Gamma$ is a set of assumptions about the types of the free variables in $t$.][这就把定型关系从二元关系 $t : T$ 变成三元关系 $Gamma tack t : T$，其中 $Gamma$ 是一组关于 $t$ 中自由变量类型的假定。]

#p2[Formally, a typing context (also called a type environment) Γ is a sequence of variables and their types, and the “comma” operator extends Γ by adding a new binding on the right.][形式地说，类型上下文（也叫类型环境）$Gamma$ 是一个由变量及其类型构成的序列；而「逗号」运算符通过在右侧添加一个新的绑定来扩充 $Gamma$。]

#bi[The empty context is sometimes written ∅, but usually we just omit it, writing ⊢ t : T for “The closed term t has type T under the empty set of assumptions.”][空上下文有时写作 $emptyset$，但通常我们干脆省略它，写作 $tack t : T$，表示「闭项 $t$ 在空假定集下具有类型 $T$」。]

#p2[To avoid confusion between the new binding and any bindings that may already appear in Γ, we require that the name x be chosen so that it is distinct from the variables bound by Γ.][为避免新绑定与 $Gamma$ 中可能已经出现的绑定相混淆，我们要求所选的名字 $x$ 不同于 $Gamma$ 所约束的变量。]

#bi[Since our convention is that variables bound by λ-abstractions may be renamed whenever convenient, this condition can always be satisfied by renaming the bound variable if necessary.][由于我们的约定是：λ-抽象所约束的变量在方便时可以重命名，所以必要时重命名该约束变量，总能使这一条件得到满足。]

#bi[Γ can thus be thought of as a finite function from variables to their types.][于是 $Gamma$ 可以看作从变量到其类型的有限函数。]

#bi[Following this intuition, we write dom(Γ) for the set of variables bound by Γ.][循着这一直观，我们用 $"dom"(Gamma)$ 表示 $Gamma$ 所约束的变量集合。]

#p2[The rule for typing abstractions has the general form][抽象定型规则的一般形式是]

#rule-box(
  label: "T-Abs",
  premises: (([$Gamma, x : T_1 tack t_2 : T_2$],),),
  conclusion: (([$Gamma tack lambda x : T_1 . t_2 : T_2$],),),
)

#block(breakable: false)[
  #bi[where the premise adds one more assumption to those in the conclusion.][其中前提在结论的假定之外又增加了一条假定。]
]

#p2[The typing rule for variables also follows immediately from this discussion: a variable has whatever type we are currently assuming it to have.][变量的定型规则也直接由上面的讨论得出：一个变量具有我们当前假定它拥有的类型。]

#rule-box(
  label: "T-Var",
  premises: (([$x : T in Gamma$],),),
  conclusion: (([$Gamma tack x : T$],),),
)

#bi[The premise $x : T in Gamma$ is read “The type assumed for $x$ in $Gamma$ is $T$.”][前提 $x : T in Gamma$ 读作「在 $Gamma$ 中为 $x$ 假定的类型是 $T$」。]

#p2[Finally, we need a typing rule for applications.][最后，我们需要一条关于应用的定型规则。]

#rule-box(
  label: "T-App",
  premises: (([$Gamma tack t_1 : T_(11) -> T_(12)$], [$Gamma tack t_2 : T_(11)$]),),
  conclusion: (([$Gamma tack t_1 t_2 : T_(12)$],),),
)

#bi[If t1 evaluates to a function mapping arguments in T11 to results in T12 (under the assumption that the values represented by its free variables have the types assumed for them in Γ), and if t2 evaluates to a result in T11, then the result of applying t1 to t2 will be a value of type T12.][若 $t_1$ 求值得到一个把 $T_(11)$ 中的参数映射为 $T_(12)$ 中结果的函数（这是在假定其自由变量所表示的值具有 $Gamma$ 中为它们假定的类型的前提下），并且 $t_2$ 求值得到 $T_(11)$ 中的结果，那么把 $t_1$ 应用于 $t_2$ 所得的结果将是类型 $T_(12)$ 的值。]

#p2[The typing rules for the boolean constants and conditional expressions are the same as before (Figure 8-1).][布尔常量与条件表达式的定型规则与之前相同（图 8-1）。]

#bi[Note, though, that the metavariable T in the rule for conditionals][不过要注意，条件式规则中的元变量 $T$]

#rule-box(
  label: "T-If",
  premises: (([$Gamma tack t_1 : "Bool"$], [$Gamma tack t_2 : T$], [$Gamma tack t_3 : T$]),),
  conclusion: (([$Gamma tack "if" t_1 "then" t_2 "else" t_3 : T$],),),
)

#bi[can now be instantiated to any function type, allowing us to type conditionals whose branches are functions:][现在可以实例化为任意函数类型，这使我们能对分支为函数的条件式进行定型：]

#code((
  "if true then (λx:Bool. x) else (λx:Bool. not x);",
  "  ▶ (λx:Bool. x) : Bool → Bool",
))

#p2[These typing rules are summarized in Figure 9-1 (along with the syntax and evaluation rules, for the sake of completeness).][这些定型规则汇总于图 9-1（为完整起见，图中也一并给出了语法规则与求值规则）。]

#bi[The highlighted regions in the figure indicate material that is new with respect to the untyped lambda-calculus—both new rules and new bits added to old rules.][图中的高亮区域表示相对于无类型 lambda 演算新增的内容——既有新规则，也有加到旧规则中的新成分。]

#bi[As we did with booleans and numbers, we have split the definition of the full calculus into two pieces: the pure simply typed lambda-calculus with no base types at all, shown in this figure, and a separate set of rules for booleans, which we have already seen in Figure 8-1 (we must add a context Γ to every typing statement in that figure, of course).][与处理布尔值和数值时一样，我们把完整演算的定义分成两部分：本图所示、完全不含基类型的纯简单类型 lambda 演算；以及单独一组关于布尔值的规则，我们已在图 8-1 中见过（当然，必须给该图中的每个定型陈述都加上类型上下文 $Gamma$）。]

#fig("assets/fig/fig_p125_0.png", [Figure 9-1: Pure simply typed lambda-calculus (λ→)], [图 9-1：纯简单类型 lambda 演算（λ→）], 100)

#bi[We often use the symbol λ→ to refer to the simply typed lambda-calculus (we use the same symbol for systems with different sets of base types).][我们常用符号 $lambda_arrow.r$ 指称简单类型 lambda 演算（对具有不同基类型集合的系统，我们也使用同一符号）。]

#bi[#text(weight: "bold")[Exercise 9.2.1 [«]]: The pure simply typed lambda-calculus with no base types is actually degenerate, in the sense that it has no well-typed terms at all. Why? #h(1fr) □][#text(weight: "bold")[练习 9.2.1 [«]]：完全不含基类型的纯简单类型 lambda 演算其实是退化的，也就是说，它根本没有良类型的项。为什么？#h(1fr) □]

#p2[Instances of the typing rules for λ→ can be combined into derivation trees, just as we did for typed arithmetic expressions.][$lambda_arrow.r$ 的定型规则实例可以组合成推导树，正如我们对带类型的算术表达式所做的那样。]

#bi[For example, here is a derivation demonstrating that the term (λx:Bool.x) true has type Bool in the empty context.][例如，下面这棵推导树表明：项 $(lambda x : "Bool" . x) "true"$ 在空上下文中具有类型 $"Bool"$。]

#rule-box(
  premises: (
    ([$x : "Bool" in x : "Bool"$ #h(2pt) $"T-Var"$],),
    ([$x : "Bool" tack x : "Bool"$],),
    ([$tack lambda x : "Bool" . x : "Bool" -> "Bool"$ #h(2pt) $"T-Abs"$], [$tack "true" : "Bool"$ #h(2pt) $"T-True"$]),
  ),
  conclusion: ([$tack (lambda x : "Bool" . x) "true" : "Bool"$ #h(2pt) $"T-App"$],),
)

#bi[#text(weight: "bold")[Exercise 9.2.2 [« «]]: Show (by drawing derivation trees) that the following terms have the indicated types:][#text(weight: "bold")[练习 9.2.2 [« «]]：请（通过画推导树）证明下列项具有所指出的类型：]

#rule-box(
  premises: (),
  conclusion: (
    ([$1.quad f : "Bool" -> "Bool" tack f ("if" "false" "then" "true" "else" "false") : "Bool"$],),
    ([$2.quad f : "Bool" -> "Bool" tack lambda x : "Bool" . f ("if" x "then" "false" "else" x) : "Bool" -> "Bool"$],),
  ),
)

#align(right)[□]

#bi[#text(weight: "bold")[Exercise 9.2.3 [«]]: Find a context Γ under which the term f x y has type Bool. Can you give a simple description of the set of all such contexts? #h(1fr) □][#text(weight: "bold")[练习 9.2.3 [«]]：找出一个类型上下文 $Gamma$，使得项 $f x y$ 在其中具有类型 $"Bool"$。你能对所有这些上下文的集合给出一个简单的描述吗？#h(1fr) □]

#sec("9.3", [Properties of Typing], [定型的性质])

#bi[As in Chapter 8, we need to develop a few basic lemmas before we can prove type safety.][与第 8 章一样，在证明类型安全之前，我们需要先建立几条基本引理。]

#bi[Most of these are similar to what we saw before—we just need to add contexts to the typing relation and add clauses to each proof for λ-abstractions, applications, and variables.][其中大部分与之前所见类似——只需给定型关系加上类型上下文，并为每个证明补充关于 λ-抽象、应用与变量的子句。]

#bi[The only significant new requirement is a substitution lemma for the typing relation (Lemma 9.3.8).][唯一重要的新要求是定型关系的替换引理，即引理 9.3.8。]

#p2[First off, an inversion lemma records a collection of observations about how typing derivations are built: the clause for each syntactic form tells us “if a term of this form is well typed, then its subterms must have types of these forms. . .”][首先，反演引理记录了一组关于定型推导如何构造的观察：每个语法形式对应的子句告诉我们「若形如该形式的项是良类型的，则其子项必定具有如此这般的类型……」。]

#thm("Lemma", "引理", "9.3.1", [Inversion of the typing relation], [定型关系的反演])

#rule-box(
  premises: (),
  conclusion: (
    ([$1.quad "If" Gamma tack x : R ", then" x : R in Gamma .$],),
    ([$2.quad "If" Gamma tack lambda x : T_1 . t_2 : R ", then" R = T_1 -> R_2 " for some " R_2 " with " Gamma, x : T_1 tack t_2 : R_2 .$],),
    ([$3.quad "If" Gamma tack t_1 t_2 : R ", then there is some type " T_(11) " such that " Gamma tack t_1 : T_(11) -> R " and " Gamma tack t_2 : T_(11) .$],),
    ([$4.quad "If" Gamma tack "true" : R ", then" R = "Bool" .$],),
    ([$5.quad "If" Gamma tack "false" : R ", then" R = "Bool" .$],),
    ([$6.quad "If" Gamma tack "if" t_1 "then" t_2 "else" t_3 : R ", then" Gamma tack t_1 : "Bool" " and " Gamma tack t_2, t_3 : R .$],),
  ),
)

#bi[*Proof:* Immediate from the definition of the typing relation. #h(1fr) □][*证明：*直接由定型关系的定义可得。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 9.3.2 [Recommended, « « «]]: Is there any context Γ and type T such that Γ ⊢ x x : T? If so, give Γ and T and show a typing derivation for Γ ⊢ x x : T; if not, prove it. #h(1fr) □][#text(weight: "bold")[练习 9.3.2［推荐，« « «］]：是否存在类型上下文 $Gamma$ 与类型 $T$，使得 $Gamma tack x x : T$？若存在，请给出 $Gamma$ 与 $T$，并展示 $Gamma tack x x : T$ 的一个定型推导；若不存在，请证明之。#h(1fr) □]

#p2[In §9.2, we chose an explicitly typed presentation of the calculus to simplify the job of typechecking.][在 §9.2 中，我们选择了演算的显式类型化表述，以简化类型检查工作。]

#bi[This involved adding type annotations to bound variables in function abstractions, but nowhere else.][这涉及在函数抽象的约束变量上添加类型标注，而其他地方一概不加。]

#bi[In what sense is this “enough”?][这在什么意义上「足够」呢？]

#bi[One answer is provided by the “uniqueness of types” theorem, which tells us that well-typed terms are in one-to-one correspondence with their typing derivations: the typing derivation can be recovered uniquely from the term (and, of course, vice versa).][「类型的唯一性」定理给出了一个回答：它告诉我们，良类型的项与其定型推导一一对应——定型推导可以由项唯一地恢复出来（当然，反之亦然）。]

#bi[In fact, the correspondence is so straightforward that, in a sense, there is little difference between the term and the derivation.][事实上，这种对应如此直接，以至于在某种意义上，项与推导之间几乎没有什么区别。]

#pagebreak(weak: true)

#thm("Theorem", "定理", "9.3.3", [Uniqueness of Types], [类型的唯一性])

#bi[In a given typing context Γ, a term t (with free variables all in the domain of Γ) has at most one type.][在给定的类型上下文 $Gamma$ 中，项 $t$（其自由变量全在 $Gamma$ 的定义域中）至多具有一个类型。]

#bi[That is, if a term is typable, then its type is unique.][也就是说，若一个项可定型，则其类型唯一。]

#bi[Moreover, there is just one derivation of this typing built from the inference rules that generate the typing relation. #h(1fr) □][此外，由生成该定型关系的推理规则构造出的该定型的推导也只有一个。#h(1fr) □]

#bi[*Proof:* Exercise. The proof is actually so direct that there is almost nothing to say; but writing out some of the details is good practice in “setting up” proofs about the typing relation. #h(1fr) □][*证明：*练习。这个证明其实非常直接，几乎无话可说；不过把一些细节写出来，是「搭建」关于定型关系之证明的良好练习。#h(1fr) □]

#p2[For many of the type systems that we will see later in the book, this simple correspondence between terms and derivations will not hold: a single term will be assigned many types, and each of these will be justified by many typing derivations.][对于本书后面将要看到的许多类型系统，项与推导之间这种简单的对应并不成立：同一个项会被赋予多个类型，而其中每个类型又由许多定型推导所证成。]

#bi[In these systems, there will often be significant work involved in showing that typing derivations can be recovered effectively from terms.][在这些系统中，要证明定型推导能有效地从项中恢复出来，往往需要相当繁重的工作。]

#p2[Next, a canonical forms lemma tells us the possible shapes of values of various types.][接下来，一条典范形式引理告诉我们各种类型的值可能具有的形状。]

#thm("Lemma", "引理", "9.3.4", [Canonical Forms], [典范形式])

#bi[(1) If $v$ is a value of type $"Bool"$, then $v$ is either $"true"$ or $"false"$.][（1）若 $v$ 是类型 $"Bool"$ 的值，则 $v$ 要么是 $"true"$，要么是 $"false"$。]

#bi[(2) If $v$ is a value of type $T_1 -> T_2$, then $v = lambda x : T_1 . t_2$. #h(1fr) □][（2）若 $v$ 是类型 $T_1 -> T_2$ 的值，则 $v = lambda x : T_1 . t_2$。#h(1fr) □]

#bi[*Proof:* Straightforward. (Similar to the proof of the canonical forms lemma for arithmetic expressions, 8.3.1.) #h(1fr) □][*证明：*直接可得。（类似于算术表达式的典范形式引理 8.3.1 的证明。）#h(1fr) □]

#p2[Using the canonical forms lemma, we can prove a progress theorem analogous to Theorem 8.3.2.][利用典范形式引理，我们可以证明一个类似于定理 8.3.2 的可进性定理。]

#bi[The statement of the theorem needs one small change: we are interested only in closed terms, with no free variables.][定理的陈述需要作一处小改动：我们只关心闭项，即不含自由变量的项。]

#bi[For open terms, the progress theorem actually fails: a term like f true is a normal form, but not a value.][对于开项，可进性定理其实并不成立：像 $f "true"$ 这样的项是范式，但不是值。]

#bi[However, this failure does not represent a defect in the language, since complete programs—which are the terms we actually care about evaluating—are always closed.][不过，这一失效并不表示语言有缺陷，因为完整的程序——也就是我们真正关心其求值的项——总是闭的。]

#thm("Theorem", "定理", "9.3.5", [Progress], [可进性])

#bi[Suppose $t$ is a closed, well-typed term (that is, $tack t : T$ for some $T$).][设 $t$ 是闭的良类型项（即对某个 $T$ 有 $tack t : T$）。]

#bi[Then either $t$ is a value or else there is some $t'$ with $t -> t'$. #h(1fr) □][那么 $t$ 要么是值，要么存在某个 $t'$ 使得 $t -> t'$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations.][*证明：*对定型推导作直接归纳。]

#bi[The cases for boolean constants and conditions are exactly the same as in the proof of progress for typed arithmetic expressions (8.3.2).][布尔常量与条件式的情形与带类型算术表达式的可进性证明（8.3.2）完全相同。]

#bi[The variable case cannot occur (because $t$ is closed).][变量情形不可能出现（因为 $t$ 是闭的）。]

#bi[The abstraction case is immediate, since abstractions are values.][抽象情形是直接的，因为抽象就是值。]

#p2[The only interesting case is the one for application, where $t = t_1 t_2$ with $tack t_1 : T_(11) -> T_(12)$ and $tack t_2 : T_(11)$.][唯一有意思的是应用情形，此时 $t = t_1 t_2$，且 $tack t_1 : T_(11) -> T_(12)$、$tack t_2 : T_(11)$。]

#bi[By the induction hypothesis, either $t_1$ is a value or else it can make a step of evaluation, and likewise $t_2$.][由归纳假设，$t_1$ 要么是值，要么可以走一步求值；$t_2$ 同理。]

#bi[If $t_1$ can take a step, then rule $"E-App1"$ applies to $t$.][若 $t_1$ 能走一步，则规则 $"E-App1"$ 适用于 $t$。]

#bi[If $t_1$ is a value and $t_2$ can take a step, then rule $"E-App2"$ applies.][若 $t_1$ 是值而 $t_2$ 能走一步，则规则 $"E-App2"$ 适用。]

#bi[Finally, if both $t_1$ and $t_2$ are values, then the canonical forms lemma tells us that $t_1$ has the form $lambda x : T_(11) . t_(12)$, and so rule $"E-AppAbs"$ applies to $t$. #h(1fr) □][最后，若 $t_1$ 与 $t_2$ 都是值，则典范形式引理告诉我们 $t_1$ 形如 $lambda x : T_(11) . t_(12)$，于是规则 $"E-AppAbs"$ 适用于 $t$。#h(1fr) □]

#p2[Our next job is to prove that evaluation preserves types.][我们的下一项任务是证明求值保持类型。]

#bi[We begin by stating a couple of “structural lemmas” for the typing relation.][我们先陈述几条关于定型关系的「结构引理」。]

#bi[These are not particularly interesting in themselves, but will permit us to perform some useful manipulations of typing derivations in later proofs.][这些引理本身并不特别有意思，但它们将允许我们在后面的证明中对定型推导做一些有用的操作。]

#p2[The first structural lemma tells us that we may permute the elements of a context, as convenient, without changing the set of typing statements that can be derived under it.][第一条结构引理告诉我们：可以按需置换上下文中的元素，而不改变在该上下文下能够导出的定型陈述集合。]

#bi[Recall (from page 101) that all the bindings in a context must have distinct names, and that, whenever we add a binding to a context, we tacitly assume that the bound name is different from all the names already bound (using Convention 5.3.4 to rename the new one if needed).][回忆第 101 页：上下文中所有绑定必须具有互不相同的名字；每当我们向上下文添加一个绑定时，都默认假定该约束名不同于所有已经绑定的名字（必要时用约定 5.3.4 重命名新加入者）。]

#thm("Lemma", "引理", "9.3.6", [Permutation], [置换])

#bi[If $Gamma tack t : T$ and $Delta$ is a permutation of $Gamma$, then $Delta tack t : T$.][若 $Gamma tack t : T$ 且 $Delta$ 是 $Gamma$ 的一个置换，则 $Delta tack t : T$。]

#bi[Moreover, the latter derivation has the same depth as the former. #h(1fr) □][此外，后一个推导与前一个推导具有相同的深度。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations. #h(1fr) □][*证明：*对定型推导作直接归纳。#h(1fr) □]

#pagebreak(weak: true)

#thm("Lemma", "引理", "9.3.7", [Weakening], [弱化])

#bi[If $Gamma tack t : T$ and $x in.not "dom"(Gamma)$, then $Gamma, x : S tack t : T$.][若 $Gamma tack t : T$ 且 $x in.not "dom"(Gamma)$，则 $Gamma, x : S tack t : T$。]

#bi[Moreover, the latter derivation has the same depth as the former. #h(1fr) □][此外，后一个推导与前一个推导具有相同的深度。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations. #h(1fr) □][*证明：*对定型推导作直接归纳。#h(1fr) □]

#p2[Using these technical lemmas, we can prove a crucial property of the typing relation: that well-typedness is preserved when variables are substituted with terms of appropriate types.][利用这些技术性引理，我们可以证明定型关系的一条关键性质：当变量被替换为具有适当类型的项时，良类型性保持不变。]

#bi[Similar lemmas play such a ubiquitous role in the safety proofs of programming languages that it is often called just “the substitution lemma.”][类似的引理在程序设计语言的安全性证明中扮演着无处不在的角色，以至于它常被径直称为「替换引理」。]

#thm("Lemma", "引理", "9.3.8", [Preservation of types under substitution], [替换下的类型保持])

#bi[If $Gamma, x : S tack t : T$ and $Gamma tack s : S$, then $Gamma tack [x |-> s] t : T$. #h(1fr) □][若 $Gamma, x : S tack t : T$ 且 $Gamma tack s : S$，则 $Gamma tack [x |-> s] t : T$。#h(1fr) □]

#bi[*Proof:* By induction on a derivation of the statement $Gamma, x : S tack t : T$.][*证明：*对陈述 $Gamma, x : S tack t : T$ 的推导作归纳。]

#bi[For a given derivation, we proceed by cases on the final typing rule used in the proof.][对给定的推导，我们按证明中最后使用的定型规则作情形分析。]

#bi[The most interesting cases are the ones for variables and abstractions.][最有意思的是变量情形与抽象情形。]

#bi[*Case* $"T-Var"$: $t = z$ with $z : T in (Gamma, x : S)$][*情形* $"T-Var"$：$t = z$，且 $z : T in (Gamma, x : S)$。]

#bi[There are two sub-cases to consider, depending on whether $z$ is $x$ or another variable.][有两个子情形需要考虑，取决于 $z$ 就是 $x$ 还是另一个变量。]

#bi[If $z = x$, then $[x |-> s] z = s$.][若 $z = x$，则 $[x |-> s] z = s$。]

#bi[The required result is then $Gamma tack s : S$, which is among the assumptions of the lemma.][所需结果便是 $Gamma tack s : S$，它是该引理的假定之一。]

#bi[Otherwise, $[x |-> s] z = z$, and the desired result is immediate.][否则 $[x |-> s] z = z$，所需结果可直接得到。]

#bi[*Case* $"T-Abs"$: $t = lambda y : T_2 . t_1$][*情形* $"T-Abs"$：$t = lambda y : T_2 . t_1$。]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #align(center)[
    $T = T_2 -> T_1$ \
    $Gamma, x : S, y : T_2 tack t_1 : T_1$
  ]
]

#bi[By convention 5.3.4, we may assume $x != y$ and $y in.not "FV"(s)$.][由约定 5.3.4，可以假定 $x != y$ 且 $y in.not "FV"(s)$。]

#bi[Using permutation on the given subderivation, we obtain $Gamma, y : T_2, x : S tack t_1 : T_1$.][对给定的子推导使用置换，得到 $Gamma, y : T_2, x : S tack t_1 : T_1$。]

#bi[Using weakening on the other given derivation ($Gamma tack s : S$), we obtain $Gamma, y : T_2 tack s : S$.][对另一个给定推导（$Gamma tack s : S$）使用弱化，得到 $Gamma, y : T_2 tack s : S$。]

#bi[Now, by the induction hypothesis, $Gamma, y : T_2 tack [x |-> s] t_1 : T_1$.][现在由归纳假设得 $Gamma, y : T_2 tack [x |-> s] t_1 : T_1$。]

#bi[By $"T-Abs"$, $Gamma tack lambda y : T_2 . [x |-> s] t_1 : T_2 -> T_1$.][由 $"T-Abs"$ 得 $Gamma tack lambda y : T_2 . [x |-> s] t_1 : T_2 -> T_1$。]

#bi[But this is precisely the needed result, since, by the definition of substitution, $[x |-> s] t = lambda y : T_2 . [x |-> s] t_1$.][而这正是所需的结果，因为按替换的定义，$[x |-> s] t = lambda y : T_2 . [x |-> s] t_1$。]

#bi[*Case* $"T-App"$: $t = t_1 t_2$][*情形* $"T-App"$：$t = t_1 t_2$。]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #align(center)[
    $Gamma, x : S tack t_1 : T_2 -> T_1$ \
    $Gamma, x : S tack t_2 : T_2$ \
    $T = T_1$
  ]
]

#bi[By the induction hypothesis, $Gamma tack [x |-> s] t_1 : T_2 -> T_1$ and $Gamma tack [x |-> s] t_2 : T_2$.][由归纳假设，$Gamma tack [x |-> s] t_1 : T_2 -> T_1$ 且 $Gamma tack [x |-> s] t_2 : T_2$。]

#bi[By $"T-App"$, $Gamma tack [x |-> s] t_1 [x |-> s] t_2 : T$, i.e., $Gamma tack [x |-> s] (t_1 t_2) : T$.][由 $"T-App"$ 得 $Gamma tack [x |-> s] t_1 [x |-> s] t_2 : T$，即 $Gamma tack [x |-> s] (t_1 t_2) : T$。]

#bi[*Case* $"T-True"$: $t = "true"$][*情形* $"T-True"$：$t = "true"$。]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #align(center)[$T = "Bool"$]
]

#bi[Then $[x |-> s] t = "true"$, and the desired result, $Gamma tack [x |-> s] t : T$, is immediate.][于是 $[x |-> s] t = "true"$，所需结果 $Gamma tack [x |-> s] t : T$ 直接可得。]

#bi[*Case* $"T-False"$: $t = "false"$][*情形* $"T-False"$：$t = "false"$。]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #align(center)[$T = "Bool"$]
]

#bi[Similar.][类似。]

#bi[*Case* $"T-If"$: $t = "if" t_1 "then" t_2 "else" t_3$][*情形* $"T-If"$：$t = "if" t_1 "then" t_2 "else" t_3$。]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #align(center)[
    $Gamma, x : S tack t_1 : "Bool"$ \
    $Gamma, x : S tack t_2 : T$ \
    $Gamma, x : S tack t_3 : T$
  ]
]

#bi[Three uses of the induction hypothesis yield][对归纳假设的三次使用给出]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #align(center)[
    $Gamma tack [x |-> s] t_1 : "Bool"$ \
    $Gamma tack [x |-> s] t_2 : T$ \
    $Gamma tack [x |-> s] t_3 : T$,
  ]
]

#bi[from which the result follows by $"T-If"$. #h(1fr) □][由此结果可由 $"T-If"$ 得到。#h(1fr) □]

#p2[Using the substitution lemma, we can prove the other half of the type safety property—that evaluation preserves well-typedness.][利用替换引理，我们可以证明类型安全性质的另一半——求值保持良类型性。]

#thm("Theorem", "定理", "9.3.9", [Preservation], [维型性])

#bi[If $Gamma tack t : T$ and $t -> t'$, then $Gamma tack t' : T$. #h(1fr) □][若 $Gamma tack t : T$ 且 $t -> t'$，则 $Gamma tack t' : T$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « « «].][*证明：*练习［推荐，« « «］。]

#bi[The structure is very similar to the proof of the type preservation theorem for arithmetic expressions (8.3.3), except for the use of the substitution lemma. #h(1fr) □][其结构与算术表达式的类型保持定理（8.3.3）的证明非常相似，只是要用到替换引理。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 9.3.10 [Recommended, « «]]: In Exercise 8.3.6 we investigated the subject expansion property for our simple calculus of typed arithmetic expressions.][#text(weight: "bold")[练习 9.3.10［推荐，« «］]：在练习 8.3.6 中，我们考察了带类型算术表达式这一简单演算的主语扩张性质。]

#bi[Does it hold for the “functional part” of the simply typed lambda-calculus?][它在简单类型 lambda 演算的「函数部分」中成立吗？]

#bi[That is, suppose $t$ does not contain any conditional expressions.][也就是说，假设 $t$ 不含任何条件表达式。]

#bi[Do $t -> t'$ and $Gamma tack t' : T$ imply $Gamma tack t : T$? #h(1fr) □][$t -> t'$ 与 $Gamma tack t' : T$ 是否蕴涵 $Gamma tack t : T$？#h(1fr) □]

#sec("9.4", [The Curry-Howard Correspondence], [Curry–Howard 对应])

#bi[The “$arrow$” type constructor comes with typing rules of two kinds:][「$arrow$」类型构造器带有两类定型规则：]

#bi[(1) an introduction rule ($"T-Abs"$) describing how elements of the type can be created, and (2) an elimination rule ($"T-App"$) describing how elements of the type can be used.][（1）一条引入规则（$"T-Abs"$），描述该类型的元素可以如何被创造出来；（2）一条消去规则（$"T-App"$），描述该类型的元素可以如何使用。]

#p2[When an introduction form (λ) is an immediate subterm of an elimination form (application), the result is a redex—an opportunity for computation.][当引入形式（$lambda$）是消去形式（应用）的直接子项时，结果就是一个可归约式（redex）——一次计算的机会。]

#p2[The terminology of introduction and elimination forms is frequently useful in discussing type systems.][在讨论类型系统时，引入形式与消去形式这套术语常常很有用。]

#bi[When we come to more complex systems later in the book, we'll see a similar pattern of linked introduction and elimination rules for each type constructor we consider.][在本书后面遇到更复杂的系统时，我们会看到：对于所考虑的每个类型构造器，都有类似的一组相互关联的引入规则与消去规则。]

#bi[#text(weight: "bold")[Exercise 9.4.1 [«]]: Which of the rules for the type Bool in Figure 8-1 are introduction rules and which are elimination rules? What about the rules for Nat in Figure 8-2? #h(1fr) □][#text(weight: "bold")[练习 9.4.1 [«]]：图 8-1 中关于类型 $"Bool"$ 的规则，哪些是引入规则，哪些是消去规则？图 8-2 中关于 $"Nat"$ 的规则又如何？#h(1fr) □]

#p2[The introduction/elimination terminology arises from a connection between type theory and logic known as the Curry-Howard correspondence or Curry-Howard isomorphism (Curry and Feys, 1958; Howard, 1980).][引入/消去这套术语源自类型论与逻辑之间的一种联系，称为 Curry–Howard 对应或 Curry–Howard 同构（Curry 与 Feys，1958；Howard，1980）。]

#bi[Briefly, the idea is that, in constructive logics, a proof of a proposition P consists of concrete evidence for P.][简而言之，其思想是：在构造主义逻辑中，命题 $P$ 的证明由 $P$ 的具体证据构成。]

#bi[What Curry and Howard noticed was that such evidence has a strongly computational feel.][Curry 与 Howard 注意到，这样的证据带有强烈的计算意味。]

#bi[For example, a proof of a proposition P ⊃ Q can be viewed as a mechanical procedure that, given a proof of P, constructs a proof of Q—or, if you like, a proof of Q abstracted on a proof of P.][例如，命题 $P supset Q$ 的证明可以看作一个机械过程：给定 $P$ 的证明，它构造出 $Q$ 的证明——或者，如果你愿意，也可以把它看作对 $P$ 的证明作抽象而得到的 $Q$ 的证明。]

#bi[Similarly, a proof of P ∧ Q consists of a proof of P together with a proof of Q.][同样，$P and Q$ 的证明由 $P$ 的证明连同 $Q$ 的证明构成。]

#bi[This observation gives rise to the following correspondence:][这一观察引出下面的对应关系：]

#block(above: 0.8em, below: 0.8em, width: 100%, inset: (left: 1.2em))[
  #set text(size: 8.4pt)
  #grid(columns: (1fr, 1fr), column-gutter: 26pt, row-gutter: 4pt,
    text(weight: "bold")[Logic #h(0.4em) #text(font: cjk-font)[逻辑]],
    text(weight: "bold")[Programming languages #h(0.4em) #text(font: cjk-font)[程序设计语言]],
    [propositions #linebreak() #text(font: cjk-font)[命题]],
    [types #linebreak() #text(font: cjk-font)[类型]],
    [$"proposition" P supset Q$ #linebreak() #text(font: cjk-font)[命题 $P supset Q$]],
    [$"type" P -> Q$ #linebreak() #text(font: cjk-font)[类型 $P -> Q$]],
    [$"proposition" P and Q$ #linebreak() #text(font: cjk-font)[命题 $P and Q$]],
    [$"type" P times Q$ #linebreak() #text(font: cjk-font)[类型 $P times Q$（见 §11.6）]],
    [$"proof of proposition" P$ #linebreak() #text(font: cjk-font)[命题 $P$ 的证明]],
    [$"term" t "of type" P$ #linebreak() #text(font: cjk-font)[类型为 $P$ 的项 $t$]],
    [$"proposition" P "is provable"$ #linebreak() #text(font: cjk-font)[命题 $P$ 可证]],
    [$"type" P "is inhabited (by some term)"$ #linebreak() #text(font: cjk-font)[类型 $P$ 有居留者（被某个项居留）]],
  )
]

#p2[On this view, a term of the simply typed lambda-calculus is a proof of a logical proposition corresponding to its type.][按这种观点，简单类型 lambda 演算的项就是与其类型相对应的逻辑命题的一个证明。]

#bi[Computation—reduction of lambda-terms—corresponds to the logical operation of proof simplification by cut elimination.][计算——lambda 项的归约——对应于通过切消来化简证明这一逻辑运算。]

#bi[The Curry-Howard correspondence is also called the propositions as types analogy.][Curry–Howard 对应也称为「命题即类型」的类比。]

#bi[Thorough discussions of this correspondence can be found in many places, including Girard, Lafont, and Taylor (1989), Gallier (1993), Sørensen and Urzyczyn (1998), Pfenning (2001), Goubault-Larrecq and Mackie (1997), and Simmons (2000).][关于这一对应的详尽讨论可在许多地方找到，包括 Girard、Lafont 与 Taylor（1989），Gallier（1993），Sørensen 与 Urzyczyn（1998），Pfenning（2001），Goubault-Larrecq 与 Mackie（1997），以及 Simmons（2000）。]

#p2[The beauty of the Curry-Howard correspondence is that it is not limited to a particular type system and one related logic—on the contrary, it can be extended to a huge variety of type systems and logics.][Curry–Howard 对应之美在于：它并不局限于某一个类型系统及其相关的某一个逻辑——相反，它可以推广到种类繁多的类型系统与逻辑。]

#bi[For example, System F (Chapter 23), whose parametric polymorphism involves quantification over types, corresponds precisely to a second-order constructive logic, which permits quantification over propositions.][例如，System F（第 23 章）的参数多态涉及对类型的量化，它恰好对应于允许对命题量化的二阶构造主义逻辑。]

#bi[System Fω (Chapter 30) corresponds to a higher-order logic.][System Fω（第 30 章）对应于高阶逻辑。]

#bi[Indeed, the correspondence has often been exploited to transfer new developments between the fields.][事实上，人们常常利用这一对应，在两个领域之间转移新的进展。]

#bi[Thus, Girard's linear logic (1987) gives rise to the idea of linear type systems (Wadler, 1990, Wadler, 1991, Turner, Wadler, and Mossin, 1995, Hodas, 1992, Mackie, 1994, Chirimar, Gunter, and Riecke, 1996, Kobayashi, Pierce, and Turner, 1996, and many others), while modal logics have been used to help design frameworks for partial evaluation and run-time code generation (see Davies and Pfenning, 1996, Wickline, Lee, Pfenning, and Davies, 1998, and other sources cited there).][于是，Girard 的线性逻辑（1987）催生了线性类型系统的想法（Wadler，1990；Wadler，1991；Turner、Wadler 与 Mossin，1995；Hodas，1992；Mackie，1994；Chirimar、Gunter 与 Riecke，1996；Kobayashi、Pierce 与 Turner，1996；以及许多其他文献），而模态逻辑则被用来帮助设计部分求值与运行时代码生成的框架（见 Davies 与 Pfenning，1996；Wickline、Lee、Pfenning 与 Davies，1998，以及那里引用的其他文献）。]

#sec("9.5", [Erasure and Typability], [擦除与可定型性])

#bi[In Figure 9-1, we defined the evaluation relation directly on simply typed terms.][在图 9-1 中，我们直接在简单类型的项上定义了求值关系。]

#bi[Although type annotations play no role in evaluation—we don't do any sort of run-time checking to ensure that functions are applied to arguments of appropriate types—we do carry along these annotations inside of terms as we evaluate them.][尽管类型标注在求值中不起任何作用——我们并不做任何运行时检查来确保函数被应用于类型适当的参数——但在求值过程中，我们确实让这些标注一直随项一起被携带。]

#p2[Most compilers for full-scale programming languages actually avoid carrying annotations at run time: they are used during typechecking (and during code generation, in more sophisticated compilers), but do not appear in the compiled form of the program.][实际使用中，面向完整规模程序设计语言的大多数编译器都避免在运行时携带标注：它们在类型检查期间（在更精细的编译器中，还有代码生成期间）被使用，但不出现在程序的编译形式中。]

#bi[In effect, programs are converted back to an untyped form before they are evaluated.][实际上，程序在被求值之前会被转换回无类型的形式。]

#bi[This style of semantics can be formalized using an erasure function mapping simply typed terms into the corresponding untyped terms.][这种风格的语义可以用一个擦除函数来形式化，它把简单类型的项映射为相应的无类型项。]

#thm("Definition", "定义", "9.5.1", "", "")

#bi[The erasure of a simply typed term $t$ is defined as follows:][简单类型项 $t$ 的擦除定义如下：]

#block(width: 100%, above: 0.7em, below: 0.7em)[
  #align(center)[
    #grid(columns: (auto, 16pt, auto), align: (right, center, left),
      [$"erase"(x)$], [$=$], [$x$],
      [$"erase"(lambda x : T_1 . t_2)$], [$=$], [$lambda x . "erase"(t_2)$],
      [$"erase"(t_1 t_2)$], [$=$], [$"erase"(t_1) "erase"(t_2)$],
    )
  ]
  #align(right)[□]
]

#p2[Of course, we expect that the two ways of presenting the semantics of the simply typed calculus actually coincide: it doesn't really matter whether we evaluate a typed term directly, or whether we erase it and evaluate the underlying untyped term.][当然，我们期望表述简单类型演算语义的这两种方式实际上是吻合的：无论是直接对一个带类型的项求值，还是先擦除它、再对底层无类型项求值，都没有什么实质区别。]

#bi[This expectation is formalized by the following theorem, summarized by the slogan “evaluation commutes with erasure” in the sense that these operations can be performed in either order—we reach the same term by evaluating and then erasing as we do by erasing and then evaluating:][这一期望由下面的定理形式化，并用口号「求值与擦除可交换」来概括——意思是这两种操作可以按任意顺序进行——先求值再擦除，与先擦除再求值，得到的是同一个项：]

#thm("Theorem", "定理", "9.5.2", "", "")

#bi[(1) If $t -> t'$ under the typed evaluation relation, then $"erase"(t) -> "erase"(t')$.][（1）若在带类型求值关系下 $t -> t'$，则 $"erase"(t) -> "erase"(t')$。]

#bi[(2) If $"erase"(t) -> m'$ under the typed evaluation relation, then there is a simply typed term $t'$ such that $t -> t'$ and $"erase"(t') = m'$. #h(1fr) □][（2）若在带类型求值关系下 $"erase"(t) -> m'$，则存在简单类型项 $t'$，使得 $t -> t'$ 且 $"erase"(t') = m'$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on evaluation derivations. #h(1fr) □][*证明：*对求值推导作直接归纳。#h(1fr) □]

#p2[Since the “compilation” we are considering here is so straightforward, Theorem 9.5.2 is obvious to the point of triviality.][由于我们这里考虑的「编译」如此直接，定理 9.5.2 显然到了近乎平凡的程度。]

#bi[For more interesting languages and more interesting compilers, however, it becomes a quite important property: it tells us that a “high-level” semantics, expressed directly in terms of the language that the programmer writes, coincides with an alternative, lower-level evaluation strategy actually used by an implementation of the language.][然而，对于更有意思的语言与更有意思的编译器，它就成了一条相当重要的性质：它告诉我们，直接用程序员所书写的语言表达的「高层」语义，与该语言某个实现实际采用的另一种更底层的求值策略是吻合的。]

#p2[Another interesting question arising from the erasure function is: Given an untyped lambda-term $m$, can we find a simply typed term $t$ that erases to $m$?][由擦除函数引出的另一个有意思的问题是：给定一个无类型 lambda 项 $m$，能否找到一个简单类型项 $t$，使得它擦除后得到 $m$？]

#thm("Definition", "定义", "9.5.3", "", "")

#bi[A term $m$ in the untyped lambda-calculus is said to be typable in λ→ if there are some simply typed term $t$, type $T$, and context $Gamma$ such that $"erase"(t) = m$ and $Gamma tack t : T$. #h(1fr) □][无类型 lambda 演算中的项 $m$ 称为在 $lambda_arrow.r$ 中可定型的，若存在某个简单类型项 $t$、类型 $T$ 与类型上下文 $Gamma$，使得 $"erase"(t) = m$ 且 $Gamma tack t : T$。#h(1fr) □]

#p2[We will return to this point in more detail in Chapter 22, when we consider the closely related topic of type reconstruction for λ→.][我们将在第 22 章更详细地回到这一点，届时会讨论与之密切相关的 $lambda_arrow.r$ 类型重构问题。]

#pagebreak(weak: true)

#sec("9.6", [Curry-Style vs. Church-Style], [Curry 风格与 Church 风格])

#bi[We have seen two different styles in which the semantics of the simply typed lambda-calculus can be formulated: as an evaluation relation defined directly on the syntax of the simply typed calculus, or as a compilation to an untyped calculus plus an evaluation relation on untyped terms.][我们已经看到表述简单类型 lambda 演算语义的两种不同风格：一是作为直接定义在简单类型演算语法上的求值关系；二是作为到无类型演算的编译，再加上无类型项上的求值关系。]

#bi[An important commonality of the two styles is that, in both, it makes sense to talk about the behavior of a term t, whether or not t is actually well typed.][这两种风格的一个重要共同点是：在两者中，谈论项 $t$ 的行为都是有意义的，无论 $t$ 实际上是否良类型。]

#bi[This form of language definition is often called Curry-style.][这种语言定义方式常被称为 Curry 风格。]

#bi[We first define the terms, then define a semantics showing how they behave, then give a type system that rejects some terms whose behaviors we don't like.][我们先定义项，再定义展示它们如何行为的语义，然后给出一个类型系统，拒绝掉一些我们不喜欢其行为的项。]

#bi[Semantics is prior to typing.][语义先于定型。]

#p2[A rather different way of organizing a language definition is to define terms, then identify the well-typed terms, then give semantics just to these.][另一种相当不同的语言定义组织方式是：先定义项，再挑出良类型的项，然后只对这些项给出语义。]

#bi[In these so-called Church-style systems, typing is prior to semantics: we never even ask the question “what is the behavior of an ill-typed term?”][在这些所谓的 Church 风格系统中，定型先于语义：我们根本不问「一个类型错误的项行为如何」这个问题。]

#bi[Indeed, strictly speaking, what we actually evaluate in Church-style systems is typing derivations, not terms.][确实，严格说来，我们在 Church 风格系统中真正求值的是定型推导，而不是项。]

#bi[(See §15.6 for an example of this.)][（这方面的例子见 §15.6。）]

#p2[Historically, implicitly typed presentations of lambda-calculi are often given in the Curry style, while Church-style presentations are common only for explicitly typed systems.][从历史上看，lambda 演算的隐式类型化表述常采用 Curry 风格，而 Church 风格表述只在显式类型化的系统中才常见。]

#bi[This has led to some confusion of terminology: “Church-style” is sometimes used when describing an explicitly typed syntax and “Curry-style” for implicitly typed.][这导致了一些术语上的混淆：有时用「Church 风格」描述显式类型化的语法，而用「Curry 风格」指隐式类型化。]

#sec("9.7", [Notes], [注记])

#bi[The simply typed lambda-calculus is studied in Hindley and Seldin (1986), and in even greater detail in Hindley's monograph (1997).][简单类型 lambda 演算在 Hindley 与 Seldin（1986）中有研究，在 Hindley 的专著（1997）中则有更为详尽的讨论。]

#epigraph[Well-typed programs cannot “go wrong.” #linebreak() —Robin Milner (1978)][「良类型的程序不会『出错』。」#linebreak() ——Robin Milner（1978）]
