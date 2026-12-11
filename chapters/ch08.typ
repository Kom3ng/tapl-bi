#import "../template.typ": *

#chapter("8", [Typed Arithmetic Expressions], [带类型的算术表达式])

#bi[In Chapter 3, we used a simple language of boolean and arithmetic expressions to introduce basic tools for the precise description of syntax and evaluation.][在第 3 章中，我们用一个由布尔表达式和算术表达式构成的简单语言，介绍了精确描述语法与求值的基本工具。]

#bi[We now return to this simple language and augment it with static types.][现在我们要回到这个简单的语言，为它加上静态类型。]

#bi[Again, the type system itself is nearly trivial, but it provides a setting in which to introduce concepts that will recur throughout the book.][同样，这个类型系统本身几乎是平凡的，但它提供了一个场景，用来引入那些将在全书中反复出现的概念。]

#sec("8.1", [Types], [类型])

#bi[Recall the syntax for arithmetic expressions:][回忆一下算术表达式的语法：]

#grammar((
  ([$t$], [$"true" | "false" | "if" t "then" t "else" t | 0 | "succ" t | "pred" t | "iszero" t$]),
  ([$v$], [$"true" | "false" | n v$]),
  ([$n v$], [$0 | "succ" n v$]),
))

#bi[We saw in Chapter 3 that evaluating a term can either result in a value ...][我们在第 3 章已经看到，对一个项求值，要么得到一个值 ……]

#bi[... or else get stuck at some stage, by reaching a term like $"pred false"$, for which no evaluation rule applies.][…… 要么在某个阶段停滞下来，得到一个像 $"pred false"$ 这样的项，没有任何求值规则适用于它。]

#bi[Stuck terms correspond to meaningless or erroneous programs. We would therefore like to be able to tell, without actually evaluating a term, that its evaluation will definitely not get stuck. To do this, we need to be able to distinguish between terms whose result will be a numeric value (since these are the only ones that should appear as arguments to $"pred"$, $"succ"$, and $"iszero"$) and terms whose result will be a boolean (since only these should appear as the guard of a conditional). We introduce two types, $"Nat"$ and $"Bool"$, for classifying terms in this way. The metavariables $S$, $T$, $U$, etc. will be used throughout the book to range over types.][
  停滞的项对应无意义或有错误的程序。因此我们希望做到：不必真正求值，就能判断一个项的求值肯定不会停滞。为此，我们需要区分哪些项的结果会是数值（只有它们才应作为 $"pred"$、$"succ"$ 与 $"iszero"$ 的参数），哪些项的结果会是布尔值（只有它们才应作为条件表达式的守卫）。我们引入两个类型 $"Nat"$ 与 $"Bool"$，用来对项作这种分类。全书将用元变量 $S$、$T$、$U$ 等来代表类型。
]

#p2[Saying that “a term $t$ has type $T$” (or “$t$ belongs to $T$,” or “$t$ is an element of $T$”) means that $t$ “obviously” evaluates to a value of the appropriate form—where by “obviously” we mean that we can see this statically, without doing any evaluation of $t$. For example, the term $"if true then false else true"$ has type $"Bool"$, while $"pred (succ (pred (succ 0)))"$ has type $"Nat"$. However, our analysis of the types of terms will be conservative, making use only of static information. This means that we will not be able to conclude that terms like $"if (iszero 0) then 0 else false"$ or even $"if true then 0 else false"$ have any type at all, even though their evaluation does not, in fact, get stuck.][
  说「项 $t$ 具有类型 $T$」（或「$t$ 属于 $T$」「$t$ 是 $T$ 的元素」），意思是 $t$「显然」会求值成一个形式恰当的值——这里的「显然」是指我们能在不求值 $t$ 的情况下静态地看出这一点。例如，项 $"if true then false else true"$ 具有类型 $"Bool"$，而 $"pred (succ (pred (succ 0)))"$ 具有类型 $"Nat"$。不过，我们对项的类型分析是保守的，只利用静态信息。这意味着，像 $"if (iszero 0) then 0 else false"$，甚至 $"if true then 0 else false"$ 这样的项，我们将无法断定它们具有任何类型，尽管事实上它们的求值并不会停滞。
]

#sec("8.2", [The Typing Relation], [定型关系])

#bi[The typing relation for arithmetic expressions, written “$t : T$”, is defined by a set of inference rules assigning types to terms, summarized in Figures 8-1 and 8-2. As in Chapter 3, we give the rules for booleans and those for numbers in two different figures, since later on we will sometimes want to refer to them separately.][
  算术表达式的定型关系写作「$t : T$」，由一组为项赋予类型的推理规则定义，汇总于图 8-1 与图 8-2。与第 3 章一样，我们把布尔部分的规则与数值部分的规则放在两张不同的图里，因为后面有时会需要分别引用它们。
]

#p2[The rules $"T-True"$ and $"T-False"$ in Figure 8-1 assign the type $"Bool"$ to the boolean constants $"true"$ and $"false"$. Rule $"T-If"$ assigns a type to a conditional expression based on the types of its subexpressions: the guard $t_1$ must evaluate to a boolean, while $t_2$ and $t_3$ must both evaluate to values of the same type. The two uses of the single metavariable $T$ express the constraint that the result of the $"if"$ is the type of the then- and else-branches, and that this may be any type (either $"Nat"$ or $"Bool"$ or, when we get to calculi with more interesting sets of types, any other type).][
  图 8-1 中的规则 $"T-True"$ 与 $"T-False"$ 把类型 $"Bool"$ 赋给布尔常量 $"true"$ 与 $"false"$。规则 $"T-If"$ 依据各子表达式的类型为条件表达式赋予类型：守卫 $t_1$ 必须求值为布尔值，而 $t_2$ 与 $t_3$ 必须都求值为同一类型的值。同一个元变量 $T$ 的两次使用表达了这样的约束：$"if"$ 的结果类型就是 then 分支与 else 分支的类型，且该类型可以是任意类型（$"Nat"$ 或 $"Bool"$，或者当我们进入类型集合更有意思的演算时，任何其他类型）。
]

#p2[The rules for numbers in Figure 8-2 have a similar form. $"T-Zero"$ gives the type $"Nat"$ to the constant $0$. $"T-Succ"$ gives a term of the form $"succ"$ $t_1$ the type $"Nat"$, as long as $t_1$ has type $"Nat"$. Likewise, $"T-Pred"$ and $"T-IsZero"$ say that $"pred"$ yields a $"Nat"$ when its argument has type $"Nat"$ and $"iszero"$ yields a $"Bool"$ when its argument has type $"Nat"$.][
  图 8-2 中关于数值的规则形式类似。$"T-Zero"$ 把类型 $"Nat"$ 赋给常量 $0$。只要 $t_1$ 具有类型 $"Nat"$，$"T-Succ"$ 就把形如 $"succ"$ $t_1$ 的项赋予类型 $"Nat"$。同样，$"T-Pred"$ 与 $"T-IsZero"$ 说明：当参数具有类型 $"Nat"$ 时，$"pred"$ 得到 $"Nat"$，而 $"iszero"$ 得到 $"Bool"$。
]

#fig("assets/fig_p115_0.png", [Figure 8-1: Typing rules for booleans (B)], [图 8-1：布尔值的定型规则（B）], 100)

#fig("assets/fig_p115_1.png", [Figure 8-2: Typing rules for numbers (NB)], [图 8-2：数值的定型规则（NB）], 100)

#thm("Definition", "定义", "8.2.1", "", "")

#bi[Formally, the typing relation for arithmetic expressions is the smallest binary relation between terms and types satisfying all instances of the rules in Figures 8-1 and 8-2. A term $t$ is typable (or well typed) if there is some $T$ such that $t : T$.][
  形式地说，算术表达式的定型关系是项与类型之间满足图 8-1 与图 8-2 中所有规则实例的最小二元关系。若存在某个 $T$ 使得 $t : T$，则称项 $t$ 是可定型的（或良类型的）。
]

#p2[When reasoning about the typing relation, we will often make statements like “If a term of the form $"succ"$ $t_1$ has any type at all, then it has type $"Nat"$.” The following lemma gives us a compendium of basic statements of this form, each following immediately from the shape of the corresponding typing rule.][
  在推理定型关系时，我们常会作这样的陈述：「若形如 $"succ"$ $t_1$ 的项具有任何类型，那么它具有类型 $"Nat"$。」下面的引理给出这类基本陈述的汇总，每一条都直接来自相应定型规则的形状。
]

#thm("Lemma", "引理", "8.2.2", [Inversion of the typing relation], [定型关系的反演])

#bi[(1) If $"true"$ : $R$, then $R = "Bool"$. (2) If $"false"$ : $R$, then $R = "Bool"$. (3) If $"if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$ : $R$, then $t_1 : "Bool"$, $t_2 : R$, and $t_3 : R$. (4) If $0 : R$, then $R = "Nat"$. (5) If $"succ"$ $t_1$ : $R$, then $R = "Nat"$ and $t_1 : "Nat"$. (6) If $"pred"$ $t_1$ : $R$, then $R = "Nat"$ and $t_1 : "Nat"$. (7) If $"iszero"$ $t_1$ : $R$, then $R = "Bool"$ and $t_1 : "Nat"$.][
  （1）若 $"true"$ : $R$，则 $R = "Bool"$。（2）若 $"false"$ : $R$，则 $R = "Bool"$。（3）若 $"if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$ : $R$，则 $t_1 : "Bool"$、$t_2 : R$ 且 $t_3 : R$。（4）若 $0 : R$，则 $R = "Nat"$。（5）若 $"succ"$ $t_1$ : $R$，则 $R = "Nat"$ 且 $t_1 : "Nat"$。（6）若 $"pred"$ $t_1$ : $R$，则 $R = "Nat"$ 且 $t_1 : "Nat"$。（7）若 $"iszero"$ $t_1$ : $R$，则 $R = "Bool"$ 且 $t_1 : "Nat"$。
]

#bi[*Proof:* Immediate from the definition of the typing relation. #h(1fr) □][*证明：*直接由定型关系的定义可得。#h(1fr) □]

#p2[The inversion lemma is sometimes called the generation lemma for the typing relation, since, given a valid typing statement, it shows how a proof of this statement could have been generated. The inversion lemma leads directly to a recursive algorithm for calculating the types of terms, since it tells us, for a term of each syntactic form, how to calculate its type (if it has one) from the types of its subterms. We will return to this point in detail in Chapter 9.][
  反演引理有时也被称为定型关系的生成引理，因为给定一个有效的定型陈述，它说明了该陈述的证明可以如何生成。反演引理直接给出一个计算项类型的递归算法，因为它告诉我们：对每一种语法形式的项，如何由子项的类型计算它的类型（如果它有类型的话）。我们将在第 9 章详细回到这一点。
]

#bi[#text(weight: "bold")[Exercise 8.2.3 [« 3]]: Prove that every subterm of a well-typed term is well typed. #h(1fr) □][#text(weight: "bold")[练习 8.2.3 [« 3]]：证明良类型项的每个子项都是良类型的。#h(1fr) □]

#p2[In §3.5 we introduced the concept of evaluation derivations. Similarly, a typing derivation is a tree of instances of the typing rules. Each pair $(t, T)$ in the typing relation is justified by a typing derivation with conclusion $t : T$.][
  在 §3.5 中我们引入了求值推导的概念。类似地，定型推导是定型规则实例构成的一棵树。定型关系中的每一对 $(t, T)$ 都由一个结论为 $t : T$ 的定型推导所证成。
]

#bi[For example, here is the derivation tree for the typing statement “$"if iszero 0 then 0 else pred 0" : "Nat"$”:][例如，下面是定型陈述「$"if iszero 0 then 0 else pred 0" : "Nat"$」的推导树：]

#rule-box(
  label: "T-If",
  premises: (
    ([$0 : "Nat"$ #h(2pt) $"T-Zero"$], [$0 : "Nat"$ #h(2pt) $"T-Zero"$]),
    ([$"iszero 0" : "Bool"$ #h(2pt) $"T-IsZero"$], [$0 : "Nat"$ #h(2pt) $"T-Zero"$]),
    ([$"pred 0" : "Nat"$ #h(2pt) $"T-Pred"$],),
  ),
  conclusion: ([$"if iszero 0 then 0 else pred 0" : "Nat"$],),
)

#p2[In other words, statements are formal assertions about the typing of programs, typing rules are implications between statements, and derivations are deductions based on typing rules.][
  换句话说，陈述是关于程序定型的正式断言，定型规则是陈述之间的蕴含，而推导是基于定型规则的演绎。
]

#thm("Theorem", "定理", "8.2.4", [Uniqueness of Types], [类型的唯一性])

#bi[Each term $t$ has at most one type. That is, if $t$ is typable, then its type is unique. Moreover, there is just one derivation of this typing built from the inference rules in Figures 8-1 and 8-2. #h(1fr) □][
  每个项 $t$ 至多具有一个类型。也就是说，若 $t$ 可定型，则其类型唯一。此外，由图 8-1 与 8-2 中的推理规则构造出的该定型的推导也只有一个。#h(1fr) □
]

#bi[*Proof:* Straightforward structural induction on $t$, using the appropriate clause of the inversion lemma (plus the induction hypothesis) for each case. #h(1fr) □][
  *证明：*对 $t$ 作直接的结构归纳，每种情形使用反演引理中相应的子句（加上归纳假设）。#h(1fr) □
]

#p2[In the simple type system we are dealing with in this chapter, every term has a single type (if it has any type at all), and there is always just one derivation tree witnessing this fact. Later on—e.g., when we get to type systems with subtyping in Chapter 15—both of these properties will be relaxed: a single term may have many types, and there may in general be many ways of deriving the statement that a given term has a given type.][
  在本章处理的简单类型系统中，每个项（若具有类型）只有一个类型，且证成这一事实的推导树也总是唯一。后面——例如第 15 章处理带子类型化的类型系统时——这两条性质都会被放宽：同一个项可以具有多个类型，而「给定项具有给定类型」这一陈述通常也可能有多种推导方式。
]

#p2[Properties of the typing relation will often be proved by induction on derivation trees, just as properties of the evaluation relation are typically proved by induction on evaluation derivations. We will see many examples of induction on typing derivations, beginning in the next section.][
  定型关系的性质常常通过对推导树作归纳来证明，正如求值关系的性质通常通过对求值推导作归纳来证明一样。从下一节开始，我们会看到许多对定型推导作归纳的例子。
]

#sec("8.3", [Safety = Progress + Preservation], [类型安全 = 可进性 + 维型性])

#bi[The most basic property of this type system or any other is safety (also called soundness): well-typed terms do not “go wrong.” We have already chosen how to formalize what it means for a term to go wrong: it means reaching a “stuck state” (Definition 3.5.15) that is not designated as a final value but where the evaluation rules do not tell us what to do next. What we want to know, then, is that well-typed terms do not get stuck. We show this in two steps, commonly known as the progress and preservation theorems.][
  这个类型系统（以及任何其他类型系统）最基本的性质是类型安全（也称可靠性）：良类型的项不会「出错」。我们已经选定了「项出错」的形式化含义：它到达一个「停滞状态」（定义 3.5.15），该状态既未被指定为最终值，求值规则也不再告诉我们下一步该做什么。于是我们想知道的是：良类型的项不会停滞。我们分两步说明这一点，即通常所说的可进性与维型性定理。
]

#bi[*Progress:* A well-typed term is not stuck (either it is a value or it can take a step according to the evaluation rules).][
  *可进性：*良类型的项不会停滞（它要么是一个值，要么可以按求值规则走一步）。
]

#bi[*Preservation:* If a well-typed term takes a step of evaluation, then the resulting term is also well typed. These properties together tell us that a well-typed term can never reach a stuck state during evaluation.][
  *维型性：*若良类型的项走一步求值，则所得项仍是良类型的。这两条性质合起来告诉我们：良类型的项在求值过程中永远不会到达停滞状态。
]

#p2[For the proof of the progress theorem, it is convenient to record a couple of facts about the possible shapes of the canonical forms of types $"Bool"$ and $"Nat"$ (i.e., the well-typed values of these types).][
  为了证明可进性定理，先记录两条关于类型 $"Bool"$ 与 $"Nat"$ 的典范形式（即这些类型的良类型值）可能形状的事实，会比较方便。
]

#thm("Lemma", "引理", "8.3.1", [Canonical Forms], [典范形式])

#bi[(1) If $v$ is a value of type $"Bool"$, then $v$ is either $"true"$ or $"false"$. (2) If $v$ is a value of type $"Nat"$, then $v$ is a numeric value according to the grammar in Figure 3-2. #h(1fr) □][
  （1）若 $v$ 是类型 $"Bool"$ 的值，则 $v$ 要么是 $"true"$，要么是 $"false"$。（2）若 $v$ 是类型 $"Nat"$ 的值，则按图 3-2 的语法，$v$ 是一个数值。#h(1fr) □
]

#bi[*Proof:* For part (1), according to the grammar in Figures 3-1 and 3-2, values in this language can have four forms: $"true"$, $"false"$, $0$, and $"succ"$ $n v$, where $n v$ is a numeric value. The first two cases give us the desired result immediately. The last two cannot occur, since we assumed that $v$ has type $"Bool"$ and cases 4 and 5 of the inversion lemma tell us that $0$ and $"succ"$ $n v$ can have only type $"Nat"$, not $"Bool"$. Part (2) is similar. #h(1fr) □][
  *证明：*对于第（1）部分，按图 3-1 与 3-2 的语法，本语言中的值有四种形式：$"true"$、$"false"$、$0$ 和 $"succ"$ $n v$，其中 $n v$ 是数值。前两种情形立刻给出所需结论。后两种情形不可能出现，因为我们假定 $v$ 具有类型 $"Bool"$，而反演引理的第 4、5 条告诉我们 $0$ 与 $"succ"$ $n v$ 只能具有类型 $"Nat"$，不能是 $"Bool"$。第（2）部分类似。#h(1fr) □
]

#thm("Theorem", "定理", "8.3.2", [Progress], [可进性])

#bi[Suppose $t$ is a well-typed term (that is, $t : T$ for some $T$). Then either $t$ is a value or else there is some $t'$ with $t -> t'$. #h(1fr) □][
  设 $t$ 是良类型的项（即对某个 $T$ 有 $t : T$）。那么 $t$ 要么是值，要么存在某个 $t'$ 使得 $t -> t'$。#h(1fr) □
]

#bi[*Proof:* By induction on a derivation of $t : T$. The $"T-True"$, $"T-False"$, and $"T-Zero"$ cases are immediate, since $t$ in these cases is a value. For the other cases, we argue as follows.][
  *证明：*对 $t : T$ 的推导作归纳。$"T-True"$、$"T-False"$ 与 $"T-Zero"$ 三种情形是直接的，因为此时 $t$ 是值。其余情形论证如下。
]

#bi[*Case* $"T-If"$: $t = "if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$, with $t_1 : "Bool"$, $t_2 : T$, $t_3 : T$. By the induction hypothesis, either $t_1$ is a value or else there is some $t'_1$ such that $t_1 -> t'_1$. If $t_1$ is a value, then the canonical forms lemma (8.3.1) assures us that it must be either $"true"$ or $"false"$, in which case either $"E-IfTrue"$ or $"E-IfFalse"$ applies to $t$. On the other hand, if $t_1 -> t'_1$, then, by $"T-If"$, $t -> "if"$ $t'_1$ $"then"$ $t_2$ $"else"$ $t_3$.][
  *情形* $"T-If"$：$t = "if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$，且 $t_1 : "Bool"$、$t_2 : T$、$t_3 : T$。由归纳假设，$t_1$ 要么是值，要么存在某个 $t'_1$ 使得 $t_1 -> t'_1$。若 $t_1$ 是值，则由典范形式引理（8.3.1）可知它必为 $"true"$ 或 $"false"$，此时 $"E-IfTrue"$ 或 $"E-IfFalse"$ 适用于 $t$。反之，若 $t_1 -> t'_1$，则由 $"T-If"$ 得 $t -> "if"$ $t'_1$ $"then"$ $t_2$ $"else"$ $t_3$。
]

#bi[*Case* $"T-Succ"$: $t = "succ"$ $t_1$, with $t_1 : "Nat"$. By the induction hypothesis, either $t_1$ is a value or else there is some $t'_1$ such that $t_1 -> t'_1$. If $t_1$ is a value, then, by the canonical forms lemma, it must be a numeric value, in which case so is $t$. On the other hand, if $t_1 -> t'_1$, then, by $"E-Succ"$, $"succ"$ $t_1 -> "succ"$ $t'_1$.][
  *情形* $"T-Succ"$：$t = "succ"$ $t_1$，且 $t_1 : "Nat"$。由归纳假设，$t_1$ 要么是值，要么存在某个 $t'_1$ 使得 $t_1 -> t'_1$。若 $t_1$ 是值，则由典范形式引理它必是数值，此时 $t$ 也是数值。反之，若 $t_1 -> t'_1$，则由 $"E-Succ"$ 得 $"succ"$ $t_1 -> "succ"$ $t'_1$。
]

#bi[*Case* $"T-Pred"$: $t = "pred"$ $t_1$, with $t_1 : "Nat"$. By the induction hypothesis, either $t_1$ is a value or else there is some $t'_1$ such that $t_1 -> t'_1$. If $t_1$ is a value, then, by the canonical forms lemma, it must be a numeric value, i.e., either $0$ or $"succ"$ $n v_1$ for some $n v_1$, and one of the rules $"E-PredZero"$ or $"E-PredSucc"$ applies to $t$. On the other hand, if $t_1 -> t'_1$, then, by $"E-Pred"$, $"pred"$ $t_1 -> "pred"$ $t'_1$.][
  *情形* $"T-Pred"$：$t = "pred"$ $t_1$，且 $t_1 : "Nat"$。由归纳假设，$t_1$ 要么是值，要么存在某个 $t'_1$ 使得 $t_1 -> t'_1$。若 $t_1$ 是值，则由典范形式引理它必是数值，即 $0$ 或某个 $n v_1$ 的 $"succ"$ $n v_1$，此时 $"E-PredZero"$ 或 $"E-PredSucc"$ 之一适用于 $t$。反之，若 $t_1 -> t'_1$，则由 $"E-Pred"$ 得 $"pred"$ $t_1 -> "pred"$ $t'_1$。
]

#bi[*Case* $"T-IsZero"$: $t = "iszero"$ $t_1$, with $t_1 : "Nat"$. Similar. #h(1fr) □][
  *情形* $"T-IsZero"$：$t = "iszero"$ $t_1$，且 $t_1 : "Nat"$。类似。#h(1fr) □
]

#bi[The proof that types are preserved by evaluation is also quite straightforward for this system.][对这个系统来说，证明类型在求值下保持不变也相当直接。]

#thm("Theorem", "定理", "8.3.3", [Preservation], [维型性])

#bi[If $t : T$ and $t -> t'$, then $t' : T$. #h(1fr) □][若 $t : T$ 且 $t -> t'$，则 $t' : T$。#h(1fr) □]

#bi[*Proof:* By induction on a derivation of $t : T$. At each step of the induction, we assume that the desired property holds for all subderivations (i.e., that if $s : S$ and $s -> s'$, then $s' : S$, whenever $s : S$ is proved by a subderivation of the present one) and proceed by case analysis on the final rule in the derivation. (We show only a subset of the cases; the others are similar.)][
  *证明：*对 $t : T$ 的推导作归纳。在归纳的每一步，我们假定所需性质对所有子推导成立（即：若 $s : S$ 且 $s -> s'$，则 $s' : S$，只要 $s : S$ 是由当前推导的子推导证明的），然后对推导中最后使用的规则作情形分析。（我们只展示部分情形，其余类似。）
]

#bi[*Case* $"T-True"$: $t = "true"$, $T = "Bool"$. If the last rule in the derivation is $"T-True"$, then we know from the form of this rule that $t$ must be the constant $"true"$ and $T$ must be $"Bool"$. But then $t$ is a value, so it cannot be the case that $t -> t'$ for any $t'$, and the requirements of the theorem are vacuously satisfied.][
  *情形* $"T-True"$：$t = "true"$，$T = "Bool"$。若推导中最后一条规则是 $"T-True"$，则由该规则的形式可知 $t$ 必为常量 $"true"$，$T$ 必为 $"Bool"$。但此时 $t$ 是值，故不存在任何 $t'$ 使得 $t -> t'$，定理的要求空洞地成立。
]

#bi[*Case* $"T-If"$: $t = "if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$, with $t_1 : "Bool"$, $t_2 : T$, $t_3 : T$. If the last rule in the derivation is $"T-If"$, then we know from the form of this rule that $t$ must have the form $"if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$, for some $t_1$, $t_2$, and $t_3$. We must also have subderivations with conclusions $t_1 : "Bool"$, $t_2 : T$, and $t_3 : T$. Now, looking at the evaluation rules with $"if"$ on the left-hand side (Figure 3-1), we find that there are three rules by which $t -> t'$ can be derived: $"E-IfTrue"$, $"E-IfFalse"$, and $"E-If"$. We consider each case separately (omitting the $"E-False"$ case, which is similar to $"E-True"$).][
  *情形* $"T-If"$：$t = "if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$，且 $t_1 : "Bool"$、$t_2 : T$、$t_3 : T$。若推导中最后一条规则是 $"T-If"$，则由该规则的形式可知 $t$ 必形如 $"if"$ $t_1$ $"then"$ $t_2$ $"else"$ $t_3$。我们还必须有结论为 $t_1 : "Bool"$、$t_2 : T$、$t_3 : T$ 的子推导。现在看左侧为 $"if"$ 的求值规则（图 3-1），可知 $t -> t'$ 可由三条规则导出：$"E-IfTrue"$、$"E-IfFalse"$ 与 $"E-If"$。我们分别讨论（略去与 $"E-True"$ 类似的 $"E-False"$ 情形）。
]

#bi[*Subcase* $"E-IfTrue"$: $t_1 = "true"$, $t' = t_2$. If $t -> t'$ is derived using $"E-IfTrue"$, then from the form of this rule we see that $t_1$ must be $"true"$ and the resulting term $t'$ is the second subexpression $t_2$. This means we are finished, since we know (by the assumptions of the $"T-If"$ case) that $t_2 : T$, which is what we need.][
  *子情形* $"E-IfTrue"$：$t_1 = "true"$，$t' = t_2$。若 $t -> t'$ 由 $"E-IfTrue"$ 导出，则由该规则的形式可见 $t_1$ 必为 $"true"$，所得项 $t'$ 就是第二个子表达式 $t_2$。这正是我们所需的，因为（由 $"T-If"$ 情形的假设）已知 $t_2 : T$。
]

#bi[*Subcase* $"E-If"$: $t_1 -> t'_1$, $t' = "if"$ $t'_1$ $"then"$ $t_2$ $"else"$ $t_3$. From the assumptions of the $"T-If"$ case, we have a subderivation of the original typing derivation whose conclusion is $t_1 : "Bool"$. We can apply the induction hypothesis to this subderivation, obtaining $t'_1 : "Bool"$. Combining this with the facts (from the assumptions of the $"T-If"$ case) that $t_2 : T$ and $t_3 : T$, we can apply rule $"T-If"$ to conclude that $"if"$ $t'_1$ $"then"$ $t_2$ $"else"$ $t_3 : T$, that is $t' : T$.][
  *子情形* $"E-If"$：$t_1 -> t'_1$，$t' = "if"$ $t'_1$ $"then"$ $t_2$ $"else"$ $t_3$。由 $"T-If"$ 情形的假设，我们有一个结论为 $t_1 : "Bool"$ 的原子推导的子推导。对该子推导应用归纳假设，得到 $t'_1 : "Bool"$。把它与（$"T-If"$ 情形的假设）$t_2 : T$、$t_3 : T$ 结合起来，应用规则 $"T-If"$ 即可断定 $"if"$ $t'_1$ $"then"$ $t_2$ $"else"$ $t_3 : T$，即 $t' : T$。
]

#bi[*Case* $"T-Zero"$: $t = 0$, $T = "Nat"$. Can't happen (for the same reasons as $"T-True"$ above).][
  *情形* $"T-Zero"$：$t = 0$，$T = "Nat"$。不可能发生（理由同上面的 $"T-True"$）。
]

#bi[*Case* $"T-Succ"$: $t = "succ"$ $t_1$, $T = "Nat"$, with $t_1 : "Nat"$. By inspecting the evaluation rules in Figure 3-2, we see that there is just one rule, $"E-Succ"$, that can be used to derive $t -> t'$. The form of this rule tells us that $t_1 -> t'_1$. Since we also know $t_1 : "Nat"$, we can apply the induction hypothesis to obtain $t'_1 : "Nat"$, from which we obtain $"succ"$ $t'_1 : "Nat"$, i.e., $t' : T$, by applying rule $"T-Succ"$. #h(1fr) □][
  *情形* $"T-Succ"$：$t = "succ"$ $t_1$，$T = "Nat"$，且 $t_1 : "Nat"$。查看图 3-2 的求值规则可知，只有一条规则 $"E-Succ"$ 可用来导出 $t -> t'$。该规则的形式告诉我们 $t_1 -> t'_1$。既然还知道 $t_1 : "Nat"$，应用归纳假设得到 $t'_1 : "Nat"$，再由规则 $"T-Succ"$ 得到 $"succ"$ $t'_1 : "Nat"$，即 $t' : T$。#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 8.3.4 [« « 3]]: Restructure this proof so that it goes by induction on evaluation derivations rather than typing derivations. #h(1fr) □][#text(weight: "bold")[练习 8.3.4 [« « 3]]：请重新组织上述证明，使其通过对求值推导而非定型推导作归纳。#h(1fr) □]

#p2[The preservation theorem is often called subject reduction (or subject evaluation)—the intuition being that a typing statement $t : T$ can be thought of as a sentence, “$t$ has type $T$.” The term $t$ is the subject of this sentence, and the subject reduction property then says that the truth of the sentence is preserved under reduction of the subject.][
  维型性定理常被称为主语归约（或主语求值）——直观上，定型陈述 $t : T$ 可以看作一句话：「$t$ 具有类型 $T$。」项 $t$ 是这句话的主语，而主语归约性质说的就是：这句话的真值在主语归约下保持不变。
]

#p2[Unlike uniqueness of types, which holds in some type systems and not in others, progress and preservation will be basic requirements for all of the type systems that we consider.][
  与类型的唯一性（它在某些类型系统中成立、在另一些中不成立）不同，可进性与维型性将是我们所考虑的所有类型系统的基本要求。
]

#bi[#text(weight: "bold")[Exercise 8.3.5 [«]]: The evaluation rule $"E-PredZero"$ (Figure 3-2) is a bit counterintuitive: we might feel that it makes more sense for the predecessor of zero to be undefined, rather than being defined to be zero. Can we achieve this simply by removing the rule from the definition of single-step evaluation? #h(1fr) □][
  #text(weight: "bold")[练习 8.3.5 [«]]：求值规则 $"E-PredZero"$（图 3-2）有点反直觉：我们可能觉得，把零的前驱定义为未定义，比定义为零更合理。能否简单地通过从单步求值的定义中删去该规则来做到这一点？#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 8.3.6 [« «, Recommended]]: Having seen the subject reduction property, it is reasonable to wonder whether the opposite property—subject expansion—also holds. Is it always the case that, if $t -> t'$ and $t' : T$, then $t : T$? If so, prove it. If not, give a counterexample. #h(1fr) □][
  #text(weight: "bold")[练习 8.3.6 [« «，推荐]]：看过主语归约性质之后，自然会想：相反的性质——主语扩张——是否也成立？是否总有：若 $t -> t'$ 且 $t' : T$，则 $t : T$？若成立，请证明；若不成立，请给出反例。#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 8.3.7 [Recommended, « «]]: Suppose our evaluation relation is defined in the big-step style, as in Exercise 3.5.17. How should the intuitive property of type safety be formalized? #h(1fr) □][
  #text(weight: "bold")[练习 8.3.7［推荐，« «］]：假设我们的求值关系按大步风格定义（如练习 3.5.17）。类型安全这一直观性质应如何形式化？#h(1fr) □
]

#bi[#text(weight: "bold")[Exercise 8.3.8 [Recommended, « «]]: Suppose our evaluation relation is augmented with rules for reducing nonsensical terms to an explicit $"wrong"$ state, as in Exercise 3.5.16. Now how should type safety be formalized? #h(1fr) □][
  #text(weight: "bold")[练习 8.3.8［推荐，« «］]：假设我们的求值关系像练习 3.5.16 那样，增加了把无意义项归约到显式 $"wrong"$ 状态的规则。此时类型安全应如何形式化？#h(1fr) □
]

#epigraph[The road from untyped to typed universes has been followed many times, in many different fields, and largely for the same reasons. — Luca Cardelli and Peter Wegner (1985)][
  从无类型宇宙走向类型化宇宙这条路，已在许多不同领域被走过许多次，且多半出于相同的理由。—— Luca Cardelli 与 Peter Wegner（1985）
]
