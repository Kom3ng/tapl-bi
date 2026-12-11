#import "../template.typ": *

#chapter("16", [Metatheory of Subtyping], [子类型化的元理论])

#p2[The definition in the previous chapter of the simply typed lambda-calculus with subtyping is not immediately suitable for implementation.][上一章给出的带子类型化的简单类型 lambda 演算的定义，并不直接适合用来实现。]

#bi[Unlike the other calculi we have seen, the rules of this system are not syntax directed—they cannot just be “read from bottom to top” to yield a typechecking algorithm.][与我们见过的其他演算不同，这个系统的规则不是语法导向的——它们不能直接「从下往上读」就得到一个类型检查算法。]

#bi[The main culprits are the rules of subsumption ($"T-Sub"$) in the typing relation and transitivity ($"S-Trans"$) in the subtype relation.][罪魁祸首是定型关系中的包含规则（$"T-Sub"$）与子类型关系中的传递性规则（$"S-Trans"$）。]

#p2[The reason $"T-Sub"$ is problematic is that the term in its conclusion is specified as a bare metavariable $t$:][$"T-Sub"$ 之所以有问题，是因为它结论中的项被指定为一个光秃秃的元变量 $t$：]

#rule-box(
  label: "T-Sub",
  premises: (([$Gamma tack t : S$], [$S <: T$]),),
  conclusion: (([$Gamma tack t : T$],),),
)

#p2[Every other typing rule specifies a term of some specific form—$"T-Abs"$ applies only to lambda-abstractions, $"T-Var"$ only to variables, etc.—while $"T-Sub"$ can be applied to any kind of term.][其他每条定型规则都规定了某种特定形式的项——$"T-Abs"$ 只适用于 lambda 抽象，$"T-Var"$ 只适用于变量，等等——而 $"T-Sub"$ 可以应用于任何种类的项。]

#bi[This means that, if we are given a term $t$ whose type we are trying to calculate, it will always be possible to apply either $"T-Sub"$ or the other rule whose conclusion matches the shape of $t$.][这意味着，给定一个我们正试图计算其类型的项 $t$，我们总可以应用 $"T-Sub"$，或者应用其结论与 $t$ 的形状相匹配的那条规则。]

#bi[$"S-Trans"$ is problematic for the same reason—its conclusion overlaps with the conclusions of all the other rules.][$"S-Trans"$ 出于同样的理由也有问题——它的结论与所有其他规则的结论都重叠。]

#rule-box(
  label: "S-Trans",
  premises: (([$S <: U$], [$U <: T$]),),
  conclusion: (([$S <: T$],),),
)

#p2[Since $S$ and $T$ are bare metavariables, we can potentially use $"S-Trans"$ as the final rule in a derivation of any subtyping statement.][由于 $S$ 与 $T$ 是光秃秃的元变量，我们有可能把 $"S-Trans"$ 用作任何子类型陈述之推导的最后一条规则。]

#bi[Thus, a naive “bottom to top” implementation of the subtyping rules would never know whether to try using this rule or whether to try another rule whose more specific conclusion also matches the two types whose membership in the subtype relation we are trying to check.][于是，一个朴素的「从下往上」的子类型规则实现，永远无法知道是该尝试用这条规则，还是该尝试另一条规则——后者的结论更具体，但也同样匹配我们正要检查其子类型关系归属的那两个类型。]

#p2[There is one other problem with $"S-Trans"$.][$"S-Trans"$ 还有一个问题。]

#bi[Both of its premises mention the metavariable $U$, which does not appear in the conclusion.][它的两个前提都提到了元变量 $U$，而 $U$ 并不出现在结论中。]

#bi[If we read the rule naively from bottom to top, it says that we should guess a type $U$ and then attempt to show that $S <: U$ and $U <: T$.][若朴素地从下往上读这条规则，它说的是：我们应当先猜一个类型 $U$，然后设法证明 $S <: U$ 与 $U <: T$。]

#bi[Since there are an infinite number of $U$'s that we could guess, this strategy has little hope of success.][由于可猜的 $U$ 有无穷多个，这种策略几乎没有成功的希望。]

#p2[The $"S-Refl"$ rule also overlaps the conclusions of the other subtyping rules.][$"S-Refl"$ 规则也与子类型关系其他规则的结论重叠。]

#bi[This is less severe than the problems with $"T-Sub"$ and $"S-Trans"$: the reflexivity rule has no premises, so if it matches a subtyping statement we are trying to prove, we can succeed immediately.][这不如 $"T-Sub"$ 与 $"S-Trans"$ 的问题严重：自反规则没有前提，所以如果它匹配我们正试图证明的子类型陈述，我们立刻就能成功。]

#bi[Still, it is another reason why the rules are not syntax directed.][尽管如此，它仍是这些规则并非语法导向的又一个理由。]

#p2[The solution to all of these problems is to replace the ordinary (or declarative) subtyping and typing relations by two new relations, called the algorithmic subtyping and algorithmic typing relations, whose sets of inference rules are syntax directed.][所有这些问题的解决办法，是把通常的（或称声明式的）子类型关系与定型关系换成两个新关系，即算法化子类型关系与算法化定型关系，它们的推理规则集合是语法导向的。]

#bi[We then justify this switch by showing that the original subtyping and typing relations actually coincide with the algorithmic presentations: the statement $S <: T$ is derivable from the algorithmic subtyping rules iff it is derivable from the declarative rules, and a term is typable by the algorithmic typing rules iff it is typable under the declarative rules.][然后我们通过证明原来的子类型关系与定型关系实际上与算法化表述相重合，来为这一替换提供依据：陈述 $S <: T$ 可从算法化子类型规则导出，当且仅当它可从声明式规则导出；而一个项可由算法化定型规则定型，当且仅当它在声明式规则下可定型。]

#p2[We develop the algorithmic subtype relation in §16.1 and the algorithmic typing relation in §16.2.][我们在 §16.1 建立算法化子类型关系，在 §16.2 建立算法化定型关系。]

#bi[§16.3 addresses the special typechecking problems of multi-branch constructs like $"if" ... "then" ... "else"$, which require additional structure (the existence of least upper bounds, or joins, in the subtype relation).][§16.3 处理像 $"if" ... "then" ... "else"$ 这样的多分支构造在类型检查上的特殊问题，这类构造需要额外的结构（子类型关系中最小上界即并的存在性）。]

#bi[§16.4 considers the minimal type $"Bot"$.][§16.4 讨论最小类型 $"Bot"$。]

#sec("16.1", [Algorithmic Subtyping], [算法化子类型关系])

#p2[A crucial element of any implementation of a language with subtyping is an algorithm for checking whether one type is a subtype of another.][任何带子类型化的语言实现，其关键要素之一都是一个检查某个类型是否为另一个类型之子类型的算法。]

#bi[This subtype checker will be called by the typechecker when, for example, it encounters an application $t_1 space t_2$ where $t_1$ has type $T -> U$ and $t_2$ has type $S$.][例如，当类型检查器遇到一个应用 $t_1 space t_2$，其中 $t_1$ 具有类型 $T -> U$、$t_2$ 具有类型 $S$ 时，它就会调用这个子类型检查器。]

#bi[Its function is to decide whether the statement $S <: T$ is derivable from the subtyping rules in Figures 15-1 and 15-3.][它的职能是判定陈述 $S <: T$ 是否可从图 15-1 与图 15-3 的子类型规则导出。]

#bi[It accomplishes this by checking whether $(S, T)$ belongs to another relation, written $tack_(triangle.t) S <: T$ (“$S$ is algorithmically a subtype of $T$”), which is defined in such a way that membership can be decided simply by following the structure of the types, and which contains the same pairs of types as the ordinary subtype relation.][它通过检查 $(S, T)$ 是否属于另一个关系来完成这一任务，该关系写作 $tack_(triangle.t) S <: T$（「$S$ 算法化地是 $T$ 的子类型」），其定义方式使得只需顺着类型的结构就能判定归属，并且它包含与通常子类型关系相同的类型对。]

#bi[The significant difference between the declarative and algorithmic relations is that the algorithmic relation drops the $"S-Trans"$ and $"S-Refl"$ rules.][声明式关系与算法化关系之间的重大差别在于：算法化关系去掉了 $"S-Trans"$ 与 $"S-Refl"$ 两条规则。]

#p2[To begin with, we need to reorganize the declarative system a little.][首先，我们需要对声明式系统稍作重组。]

#bi[As we saw on page 184, we need to use transitivity to “paste together” subtyping derivations for records involving combinations of depth, width, and permutation subtyping.][正如我们在第 184 页所见，对于涉及深度、宽度与置换子类型化之各种组合的记录，我们需要用传递性把若干子类型推导「拼合」起来。]

#bi[Before we can drop $"S-Trans"$, we must first add a rule that bundles depth, width, and permutation subtyping into one:][在去掉 $"S-Trans"$ 之前，我们必须先把深度、宽度与置换子类型化捆绑成一条规则：]

#rule-box(
  label: "S-Rcd",
  premises: (([$forall i in 1..n, exists j in 1..m. k_j = l_i and S_j <: T_i$],),),
  conclusion: (([${k_j : S_j}^(j in 1..m) <: {l_i : T_i}^(i in 1..n)$],),),
)

#thm("Lemma", "引理", "16.1.1", "", "")

#bi[If $S <: T$ is derivable from the subtyping rules including $"S-RcdDepth"$, $"S-Rcd-Width"$, and $"S-Rcd-Perm"$ (but not $"S-Rcd"$), then it can also be derived using $"S-Rcd"$ (and not $"S-RcdDepth"$, $"S-Rcd-Width"$, or $"S-Rcd-Perm"$), and vice versa. #h(1fr) □][若 $S <: T$ 可从包含 $"S-RcdDepth"$、$"S-Rcd-Width"$ 与 $"S-Rcd-Perm"$（但不含 $"S-Rcd"$）的子类型规则导出，则它也可以只用 $"S-Rcd"$（而不用 $"S-RcdDepth"$、$"S-Rcd-Width"$ 或 $"S-Rcd-Perm"$）导出；反之亦然。#h(1fr) □]

#bi[*Proof:* Straightforward induction on derivations. #h(1fr) □][*证明：*对推导作直接归纳。#h(1fr) □]

#p2[Lemma 16.1.1 justifies eliminating rules $"S-RcdDepth"$, $"S-Rcd-Width"$, and $"S-Rcd-Perm"$ in favor of $"S-Rcd"$.][引理 16.1.1 为用 $"S-Rcd"$ 取代规则 $"S-RcdDepth"$、$"S-Rcd-Width"$ 与 $"S-Rcd-Perm"$ 提供了依据。]

#bi[Figure 16-1 summarizes the resulting system.][图 16-1 汇总了由此得到的系统。]

#fig("assets/fig/fig_p233_0.png", [Figure 16-1: Subtype relation with records (compact version); extends Figures 15-1 and 15-3], [图 16-1：带记录的子类型关系（紧凑版）；扩展图 15-1 与图 15-3], 100)

#p2[Next, we show that, in the system of Figure 16-1, the reflexivity and transitivity rules are inessential.][接下来我们证明，在图 16-1 的系统中，自反规则与传递规则都是多余的。]

#thm("Lemma", "引理", "16.1.2", "", "")

#bi[1. $S <: S$ can be derived for every type $S$ without using $"S-Refl"$.][1. 对每个类型 $S$，都可以在不使用 $"S-Refl"$ 的情况下导出 $S <: S$。]

#bi[2. If $S <: T$ is derivable, then it can be derived without using $"S-Trans"$. #h(1fr) □][2. 若 $S <: T$ 可导出，则可在不使用 $"S-Trans"$ 的情况下导出。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « « «]. #h(1fr) □][*证明：*见练习［推荐，« « «］。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 16.1.3 [«]]: If we add the type $"Bool"$, how do these properties change? #h(1fr) □][#text(weight: "bold")[练习 16.1.3 [«]]：若加入类型 $"Bool"$，这些性质会如何变化？#h(1fr) □]

#bi[This brings us to the definition of the algorithmic subtype relation.][这就把我们引到了算法化子类型关系的定义。]

#thm("Definition", "定义", "16.1.4", "", "")

#bi[The algorithmic subtyping relation is the least relation on types closed under the rules in Figure 16-2. #h(1fr) □][算法化子类型关系是类型上对图 16-2 中规则封闭的最小关系。#h(1fr) □]

#fig("assets/fig/fig_p234_0.png", [Figure 16-2: Algorithmic subtyping], [图 16-2：算法化子类型关系], 100)

#p2[We say that the algorithmic rules are sound because every statement that can be derived from algorithmic rules can also be derived from the declarative rules (the algorithmic rules do not prove anything new), and complete because every statement that can be derived from the declarative rules can also be derived from the algorithmic rules (the algorithmic rules prove everything that could be proved before).][我们说这些算法化规则是可靠的，因为凡能从算法化规则导出的陈述，也都能从声明式规则导出（算法化规则没有证明任何新东西）；它们又是完备的，因为凡能从声明式规则导出的陈述，也都能从算法化规则导出（算法化规则证明了以前能证明的一切）。]

#thm("Proposition", "命题", "16.1.5", [Soundness and completeness], [可靠性与完备性])

#bi[$S <: T$ iff $tack_(triangle.t) S <: T$. #h(1fr) □][$S <: T$ 当且仅当 $tack_(triangle.t) S <: T$。#h(1fr) □]

#bi[*Proof:* Each direction proceeds by induction on derivations, using one of the two previous lemmas. #h(1fr) □][*证明：*每个方向都对推导作归纳，并使用前面两条引理之一。#h(1fr) □]

#p2[Now the algorithmic rules, being syntax directed, can be read directly as an algorithm for checking the algorithmic subtype relation (and hence also the declarative subtype relation).][现在，算法化规则既然是语法导向的，就可以直接读作一个检查算法化子类型关系（因而也检查声明式子类型关系）的算法。]

#bi[In a more conventional pseudocode notation, the algorithm looks like this:][用更常规的伪代码记号写出，这个算法是这样的：]

#code("subtype(S, T) = if T = Top, then true\n                else if S = S1→S2 and T = T1→T2\n                  then subtype(T1, S1) ∧ subtype(S2, T2)\n                else if S = {k_j:S_j | j∈1..m} and T = {l_i:T_i | i∈1..n}\n                  then {l_i | i∈1..n} ⊆ {k_j | j∈1..m}\n                       ∧ for all i there is some j ∈ 1..m with k_j = l_i\n                       and subtype(S_j, T_i)\n                else false")

#bi[A concrete realization of this algorithm in ML appears in Chapter 17.][这个算法在 ML 中的一个具体实现见第 17 章。]

#p2[Finally, we need to verify that the algorithmic subtype relation is total—i.e., that the recursive function $"subtype"$ derived from the algorithmic rules returns either $"true"$ or $"false"$, for every pair of inputs, after a finite amount of time.][最后，我们需要验证算法化子类型关系是全的——即从算法化规则导出的递归函数 $"subtype"$ 对每一对输入都在有限时间内返回 $"true"$ 或 $"false"$。]

#thm("Proposition", "命题", "16.1.6", [Termination], [终止性])

#bi[If $tack_(triangle.t) S <: T$ is derivable, then $"subtype" (S, T)$ will return $"true"$.][若 $tack_(triangle.t) S <: T$ 可导出，则 $"subtype" (S, T)$ 会返回 $"true"$。]

#bi[If not, then $"subtype" (S, T)$ will return $"false"$. #h(1fr) □][否则，$"subtype" (S, T)$ 会返回 $"false"$。#h(1fr) □]

#bi[This theorem, together with the soundness and completeness of the algorithmic rules, essentially asserts that the subtype function is a decision procedure for the declarative subtype relation.][这个定理连同算法化规则的可靠性与完备性，实质上断言了 $"subtype"$ 函数是声明式子类型关系的一个判定过程。]

#bi[*Proof:* The first claim is easy to check (by a straightforward induction on a derivation of $tack_(triangle.t) S <: T$).][*证明：*第一个断言容易验证（对 $tack_(triangle.t) S <: T$ 的推导作直接归纳）。]

#bi[Conversely, it is also easy to check that, if $"subtype" (S, T)$ returns $"true"$, then $tack_(triangle.t) S <: T$.][反之，也容易验证：若 $"subtype" (S, T)$ 返回 $"true"$，则 $tack_(triangle.t) S <: T$。]

#bi[Thus, to establish the second claim, it suffices to show that $"subtype" (S, T)$ must always return something—i.e., that it cannot diverge.][因此，为建立第二个断言，只需证明 $"subtype" (S, T)$ 必定总会返回某个结果——即它不会发散。]

#bi[This we can do by observing that the sum of the sizes of the input pair $S$ and $T$ is always strictly larger than the sum of the sizes of the arguments to any recursive call that the algorithm makes.][要做到这一点，只需注意到：输入对 $S$ 与 $T$ 的大小之和，总是严格大于该算法所作任何递归调用中各参数的大小之和。]

#bi[Since this sum is always positive, an infinite sequence of recursive calls is not possible. #h(1fr) □][由于这个和总是正的，无穷的递归调用序列不可能出现。#h(1fr) □]

#p2[The reader may wonder whether we could have saved ourselves all the work in this section by simply taking the algorithmic definition of the subtype relation as the official definition and never even mentioning the declarative version.][读者可能会想：我们是否可以干脆把子类型关系的算法化定义当作正式定义，根本不去提声明式版本，从而省掉本节的全部工作？]

#bi[The answer is a qualified “Yes.”][答案是有保留的「可以」。]

#bi[We can certainly take the algorithmic definition as the official one when defining the calculus, if we prefer.][若我们愿意，在定义演算时当然可以把算法化定义作为正式定义。]

#bi[However, this does not actually save much work, because, to show that the typing relation (which depends on the subtype relation) is well-behaved, we will need to know that subtyping is reflexive and transitive, and these proofs involve more or less the same work as we have done here.][然而这实际上省不了多少工作，因为要证明定型关系（它依赖于子类型关系）性质良好，我们需要知道子类型化是自反且传递的，而这些证明所涉及的工作与我们在本节所做的差不多。]

#bi[(On the other hand, language definitions do often adopt an algorithmic presentation of the typing relation. We will see one example of this in Chapter 19.)][（另一方面，语言定义确实常常采用定型关系的算法化表述。我们将在第 19 章看到一个例子。）]

#sec("16.2", [Algorithmic Typing], [算法化定型关系])

#p2[Having gotten the subtype relation under control, we need to do the same with the typing relation.][把子类型关系控制住之后，我们需要对定型关系做同样的事。]

#bi[As we saw on page 209, the only non-syntax-directed typing rule is $"T-Sub"$, so this is the one we must deal with.][正如我们在第 209 页所见，唯一非语法导向的定型规则是 $"T-Sub"$，所以这就是我们必须处理的那一条。]

#bi[As with $"S-Trans"$ in the previous section, we cannot simply delete the subsumption rule: we must first examine where it plays a critical role in typing and enrich the other typing rules to achieve the same effects in a more syntax-directed way.][与上一节的 $"S-Trans"$ 一样，我们不能简单删掉包含规则：必须先考察它在定型中何处起关键作用，并扩充其他定型规则，以更语法导向的方式取得同样的效果。]

#p2[Clearly, one critical use of subsumption is bridging gaps between the types expected by functions and the actual types of their arguments.][显然，包含规则的一个关键用途是填补函数所期望的类型与其参数的实际类型之间的空隙。]

#bi[A term like][像这样的项]

#rule-box(
  conclusion: (([$(lambda r : {x : "Nat"} . r.x) space {x = 0, y = 1}$],),),
)

#bi[is not typable without subsumption.][若没有包含规则，就不可定型。]

#p2[Perhaps surprisingly, this is the only situation where subsumption plays a crucial role in typing.][也许令人惊讶的是，这是包含规则在定型中唯一起关键作用的情形。]

#bi[In every other case where subsumption is used in a typing proof, the same statement can be proved by a different derivation in which subsumption is “postponed” by moving it down the tree toward the root.][在定型证明中使用包含规则的其他每一种情形里，同一陈述都可由另一个推导来证明，其中包含规则被「推迟」，即沿树向根的方向下移。]

#bi[To see why this works, it is instructive to experiment a little with typing derivations involving subsumption, taking each typing rule in turn and thinking about how a derivation ending with this rule can be reorganized if one of its immediate subderivations ends with $"T-Sub"$.][要看清其中的缘由，不妨对含包含规则的定型推导做一点实验：依次取每条定型规则，思考若它的某个直接子推导以 $"T-Sub"$ 结尾，则这个以该规则结尾的推导可以如何重组。]

#p2[For example, suppose we are given a typing derivation ending with $"T-Abs"$, whose immediate subderivation ends with $"T-Sub"$.][例如，设给定一个以 $"T-Abs"$ 结尾的定型推导，其直接子推导以 $"T-Sub"$ 结尾。]

#rule-box(
  label: "T-Abs",
  premises: (
    ([$Gamma, x : S_1 tack s_2 : S_2$], [$S_2 <: T_2$]),
    ([$Gamma, x : S_1 tack s_2 : T_2$ #h(2pt) $"T-Sub"$],),
  ),
  conclusion: (([$Gamma tack lambda x : S_1 . s_2 : S_1 -> T_2$],),),
)

#bi[Such a derivation can be rearranged so that subsumption is used after the abstraction rule to achieve the same conclusion:][这样的推导可以重新安排，使包含规则在抽象规则之后使用，从而得到同样的结论：]

#rule-box(
  label: "T-Sub",
  premises: (
    ([$Gamma, x : S_1 tack s_2 : S_2$ #h(2pt) $"T-Abs"$], [$S_1 <: S_1$ #h(2pt) $"S-Refl"$], [$S_2 <: T_2$]),
    ([$Gamma tack lambda x : S_1 . s_2 : S_1 -> S_2$], [$S_1 -> S_2 <: S_1 -> T_2$ #h(2pt) $"S-Arrow"$]),
  ),
  conclusion: (([$Gamma tack lambda x : S_1 . s_2 : S_1 -> T_2$],),),
)

#p2[A more interesting case is the application rule $"T-App"$.][更有意思的情形是应用规则 $"T-App"$。]

#bi[Here there are two subderivations, either of which might end with $"T-Sub"$.][这里有两个子推导，其中任何一个都可能以 $"T-Sub"$ 结尾。]

#bi[Consider first the case where subsumption appears at the end of the left-hand subderivation.][先考虑包含规则出现在左侧子推导末尾的情形。]

#rule-box(
  label: "T-App",
  premises: (
    ([$Gamma tack s_1 : S_(11) -> S_(12)$], [$S_(11) -> S_(12) <: T_(11) -> T_(12)$]),
    ([$Gamma tack s_1 : T_(11) -> T_(12)$ #h(2pt) $"T-Sub"$], [$Gamma tack s_2 : T_(11)$]),
  ),
  conclusion: (([$Gamma tack s_1 space s_2 : T_(12)$],),),
)

#bi[From the results in the previous section, we may assume that the final rule in the derivation of $S_(11) -> S_(12) <: T_(11) -> T_(12)$ is neither $"S-Refl"$ nor $"S-Trans"$.][由上一节的结果，我们可以假定：$S_(11) -> S_(12) <: T_(11) -> T_(12)$ 之推导中的最后一条规则既不是 $"S-Refl"$ 也不是 $"S-Trans"$。]

#bi[Given the form of its conclusion, this rule can then only be $"S-Arrow"$.][鉴于其结论的形式，这条规则便只能是 $"S-Arrow"$。]

#rule-box(
  label: "T-App",
  premises: (
    ([$T_(11) <: S_(11)$], [$S_(12) <: T_(12)$]),
    ([$S_(11) -> S_(12) <: T_(11) -> T_(12)$ #h(2pt) $"S-Arrow"$],),
    ([$Gamma tack s_1 : S_(11) -> S_(12)$], [$S_(11) -> S_(12) <: T_(11) -> T_(12)$]),
    ([$Gamma tack s_1 : T_(11) -> T_(12)$ #h(2pt) $"T-Sub"$], [$Gamma tack s_2 : T_(11)$]),
  ),
  conclusion: (([$Gamma tack s_1 space s_2 : T_(12)$],),),
)

#bi[Rewriting to eliminate the instance of $"T-Sub"$ has an interesting effect.][改写以消去这个 $"T-Sub"$ 实例，会产生一个有意思的效果。]

#rule-box(
  label: "T-Sub",
  premises: (
    ([$Gamma tack s_2 : T_(11)$], [$T_(11) <: S_(11)$]),
    ([$Gamma tack s_2 : S_(11)$ #h(2pt) $"T-Sub"$], [$Gamma tack s_1 : S_(11) -> S_(12)$]),
    ([$Gamma tack s_1 space s_2 : S_(12)$ #h(2pt) $"T-App"$], [$S_(12) <: T_(12)$]),
  ),
  conclusion: (([$Gamma tack s_1 space s_2 : T_(12)$],),),
)

#bi[The right-hand subderivation of the original instance of $"S-Arrow"$ has been pushed down to the bottom of the tree, where a new instance of $"T-Sub"$ raises the type of the whole application node.][原 $"S-Arrow"$ 实例的右侧子推导已被下推到树的底部，那里一个新的 $"T-Sub"$ 实例把整个应用结点的类型提升。]

#bi[On the other hand, the left-hand subderivation has been pushed up into the derivation for the argument $s_2$.][另一方面，左侧子推导则被上推到了参数 $s_2$ 的推导之中。]

#p2[Suppose instead that the instance of $"T-Sub"$ that we want to relocate occurs at the end of the right-hand subderivation of an instance of $"T-App"$.][反之，设我们想搬迁的那个 $"T-Sub"$ 实例出现在某个 $"T-App"$ 实例的右侧子推导末尾。]

#rule-box(
  label: "T-App",
  premises: (
    ([$Gamma tack s_1 : T_(11) -> T_(12)$], [$Gamma tack s_2 : T_2$], [$T_2 <: T_(11)$]),
    ([$Gamma tack s_2 : T_(11)$ #h(2pt) $"T-Sub"$],),
  ),
  conclusion: (([$Gamma tack s_1 space s_2 : T_(12)$],),),
)

#bi[The only thing we can do with this instance of $"T-Sub"$ is to move it over into the left-hand subderivation—partly reversing the previous transformation.][对这个 $"T-Sub"$ 实例，我们唯一能做的是把它移到左侧子推导中去——这在一定程度上逆转了先前的变换。]

#rule-box(
  label: "T-App",
  premises: (
    ([$T_2 <: T_(11)$], [$T_(12) <: T_(12)$ #h(2pt) $"S-Refl"$]),
    ([$T_(11) -> T_(12) <: T_2 -> T_(12)$ #h(2pt) $"S-Arrow"$],),
    ([$Gamma tack s_1 : T_(11) -> T_(12)$], [$T_(11) -> T_(12) <: T_2 -> T_(12)$]),
    ([$Gamma tack s_1 : T_2 -> T_(12)$ #h(2pt) $"T-Sub"$], [$Gamma tack s_2 : T_2$]),
  ),
  conclusion: (([$Gamma tack s_1 space s_2 : T_(12)$],),),
)

#p2[So we see that the use of subsumption for promoting the result type of an application can be moved down past the $"T-App"$ rule, but that the use of subsumption for matching the argument type and the domain type of the function cannot be eliminated.][于是我们看到：用于提升应用之结果类型的包含规则用法，可以越过 $"T-App"$ 规则下移，但用于匹配参数类型与函数定义域类型的包含规则用法却无法消除。]

#bi[It can be moved from one premise to the other—we can promote the type of the argument to match the domain of the function, or we can promote the type of the function (by demoting its argument type) so that it expects an argument of the type we actually plan to give it—but we cannot get rid of the subsumption altogether.][它可以被从一个前提移到另一个前提——我们可以提升参数的类型，使之匹配函数的定义域；或者提升函数的类型（通过降低其参数类型），使它期待的正是我们实际打算给出的那种类型的参数——但我们无法完全去掉这个包含规则。]

#bi[This observation corresponds precisely with our intuition that this gap-bridging use of subsumption is essential to the power of the system.][这一观察恰好对应于我们的直觉：这种填补空隙的包含规则用法，对于系统的表达力是必不可少的。]

#p2[Another case we have to consider is where the last rule in a derivation is subsumption and its immediate subderivation also ends with subsumption.][我们还需考虑的另一种情形是：推导中的最后一条规则是包含规则，而它的直接子推导也以包含规则结尾。]

#bi[In this case, the two adjacent uses of subsumption can be coalesced into one—i.e., any derivation of the form][此时，相邻的两次包含规则用法可以合并为一次——也就是说，任何形如下的推导]

#rule-box(
  label: "T-Sub",
  premises: (
    ([$Gamma tack s : S$], [$S <: U$]),
    ([$Gamma tack s : U$ #h(2pt) $"T-Sub"$], [$U <: T$]),
  ),
  conclusion: (([$Gamma tack s : T$],),),
)

#bi[can be rewritten:][都可以改写为：]

#rule-box(
  label: "T-Sub",
  premises: (
    ([$S <: U$], [$U <: T$]),
    ([$S <: T$ #h(2pt) $"S-Trans"$], [$Gamma tack s : S$]),
  ),
  conclusion: (([$Gamma tack s : T$],),),
)

#bi[#text(weight: "bold")[Exercise 16.2.1 [« «]]: To finish the experiment, show how to perform similar rearrangements on derivations in which $"T-Sub"$ is used before $"T-Rcd"$ or $"T-Proj"$. #h(1fr) □][#text(weight: "bold")[练习 16.2.1 [« «]]：为完成这个实验，请说明如何对 $"T-Sub"$ 用在 $"T-Rcd"$ 或 $"T-Proj"$ 之前的推导作类似的重组。#h(1fr) □]

#p2[By applying these transformations repeatedly, we can rewrite an arbitrary typing derivation into a special form where $"T-Sub"$ appears in only two places: at the end of right-hand subderivations of applications, and at the very end of the whole derivation.][反复应用这些变换，我们可以把任意的定型推导改写成一种特殊形式，其中 $"T-Sub"$ 只出现在两处：应用的右侧子推导末尾，以及整个推导的最末尾。]

#bi[Moreover, if we simply delete the one at the very end, no great harm will result: we will still have a derivation assigning a type to the same term—the only difference is that the type assigned to this term may be a smaller (i.e., better!) one.][此外，如果我们干脆删掉最末尾的那一个，也不会造成多大损害：我们仍有一个为同一个项赋予类型的推导——唯一的差别是赋给该项的类型可能是一个更小（也就是更好！）的类型。]

#bi[This leaves just one place, applications, where uses of subsumption can still occur.][这样一来，就只剩下应用这一处仍可能出现包含规则的用法。]

#bi[To deal with this case, we can replace the application rule by a slightly more powerful one][为处理这一情形，我们可以把应用规则换成一条稍强一些的规则]

#rule-box(
  label: "TA-App",
  premises: (
    ([$Gamma tack_(triangle.t) t_1 : T_(11) -> T_(12)$], [$Gamma tack_(triangle.t) t_2 : T_2$], [$T_2 <: T_(11)$]),
  ),
  conclusion: (([$Gamma tack_(triangle.t) t_1 space t_2 : T_(12)$],),),
)

#bi[incorporating a single instance of subsumption as a premise.][它把一次包含规则实例并入了前提。]

#bi[Every subderivation of the form application-preceded-by-subsumption can be replaced by a use of this rule, which leaves us with no uses of $"T-Sub"$ at all.][每个形如「包含规则后接应用」的子推导，都可以换成一个该规则的用法，于是我们完全不再使用 $"T-Sub"$。]

#bi[Moreover, the enriched application rule is syntax directed: the shape of the term in the conclusion prevents it from overlapping with the other rules.][此外，这条加强了的应用规则是语法导向的：结论中项的形状使它不会与其他规则重叠。]

#fig("assets/fig/fig_p239_0.png", [Figure 16-3: Algorithmic typing], [图 16-3：算法化定型], 100)

#p2[This transformation yields a syntax-directed set of typing rules that assigns types to the same terms as the original typing rules.][这一变换产生了一组语法导向的定型规则，它们为与原定型规则相同的那些项赋予类型。]

#bi[These rules are summarized in the following definition.][这些规则汇总于下面的定义。]

#bi[As we did for the algorithmic subtyping rules, we write the algorithmic relation with a funny turnstile, $Gamma tack_(triangle.t) t : T$, to distinguish it from the declarative relation.][与算法化子类型规则一样，我们用一个带三角形的转折符来书写算法化关系，即 $Gamma tack_(triangle.t) t : T$，以区别于声明式关系。]

#thm("Definition", "定义", "16.2.2", "", "")

#bi[The algorithmic typing relation is the least relation closed under the rules in Figure 16-3.][算法化定型关系是对图 16-3 中规则封闭的最小关系。]

#bi[The premise $T_1 = T_(11) -> T_(12)$ in the application rule is simply an explicit reminder of the sequencing of operations during typechecking: first we calculate a type $T_1$ for $t_1$; then we check that $T_1$ has the form $T_(11) -> T_(12)$, etc.][应用规则中的前提 $T_1 = T_(11) -> T_(12)$ 只是明确提醒类型检查时各操作的先后顺序：先为 $t_1$ 计算出一个类型 $T_1$，再检查 $T_1$ 具有形式 $T_(11) -> T_(12)$，等等。]

#bi[The rule would have exactly the same force if we dropped this premise and instead wrote the first premise as $Gamma tack_(triangle.t) t_1 : T_(11) -> T_(12)$.][若去掉这个前提而把第一个前提写成 $Gamma tack_(triangle.t) t_1 : T_(11) -> T_(12)$，这条规则的力量完全相同。]

#bi[Similarly for $"TA-Proj"$.][$"TA-Proj"$ 也类似。]

#bi[Also, the subtyping premise in the application rule is written with a funny turnstile; since we know that the algorithmic and declarative presentations of subtyping are equivalent, this choice is a matter of taste. #h(1fr) □][另外，应用规则中的子类型化前提也用了带三角形的转折符；既然我们知道子类型化的算法化表述与声明式表述等价，这一选择只是口味问题。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 16.2.3 [« «]]: Show that the type assigned to a term by the algorithmic rules can decrease during evaluation by finding two terms $s$ and $t$ with algorithmic types $S$ and $T$ such that $s ->^* t$ and $T <: S$, but $not (S <: T)$. #h(1fr) □][#text(weight: "bold")[练习 16.2.3 [« «]]：请说明算法化规则赋给项的类型在求值过程中可能变小：找出两个项 $s$ 与 $t$，其算法化类型分别为 $S$ 与 $T$，使得 $s ->^* t$ 且 $T <: S$，但 $not (S <: T)$。#h(1fr) □]

#p2[We now need to check formally that the algorithmic typing rules correspond to the original declarative rules.][现在我们需要形式地验证算法化定型规则与原来的声明式规则相对应。]

#bi[(The transformations on typing derivations that we enumerated above are too informal to be considered a proof.][（我们上面列举的那些定型推导变换过于非形式，不能算作证明。]

#bi[They could be turned into one, but it would be longer and heavier than necessary: it is simpler just to argue by induction on derivations, as usual.)][它们可以被改写成证明，但那会比必要的更长、更笨重：像通常那样直接对推导作归纳更简单。）]

#bi[As we did for subtyping, we argue that the algorithmic typing relation is both sound and complete with respect to the original declarative rules.][与处理子类型化时一样，我们论证算法化定型关系相对于原来的声明式规则既可靠又完备。]

#p2[The soundness property is unchanged: every typing statement that can be derived from the algorithmic rules also follows from the declarative rules.][可靠性性质没有变化：凡能从算法化规则导出的定型陈述，也都从声明式规则得出。]

#thm("Theorem", "定理", "16.2.4", [Soundness], [可靠性])

#bi[If $Gamma tack_(triangle.t) t : T$, then $Gamma tack t : T$. #h(1fr) □][若 $Gamma tack_(triangle.t) t : T$，则 $Gamma tack t : T$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on algorithmic typing derivations. #h(1fr) □][*证明：*对算法化定型推导作直接归纳。#h(1fr) □]

#p2[Completeness, though, looks a little different.][不过，完备性看起来略有不同。]

#bi[The ordinary typing relation can be used to assign many types to a term, while the algorithmic typing relation assigns at most one (as can easily be checked).][通常的定型关系可以为一个项赋予许多类型，而算法化定型关系至多赋予一个类型（这一点容易验证）。]

#bi[So a straightforward converse of Theorem 16.2.4 is clearly not going to hold.][所以定理 16.2.4 的简单逆命题显然不会成立。]

#bi[Instead, we can show that if a term $t$ has a type $T$ under the ordinary typing rules, then it has a better type $S$ under the algorithmic rules, in the sense that $S <: T$.][我们转而可以证明：若项 $t$ 在通常定型规则下具有类型 $T$，则它在算法化规则下具有一个更好的类型 $S$，这里的「更好」是指 $S <: T$。]

#bi[In other words, the algorithmic rules assign each typable term its smallest possible (minimal) type.][换句话说，算法化规则为每个可定型的项赋予其尽可能小的（最小的）类型。]

#bi[The completeness theorem is often called the Minimal Typing theorem, since (when combined with Theorem 16.2.4) it amounts to showing that each typable term in the declarative system has a minimal type.][完备性定理常被称为最小定型定理，因为（与定理 16.2.4 合起来）它相当于表明：声明式系统中的每个可定型项都有一个最小类型。]

#thm("Theorem", "定理", "16.2.5", [Completeness, or Minimal Typing], [完备性，或称最小定型])

#bi[If $Gamma tack t : T$, then $Gamma tack_(triangle.t) t : S$ for some $S <: T$. #h(1fr) □][若 $Gamma tack t : T$，则对某个 $S <: T$ 有 $Gamma tack_(triangle.t) t : S$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « «]. #h(1fr) □][*证明：*见练习［推荐，« «］。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 16.2.6 [« «]]: If we dropped the arrow subtyping rule $"S-Arrow"$ but kept the rest of the declarative subtyping and typing rules the same, would the system still have the minimal typing property?][#text(weight: "bold")[练习 16.2.6 [« «]]：若去掉箭头子类型化规则 $"S-Arrow"$，而声明式的其余子类型规则与定型规则保持不变，这个系统还具有最小定型性质吗？]

#bi[If so, prove it. If not, give an example of a typable term with no minimal type. #h(1fr) □][若具有，请证明；若不具有，请给出一个没有最小类型的可定型项的例子。#h(1fr) □]

#sec("16.3", [Joins and Meets], [并与交])

#p2[Typechecking expressions with multiple result branches, such as conditionals or case expressions, in a language with subtyping requires some additional machinery.][在带子类型化的语言中，对具有多个结果分支的表达式（如条件表达式或 case 表达式）作类型检查，需要一些额外的机制。]

#bi[For example, recall the declarative typing rule for conditionals.][例如，回忆一下条件表达式的声明式定型规则。]

#rule-box(
  label: "T-If",
  premises: (([$Gamma tack t_1 : "Bool"$], [$Gamma tack t_2 : T$], [$Gamma tack t_3 : T$]),),
  conclusion: (([$Gamma tack "if" t_1 "then" t_2 "else" t_3 : T$],),),
)

#p2[The rule requires that the types of the two branches be the same, and assigns this type to the whole conditional.][该规则要求两个分支的类型相同，并把该类型赋给整个条件表达式。]

#bi[But in the presence of subsumption, there may be many ways of giving the two branches the same type.][但在有包含规则的情况下，可能有多种方式使两个分支具有相同的类型。]

#bi[For example,][例如，]

#rule-box(
  conclusion: (([$"if" "true" "then" {x = "true", y = "false"} "else" {x = "false", z = "true"}$],),),
)

#bi[has type ${x : "Bool"}$, since the then part has minimal type ${x : "Bool", y : "Bool"}$, which can be promoted to ${x : "Bool"}$ using $"T-Sub"$, and similarly the else part has minimal type ${x : "Bool", z : "Bool"}$, which can also be promoted to ${x : "Bool"}$.][具有类型 ${x : "Bool"}$，因为 then 部分的最小类型是 ${x : "Bool", y : "Bool"}$，可用 $"T-Sub"$ 提升为 ${x : "Bool"}$；类似地，else 部分的最小类型是 ${x : "Bool", z : "Bool"}$，也可以提升为 ${x : "Bool"}$。]

#bi[The same term also has types ${x : "Top"}$ and ${}$—in fact, any type that is a supertype of both ${x : "Bool", y : "Bool"}$ and ${x : "Bool", z : "Bool"}$.][同一个项也具有类型 ${x : "Top"}$ 与 ${}$——事实上，任何同时是 ${x : "Bool", y : "Bool"}$ 与 ${x : "Bool", z : "Bool"}$ 之超类型的类型，都是它的类型。]

#bi[The minimal type for the whole conditional is therefore the least type that is a supertype of both ${x : "Bool", y : "Bool"}$ and ${x : "Bool", z : "Bool"}$—i.e., ${x : "Bool"}$.][因此，整个条件表达式的最小类型，就是同时为 ${x : "Bool", y : "Bool"}$ 与 ${x : "Bool", z : "Bool"}$ 之超类型的最小类型——即 ${x : "Bool"}$。]

#p2[In general, to calculate the minimal type of an arbitrary conditional expression, we need to calculate the minimal types of its then and else branches and then calculate the least common supertype of these.][一般而言，要计算任意条件表达式的最小类型，我们需要先算出其 then 分支与 else 分支的最小类型，然后计算这两者的最小公共超类型。]

#bi[This type is often called the join of the types of the branches, since it corresponds to the usual join of two elements of a partial order.][这个类型常被称为各分支类型的并（join），因为它对应于偏序中两个元素通常的并。]

#thm("Definition", "定义", "16.3.1", "", "")

#bi[A type $J$ is called a join of a pair of types $S$ and $T$, written $S or T = J$, if $S <: J$, $T <: J$, and, for all types $U$, if $S <: U$ and $T <: U$, then $J <: U$.][若 $S <: J$、$T <: J$，且对一切类型 $U$，只要 $S <: U$ 与 $T <: U$ 就有 $J <: U$，则称类型 $J$ 是类型对 $S$ 与 $T$ 的并，写作 $S or T = J$。]

#bi[Similarly, we say that a type $M$ is a meet of $S$ and $T$, written $S and T = M$, if $M <: S$, $M <: T$, and, for all types $L$, if $L <: S$ and $L <: T$, then $L <: M$. #h(1fr) □][类似地，若 $M <: S$、$M <: T$，且对一切类型 $L$，只要 $L <: S$ 与 $L <: T$ 就有 $L <: M$，则称类型 $M$ 是 $S$ 与 $T$ 的交，写作 $S and T = M$。#h(1fr) □]

#p2[Depending on how the subtype relation in a particular language with subtyping is defined, it may or may not be the case that every pair of types has a join.][视某个带子类型化的语言中子类型关系如何定义，未必每一对类型都有并。]

#bi[A given subtype relation is said to have joins if, for every $S$ and $T$, there is some $J$ that is a join of $S$ and $T$.][若对每一对 $S$ 与 $T$ 都存在某个 $J$ 是 $S$ 与 $T$ 的并，则称该子类型关系具有并。]

#bi[Similarly, a subtype relation is said to have meets if, for every $S$ and $T$, there is some $M$ that is a meet of $S$ and $T$.][类似地，若对每一对 $S$ 与 $T$ 都存在某个 $M$ 是 $S$ 与 $T$ 的交，则称该子类型关系具有交。]

#p2[The subtype relation that we are considering in this section has joins, but not meets.][本节所考虑的子类型关系具有并，但不具有交。]

#bi[For example, the types ${}$ and $"Top" -> "Top"$ do not have any common subtypes at all, so they certainly have no greatest one.][例如，类型 ${}$ 与 $"Top" -> "Top"$ 根本没有任何公共子类型，因此当然没有最大的公共子类型。]

#bi[However, a slightly weaker property does hold.][不过，有一条稍弱的性质成立。]

#bi[A pair of types $S$ and $T$ is said to be bounded below if there is some type $L$ such that $L <: S$ and $L <: T$.][若存在某个类型 $L$ 使得 $L <: S$ 且 $L <: T$，则称类型对 $S$ 与 $T$ 有下界。]

#bi[A given subtype relation is said to have bounded meets if, for every $S$ and $T$ such that $S$ and $T$ are bounded below, there is some $M$ that is a meet of $S$ and $T$.][若对每一对有下界的 $S$ 与 $T$，都存在某个 $M$ 是 $S$ 与 $T$ 的交，则称该子类型关系具有有界交。]

#p2[Joins and meets need not be unique.][并与交不必唯一。]

#bi[For example, ${x : "Top", y : "Top"}$ and ${y : "Top", x : "Top"}$ are both joins of the pair of types ${x : "Top", y : "Top", z : "Top"}$ and ${x : "Top", y : "Top", w : "Top"}$.][例如，${x : "Top", y : "Top"}$ 与 ${y : "Top", x : "Top"}$ 都是类型 ${x : "Top", y : "Top", z : "Top"}$ 与 ${x : "Top", y : "Top", w : "Top"}$ 这一对的并。]

#bi[However, two different joins (or meets) of the same pair of types must each be a subtype of the other.][然而，同一类型对的两个不同的并（或交）必定互为对方的子类型。]

#thm("Proposition", "命题", "16.3.2", [Existence of joins and bounded meets], [并与有界交的存在性])

#bi[1. For every pair of types $S$ and $T$, there is some type $J$ such that $S or T = J$.][1. 对每一对类型 $S$ 与 $T$，都存在某个类型 $J$ 使得 $S or T = J$。]

#bi[2. For every pair of types $S$ and $T$ with a common subtype, there is some type $M$ such that $S and T = M$. #h(1fr) □][2. 对每一对有公共子类型的类型 $S$ 与 $T$，都存在某个类型 $M$ 使得 $S and T = M$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « « «]. #h(1fr) □][*证明：*见练习［推荐，« « «］。#h(1fr) □]

#p2[Using the join operation we can now give an algorithmic rule for the $"if"$ construct in the presence of subtyping.][利用并运算，我们现在可以为有子类型化时的 $"if"$ 构造给出一条算法化规则。]

#rule-box(
  label: "TA-If",
  premises: (
    ([$Gamma tack_(triangle.t) t_1 : T_1$], [$T_1 = "Bool"$]),
    ([$Gamma tack_(triangle.t) t_2 : T_2$], [$Gamma tack_(triangle.t) t_3 : T_3$]),
    ([$T_2 or T_3 = T$],),
  ),
  conclusion: (([$Gamma tack_(triangle.t) "if" t_1 "then" t_2 "else" t_3 : T$],),),
)

#bi[#text(weight: "bold")[Exercise 16.3.3 [« «]]: What is the minimal type of $"if" "true" "then" "false" "else" {}$?][#text(weight: "bold")[练习 16.3.3 [« «]]：$"if" "true" "then" "false" "else" {}$ 的最小类型是什么？]

#bi[Is this what we want? #h(1fr) □][这是我们所想要的结果吗？#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 16.3.4 [« « «]]: Is it easy to extend the algorithms for calculating joins and meets to an imperative language with references, as described in §15.5?][#text(weight: "bold")[练习 16.3.4 [« « «]]：把计算并与交的算法推广到 §15.5 所描述的带引用的命令式语言，容易吗？]

#bi[What about the treatment of references in §15.5, where we refine the invariant $"Ref"$ with covariant $"Source"$ and contravariant $"Sink"$? #h(1fr) □][§15.5 中对引用的处理——用协变的 $"Source"$ 与逆变的 $"Sink"$ 细化不变的 $"Ref"$——又如何呢？#h(1fr) □]

#sec("16.4", [Algorithmic Typing and the Bottom Type], [算法化定型与底类型])

#p2[If a minimal type $"Bot"$ (§15.4) is added to the subtype relation, the subtyping and typing algorithms must be extended a little.][若把最小类型 $"Bot"$（§15.4）加入子类型关系，则子类型算法与定型算法必须稍作扩充。]

#bi[We add one rule (the obvious one) to the algorithmic subtype relation][我们给算法化子类型关系加一条规则（显然的那一条）]

#rule-box(
  premises: (),
  conclusion: (([$tack_(triangle.t) "Bot" <: T$],),),
)

#bi[and two slightly trickier ones to the algorithmic typing relation:][并给算法化定型关系加两条稍微微妙一些的规则：]

#rule-box(
  label: "TA-AppBot",
  premises: (([$Gamma tack_(triangle.t) t_1 : T_1$], [$T_1 = "Bot"$]),),
  conclusion: (([$Gamma tack_(triangle.t) t_1 space t_2 : "Bot"$],),),
)

#rule-box(
  label: "TA-ProjBot",
  premises: (([$Gamma tack_(triangle.t) t_1 : T_1$], [$T_1 = "Bot"$]),),
  conclusion: (([$Gamma tack_(triangle.t) t_1 . l_i : "Bot"$],),),
)

#p2[The subtyping rule is clear.][子类型规则是清楚的。]

#bi[The intuition behind the typing rules is that, in the declarative system, we can apply something of type $"Bot"$ to an argument of absolutely any type (by using subsumption to promote the $"Bot"$ to whatever function type we like), and assume that the result has any other type, and similarly for projection.][这些定型规则背后的直观是：在声明式系统中，我们可以把类型为 $"Bot"$ 的东西应用于绝对任意类型的参数（用包含规则把 $"Bot"$ 提升为我们想要的任何函数类型），并假定结果具有任何其他类型；投影也是如此。]

#bi[#text(weight: "bold")[Exercise 16.4.1 [«]]: Suppose we also have conditionals in the language.][#text(weight: "bold")[练习 16.4.1 [«]]：假设语言中还有条件表达式。]

#bi[Do we need to add another algorithmic typing rule for $"if"$? #h(1fr) □][我们需要为 $"if"$ 再加一条算法化定型规则吗？#h(1fr) □]

#p2[The additions needed to support $"Bot"$ in this language are not overly complicated.][在这个语言中支持 $"Bot"$ 所需的增补并不太复杂。]

#bi[We will see in §28.8, though, that more serious complications arise when $"Bot"$ is combined with bounded quantification.][不过我们将在 §28.8 看到，当 $"Bot"$ 与有界量化结合时，会出现更严重的复杂情况。]
