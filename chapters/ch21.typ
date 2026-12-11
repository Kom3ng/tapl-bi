#import "../template.typ": *

#chapter("21", [Metatheory of Recursive Types], [递归类型的元理论])

// 防止一条双语对照在分页处被拆开（仅本文件局部包装，不改模板）。
#let bi_ = bi
#let bi(en, zh) = block(breakable: false, bi_(en, zh))
#let p2_ = p2
#let p2(en, zh) = block(breakable: false, p2_(en, zh))

#bi[In Chapter 20 we saw two alternative presentations of recursive types: equirecursive types, which are definitionally equivalent to their unfoldings, and iso-recursive types, where this equivalence is explicitly witnessed by $"fold"$ and $"unfold"$ terms.][在第 20 章中，我们看到递归类型的两种替代表述：等价递归类型（equirecursive types），它与其展开式在定义上等价；以及同构递归类型（iso-recursive types），其中这种等价由 $"fold"$ 与 $"unfold"$ 项显式见证。]

#bi[In this chapter, we develop the theoretical foundations of typecheckers for equi-recursive types.][本章我们为等价递归类型的类型检查器建立理论基础。]

#bi[(Implementing iso-recursive types is comparatively straightforward.)][（实现同构递归类型相对直接。）]

#bi[We will deal with a system including both recursive types and subtyping, since these are often combined in practice.][我们将处理一个同时包含递归类型与子类型化的系统，因为二者在实践中常常结合使用。]

#bi[A system with equi-recursive types but not subtyping would be only a little simpler, since we would still need to check equivalence of recursive types.][只含等价递归类型而不含子类型化的系统只会稍微简单一点，因为我们仍然需要检查递归类型的等价性。]

#p2[We saw in Chapter 20 that subtyping for equi-recursive types can be understood intuitively in terms of infinite subtyping derivations over infinite types.][
  第 20 章已经看到，等价递归类型的子类型化可以直观地理解为无限类型上的无限子类型化推导。
]

#bi[Our job here is to make these intuitions precise using the mathematical framework of coinduction, and to draw a precise connection between infinite trees and derivations and the finite representations manipulated by an actual subtyping algorithm.][我们这里的任务，是用共归纳的数学框架把这些直觉精确化，并在无限树与推导、以及实际子类型化算法所操作的有限表示之间建立精确的联系。]

#p2[We begin in §21.1 by reviewing the basic theory of inductive and coinductive definitions and their associated proof principles.][
  我们从 §21.1 开始，回顾归纳定义与共归纳定义的基本理论及其相应的证明原则。
]

#bi[§21.2 and §21.3 instantiate this general theory for the case of subtyping, defining both the familiar inductive subtype relation on finite types and its coinductive extension to infinite types.][§21.2 与 §21.3 把这一一般理论实例化到子类型化的情形，既定义有限类型上熟悉的归纳子类型关系，也定义它到无限类型的共归纳扩张。]

#bi[§21.4 makes a brief detour to consider some issues connected with the rule of transitivity (a notorious troublemaker in subtyping systems, as we have seen).][§21.4 稍作迂回，讨论与传递规则相关的一些问题（正如我们已经看到的，传递规则在子类型系统中是出了名的麻烦制造者）。]

#bi[§21.5 derives simple algorithms for checking membership in inductively and co-inductively defined sets; §21.6 considers more refined algorithms.][§21.5 导出检查归纳定义集与共归纳定义集成员资格的简单算法；§21.6 考虑更精细的算法。]

#bi[These algorithms are applied to subtyping for the important special case of “regular” infinite types in §21.7.][§21.7 把这些算法应用于「正则」无限类型这一重要的特殊情形下的子类型化。]

#bi[§21.8 introduces µ-types as a finite notation for representing infinite types and proves that the more complex (but finitely implementable) subtype relation on µ-types corresponds to the ordinary coinductive definition of subtyping between infinite types.][§21.8 引入 µ-类型，作为表示无限类型的有限记法，并证明 µ-类型上更复杂（但可有限实现）的子类型关系对应于无限类型之间子类型化的通常共归纳定义。]

#bi[§21.9 proves termination of the subtyping algorithm for µ-types.][§21.9 证明 µ-类型子类型化算法的终止性。]

#bi[§21.10 compares this algorithm with another algorithm due to Amadio and Cardelli.][§21.10 将该算法与 Amadio 和 Cardelli 提出的另一算法进行比较。]

#bi[§21.11 briefly discusses iso-recursive types.][§21.11 简要讨论同构递归类型。]

#sec("21.1", [Induction and Coinduction], [归纳与共归纳])

#bi[Assume we have fixed some universal set $U$ as the domain of discourse for our inductive and coinductive definitions.][假定我们固定某个全集 $U$，作为归纳定义与共归纳定义的论域。]

#bi[$U$ represents the set of “everything in the world,” and the role of an inductive or coinductive definition will be to pick out some subset of $U$.][$U$ 表示「世界上一切事物」的集合，而归纳定义或共归纳定义的作用是挑出 $U$ 的某个子集。]

#bi[(Later on, we are going to choose $U$ to be the set of all pairs of types, so that subsets of $U$ are relations on types. For the present discussion, an arbitrary set $U$ will do.)][（后面我们会取 $U$ 为所有类型对构成的集合，于是 $U$ 的子集就是类型上的关系。就目前的讨论而言，任意的集合 $U$ 都可以。）]

#thm("Definition", "定义", "21.1.1", "", "")

#bi[A function $F in cal(P)(U) -> cal(P)(U)$ is *monotone* if $X subset.eq Y$ implies][函数 $F in cal(P)(U) -> cal(P)(U)$ 是*单调的*，若 $X subset.eq Y$ 蕴含]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ F(X) subset.eq F(Y). quad square $]
]

#bi[(Recall that $cal(P)(U)$ is the set of all subsets of $U$.)][（回忆一下，$cal(P)(U)$ 是 $U$ 的所有子集构成的集合。）]

#bi[In the following, we assume that $F$ is some monotone function on $cal(P)(U)$.][下文中，我们假定 $F$ 是 $cal(P)(U)$ 上的某个单调函数。]

#bi[We often refer to $F$ as a *generating function*.][我们常把 $F$ 称为*生成函数*。]

#thm("Definition", "定义", "21.1.2", "", "")

#bi[Let $X$ be a subset of $U$.][设 $X$ 是 $U$ 的子集。]

#bi[1. $X$ is *$F$-closed* if $F(X) subset.eq X$. 2. $X$ is *$F$-consistent* if $X subset.eq F(X)$.][（1）若 $F(X) subset.eq X$，则称 $X$ 是 *$F$-闭的*。（2）若 $X subset.eq F(X)$，则称 $X$ 是 *$F$-一致的*。]

#bi[3. $X$ is a *fixed point* of $F$ if $F(X) = X$. #h(1fr) □][（3）若 $F(X) = X$，则称 $X$ 是 $F$ 的*不动点*。#h(1fr) □]

#p2[A useful intuition for these definitions is to think of the elements of $U$ as some sort of statements or assertions, and of $F$ as representing a “justification” relation that, given some set of statements (premises), tells us what new statements (conclusions) follow from them.][
  对这些定义有一个有用的直观：把 $U$ 的元素看作某种陈述或断言，把 $F$ 看作表示一种「证成」关系——给定一组陈述（前提），它告诉我们由这些前提能推出哪些新陈述（结论）。
]

#bi[An $F$-closed set, then, is one that cannot be made any bigger by adding elements justified by $F$—it already contains all the conclusions that are justified by its members.][于是，$F$-闭集是这样一种集合：加入由 $F$ 证成的元素不能使它再变大——它已经包含其成员所证成的所有结论。]

#bi[An $F$-consistent set, on the other hand, is one that is “self-justifying”: every assertion in it is justified by other assertions that are also in it.][另一方面，$F$-一致集是「自证成」的集合：其中每个断言都由同样位于其中的其他断言所证成。]

#bi[A fixed point of $F$ is a set that is both closed and consistent: it includes all the justifications required by its members, all the conclusions that follow from its members, and nothing else.][$F$ 的不动点既是闭的又是一致的集合：它包含其成员所需的所有证成、由其成员推出的所有结论，且不含其他东西。]

#thm("Example", "例", "21.1.3", "", "")

#bi[Consider the following generating function on the three-element universe $U = {a, b, c}$:][考虑三元全集 $U = {a, b, c}$ 上的如下生成函数：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #grid(columns: (1fr, 1fr), align: center, row-gutter: 3pt,
    $E_1(emptyset) = {c}$, $E_1({a, b}) = {c}$,
    $E_1({a}) = {c}$, $E_1({a, c}) = {b, c}$,
    $E_1({b}) = {c}$, $E_1({b, c}) = {a, b, c}$,
    $E_1({c}) = {b, c}$, $E_1({a, b, c}) = {a, b, c}$,
  )
]

#bi[There is just one $E_1$-closed set—${a, b, c}$—and four $E_1$-consistent sets—$emptyset$, ${c}$, ${b, c}$, ${a, b, c}$.][只有一个 $E_1$-闭集——${a, b, c}$——以及四个 $E_1$-一致集——$emptyset$、${c}$、${b, c}$、${a, b, c}$。]

#bi[$E_1$ can be represented compactly by a collection of inference rules:][$E_1$ 可以用一组推理规则紧凑地表示：]

#grid(columns: (1fr, 1fr, 1fr, 1fr, 1fr), column-gutter: 4pt,
  rule-box(premises: (), conclusion: ([$c$],)),
  rule-box(premises: (([$a$],),), conclusion: ([$c$],)),
  rule-box(premises: (([$b$],),), conclusion: ([$c$],)),
  rule-box(premises: (([$c$],),), conclusion: ([$b$],)),
  rule-box(premises: (([$b$], [$c$]),), conclusion: ([$a$],)),
)

#bi[Each rule states that if all of the elements above the bar are in the input set, then the element below is in the output set.][每条规则都说明：若横线上方的所有元素都在输入集合中，则横线下方的元素在输出集合中。]

#thm("Theorem", "定理", "21.1.4", [Knaster-Tarski (Tarski, 1955)], [Knaster-Tarski（Tarski，1955）])

#bi[1. The intersection of all $F$-closed sets is the least fixed point of $F$.][（1）所有 $F$-闭集的交集是 $F$ 的最小不动点。]

#bi[2. The union of all $F$-consistent sets is the greatest fixed point of $F$. #h(1fr) □][（2）所有 $F$-一致集的并集是 $F$ 的最大不动点。#h(1fr) □]

#bi[*Proof:* We consider only part (2); the proof of part (1) is symmetric.][*证明：*我们只考虑第（2）部分；第（1）部分的证明是对称的。]

#bi[Let $C = {X | X subset.eq F(X)}$ be the collection of all $F$-consistent sets, and let $P$ be the union of all these sets.][令 $C = {X | X subset.eq F(X)}$ 为所有 $F$-一致集的汇聚，令 $P$ 为所有这些集合的并。]

#bi[Taking into account the fact that $F$ is monotone and that, for any $X in C$, we know both that $X$ is $F$-consistent and that $X subset.eq P$,][考虑到 $F$ 单调，且对任意 $X in C$，我们既知道 $X$ 是 $F$-一致的，也知道 $X subset.eq P$，]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ P = union.big_(X in C) X $]
]

#bi[we obtain $X subset.eq F(X) subset.eq F(P)$.][便得到 $X subset.eq F(X) subset.eq F(P)$。]

#bi[Consequently, $P = union.big_(X in C) X subset.eq F(P)$, i.e. $P$ is $F$-consistent.][因此 $P = union.big_(X in C) X subset.eq F(P)$，即 $P$ 是 $F$-一致的。]

#bi[Moreover, by its definition, $P$ is the largest $F$-consistent set.][此外，按定义，$P$ 是最大的 $F$-一致集。]

#bi[Using the monotonicity of $F$ again, we obtain $F(P) subset.eq F(F(P))$.][再次利用 $F$ 的单调性，得到 $F(P) subset.eq F(F(P))$。]

#bi[This means, by the definition of $C$, that $F(P) in C$.][按 $C$ 的定义，这意味着 $F(P) in C$。]

#bi[Hence, as for any member of $C$, we have $F(P) subset.eq P$, i.e. $P$ is $F$-closed.][于是，正如对 $C$ 的任意成员一样，我们有 $F(P) subset.eq P$，即 $P$ 是 $F$-闭的。]

#bi[Now we have established both that $P$ is the largest $F$-consistent set and that $P$ is a fixed point of $F$, so $P$ is the largest fixed point. #h(1fr) □][现在我们既已证明 $P$ 是最大的 $F$-一致集，又证明了 $P$ 是 $F$ 的不动点，所以 $P$ 是最大不动点。#h(1fr) □]

#thm("Definition", "定义", "21.1.5", "", "")

#bi[The least fixed point of $F$ is written $mu F$. The greatest fixed point of $F$ is written $nu F$. #h(1fr) □][$F$ 的最小不动点记作 $mu F$。$F$ 的最大不动点记作 $nu F$。#h(1fr) □]

#thm("Example", "例", "21.1.6", "", "")

#bi[For the sample generating function $E_1$ shown above, we have $mu E_1 = nu E_1 = {a, b, c}$. #h(1fr) □][对上面给出的示例生成函数 $E_1$，有 $mu E_1 = nu E_1 = {a, b, c}$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.1.7 [«]]: Suppose a generating function $E_2$ on the universe ${a, b, c}$ is defined by the following inference rules:][#text(weight: "bold")[练习 21.1.7［«］]：设全集 ${a, b, c}$ 上的生成函数 $E_2$ 由如下推理规则定义：]

#grid(columns: (1fr, 1fr, 1fr), column-gutter: 8pt,
  rule-box(premises: (([$c$],),), conclusion: ([$a$],)),
  rule-box(premises: (([$a$],),), conclusion: ([$b$],)),
  rule-box(premises: (([$b$],),), conclusion: ([$c$],)),
)

#bi[Write out the set of pairs in the relation $E_2$ explicitly, as we did for $E_1$ above.][请像上面处理 $E_1$ 那样，明确写出关系 $E_2$ 中的对集合。]

#bi[List all the $E_2$-closed and $E_2$-consistent sets. What are $mu E_2$ and $nu E_2$? #h(1fr) □][列出所有 $E_2$-闭集与 $E_2$-一致集。$mu E_2$ 与 $nu E_2$ 分别是什么？#h(1fr) □]

#p2[Note that $mu F$ itself is $F$-closed (hence, it is the smallest $F$-closed set) and that $nu F$ is $F$-consistent (hence, it is the largest $F$-consistent set).][
  注意 $mu F$ 本身是 $F$-闭的（因此它是最小的 $F$-闭集），而 $nu F$ 是 $F$-一致的（因此它是最大的 $F$-一致集）。
]

#bi[This observation gives us a pair of fundamental reasoning tools:][这一观察给我们提供了两件基本的推理工具：]

#thm("Corollary", "推论", "21.1.8", [of 21.1.4], [21.1.4 的推论])

#bi[1. *Principle of induction:* If $X$ is $F$-closed, then $mu F subset.eq X$.][（1）*归纳原则：*若 $X$ 是 $F$-闭的，则 $mu F subset.eq X$。]

#bi[2. *Principle of coinduction:* If $X$ is $F$-consistent, then $X subset.eq nu F$. #h(1fr) □][（2）*共归纳原则：*若 $X$ 是 $F$-一致的，则 $X subset.eq nu F$。#h(1fr) □]

#p2[The intuition behind these principles comes from thinking of the set $X$ as a predicate, represented as its characteristic set—the subset of $U$ for which the predicate is true; showing that property $X$ holds of an element $x$ is the same as showing that $x$ is in the set $X$.][
  这些原则背后的直观来自把集合 $X$ 看作一个谓词，用它的特征集来表示——即 $U$ 中使该谓词为真的子集；证明元素 $x$ 具有性质 $X$，与证明 $x$ 属于集合 $X$ 是同一回事。
]

#bi[Now, the induction principle says that any property whose characteristic set is closed under $F$ (i.e., the property is preserved by $F$) is true of all the elements of the inductively defined set $mu F$.][于是，归纳原则说的是：任何特征集在 $F$ 下封闭（即该性质被 $F$ 保持）的性质，对归纳定义集 $mu F$ 的所有元素都成立。]

#p2[The coinduction principle, on the other hand, gives us a method for establishing that an element $x$ is in the coinductively defined set $nu F$.][
  另一方面，共归纳原则给我们提供了一种方法，用来证明元素 $x$ 属于共归纳定义集 $nu F$。
]

#bi[To show $x in nu F$, it suffices to find a set $X$ such that $x in X$ and $X$ is $F$-consistent.][要证明 $x in nu F$，只需找到一个集合 $X$，使得 $x in X$ 且 $X$ 是 $F$-一致的。]

#bi[Although it is a little less familiar than induction, the principle of coinduction is central to many areas of computer science; for example, it is the main proof technique in theories of concurrency based on bisimulation, and it lies at the heart of many model checking algorithms.][虽然共归纳原则不如归纳那么熟悉，但它在计算机科学的许多领域都处于核心地位；例如，它是基于互模拟的并发理论中的主要证明技术，也是许多模型检测算法的核心。]

#p2[The principles of induction and coinduction are used heavily throughout the chapter.][
  归纳原则与共归纳原则贯穿本章，被大量使用。
]

#bi[We do not write out every inductive argument in terms of generating functions and predicates; instead, in the interest of brevity, we often rely on familiar abbreviations such as structural induction.][我们不会把每个归纳论证都按生成函数与谓词写出来；相反，为了简洁，我们常常依赖结构归纳这类熟悉的简写形式。]

#bi[Coinductive arguments are presented more explicitly.][共归纳论证则会讲得更明确一些。]

#bi[#text(weight: "bold")[Exercise 21.1.9 [Recommended, «««]]: Show that the principles of ordinary induction on natural numbers (2.4.1) and lexicographic induction on pairs of numbers (2.4.4) follow from the principle of induction in 21.1.8. #h(1fr) □][#text(weight: "bold")[练习 21.1.9［推荐，«««］]：证明自然数上的普通归纳原则（2.4.1）与数对上的字典序归纳原则（2.4.4）都可由 21.1.8 中的归纳原则推出。#h(1fr) □]

#sec("21.2", [Finite and Infinite Types], [有限类型与无限类型])

#bi[We are going to instantiate the general definitions of greatest fixed points and the coinductive proof method with the specifics of subtyping.][我们准备用子类型化的具体内容，来实例化最大不动点的一般定义与共归纳证明方法。]

#bi[Before we can do this, though, we need to show precisely how to view types as (finite or infinite) trees.][不过，在此之前，我们需要精确说明如何把类型看作（有限或无限的）树。]

#p2[For brevity, we deal in this chapter with just three type constructors: $arrow.r$, $times$, and $"Top"$.][
  为简洁起见，本章只处理三个类型构造子：$arrow.r$、$times$ 与 $"Top"$。
]

#bi[We represent types as (possibly infinite) trees with nodes labeled by one of the symbols $arrow.r$, $times$, or $"Top"$.][我们把类型表示为（可能无限的）树，其结点用符号 $arrow.r$、$times$ 或 $"Top"$ 之一标记。]

#bi[The definition is specialized to our present needs; for a general treatment of infinite labeled trees see Courcelle (1983).][这个定义是针对当前需要特化的；关于无限带标号树的一般处理，见 Courcelle（1983）。]

#p2[We write ${1, 2}^*$ for the set of sequences of 1s and 2s.][
  用 ${1, 2}^*$ 表示由 1 与 2 构成的序列的集合。
]

#bi[Recall that the empty sequence is written $bullet$, and $i^k$ stands for $k$ copies of $i$.][回忆一下，空序列记作 $bullet$，而 $i^k$ 表示 $k$ 个 $i$。]

#bi[If $pi$ and $sigma$ are sequences, then $pi, sigma$ denotes the concatenation of $pi$ and $sigma$.][若 $pi$ 与 $sigma$ 是序列，则 $pi, sigma$ 表示 $pi$ 与 $sigma$ 的连接。]

#thm("Definition", "定义", "21.2.1", "", "")

#bi[A *tree type* (or, simply, a *tree*) is a partial function $T in {1, 2}^* harpoon.rt {arrow.r, times, "Top"}$ satisfying the following constraints:][*树类型*（或简称*树*）是满足下列约束的部分函数 $T in {1, 2}^* harpoon.rt {arrow.r, times, "Top"}$：]

#bi[• $T(bullet)$ is defined;][• $T(bullet)$ 有定义；]

#bi[• if $T(pi, sigma)$ is defined then $T(pi)$ is defined;][• 若 $T(pi, sigma)$ 有定义，则 $T(pi)$ 有定义；]

#bi[• if $T(pi) = arrow.r$ or $T(pi) = times$ then $T(pi, 1)$ and $T(pi, 2)$ are defined;][• 若 $T(pi) = arrow.r$ 或 $T(pi) = times$，则 $T(pi, 1)$ 与 $T(pi, 2)$ 有定义；]

#bi[• if $T(pi) = "Top"$ then $T(pi, 1)$ and $T(pi, 2)$ are undefined.][• 若 $T(pi) = "Top"$，则 $T(pi, 1)$ 与 $T(pi, 2)$ 无定义。]

#bi[A tree type $T$ is *finite* if $"dom"(T)$ is finite. The set of all tree types is written $cal(T)$; the subset of all finite tree types is written $cal(T)_f$. #h(1fr) □][若 $"dom"(T)$ 有限，则称树类型 $T$ 是*有限的*。所有树类型构成的集合记作 $cal(T)$；所有有限树类型构成的子集记作 $cal(T)_f$。#h(1fr) □]

#p2[For notational convenience, we write $"Top"$ for the tree $T$ with $T(bullet) = "Top"$.][
  为记号方便，我们用 $"Top"$ 表示满足 $T(bullet) = "Top"$ 的树 $T$。
]

#bi[When $T_1$ and $T_2$ are trees, we write $T_1 times T_2$ for the tree with $(T_1 times T_2)(bullet) = times$ and $(T_1 times T_2)(i, pi) = T_i (pi)$ and $T_1 -> T_2$ for the tree with $(T_1 -> T_2)(bullet) = arrow.r$ and $(T_1 -> T_2)(i, pi) = T_i (pi)$, for $i = 1, 2$.][当 $T_1$ 与 $T_2$ 是树时，我们用 $T_1 times T_2$ 表示满足 $(T_1 times T_2)(bullet) = times$ 且 $(T_1 times T_2)(i, pi) = T_i (pi)$ 的树；用 $T_1 -> T_2$ 表示满足 $(T_1 -> T_2)(bullet) = arrow.r$ 且 $(T_1 -> T_2)(i, pi) = T_i (pi)$ 的树，其中 $i = 1, 2$。]

#bi[For example, $("Top" times "Top") -> "Top"$ denotes the finite tree type $T$ defined by the function with $T(bullet) = arrow.r$ and $T(1) = times$ and $T(2) = T(1, 1) = T(1, 2) = "Top"$.][例如，$("Top" times "Top") -> "Top"$ 表示由函数 $T(bullet) = arrow.r$、$T(1) = times$、$T(2) = T(1, 1) = T(1, 2) = "Top"$ 定义的有限树类型 $T$。]

#bi[We use ellipses informally for describing non-finite tree types.][我们用省略号非形式地描述非有限树类型。]

#bi[For example, $"Top" -> ("Top" -> ("Top" -> dots.c))$ corresponds to the type $T$ defined by $T(2^k) = arrow.r$, for all $k >= 0$, and $T(2^k, 1) = "Top"$, for all $k >= 0$.][例如，$"Top" -> ("Top" -> ("Top" -> dots.c))$ 对应于这样的类型 $T$：对所有 $k >= 0$，$T(2^k) = arrow.r$；对所有 $k >= 0$，$T(2^k, 1) = "Top"$。]

#bi[Figure 21-1 illustrates these conventions.][图 21-1 说明了这些约定。]

#p2[The set of finite tree types can be defined more compactly by a grammar:][
  有限树类型的集合可以用文法更紧凑地定义：
]

#grammar((
  ([$T$], [$"Top" | T times T | T -> T$]),
))

#bi[Formally, $cal(T)_f$ is the least fixed point of the generating function described by the grammar.][形式地说，$cal(T)_f$ 是该文法所描述的生成函数的最小不动点。]

#bi[The universe of this generating function is the set of all finite and infinite trees labeled with $"Top"$, $arrow.r$, and $times$ (i.e., the set formed by generalizing Definition 21.2.1 by dropping its two last conditions).][该生成函数的论域，是所有以 $"Top"$、$arrow.r$ 与 $times$ 标记的有限树与无限树构成的集合（即把定义 21.2.1 推广、去掉最后两条限制后形成的集合）。]

#bi[The whole set $cal(T)$ can be derived from the same generating function by taking the greatest fixed point instead of the least.][整个集合 $cal(T)$ 可由同一生成函数取最大不动点而非最小不动点得到。]

#fig("assets/fig/fig_p308_0.png", [Figure 21-1: Sample tree types.], [图 21-1：树类型的示例。], 100)

#bi[#text(weight: "bold")[Exercise 21.2.2 [Recommended, ««]]: Following the ideas in the previous paragraph, suggest a universe $U$ and a generating function $F in cal(P)(U) -> cal(P)(U)$ such that the set of finite tree types $cal(T)_f$ is the least fixed point of $F$ and the set of all tree types $cal(T)$ is its greatest fixed point. #h(1fr) □][#text(weight: "bold")[练习 21.2.2［推荐，««］]：按照上一段的思路，给出一个全集 $U$ 与生成函数 $F in cal(P)(U) -> cal(P)(U)$，使得有限树类型的集合 $cal(T)_f$ 是 $F$ 的最小不动点，而所有树类型的集合 $cal(T)$ 是它的最大不动点。#h(1fr) □]

#sec("21.3", [Subtyping], [子类型化])

#bi[We define subtype relations on finite tree types and on tree types in general as least and greatest fixed points, respectively, of monotone functions on certain universes.][我们把有限树类型上以及一般树类型上的子类型关系，分别定义为某些论域上单调函数的最小不动点与最大不动点。]

#bi[For subtyping on finite tree types the universe is the set $cal(T)_f times cal(T)_f$ of pairs of finite tree types; our generating function will map subsets of this universe—that is, relations on $cal(T)_f$—to other subsets, and their fixed points will also be relations on $cal(T)_f$.][对有限树类型上的子类型化，论域是有限树类型对构成的集合 $cal(T)_f times cal(T)_f$；我们的生成函数把该论域的子集——即 $cal(T)_f$ 上的关系——映到其他子集，其不动点同样是 $cal(T)_f$ 上的关系。]

#bi[For subtyping on arbitrary (finite or infinite) trees, the universe is $cal(T) times cal(T)$.][对任意（有限或无限）树上的子类型化，论域是 $cal(T) times cal(T)$。]

#thm("Definition", "定义", "21.3.1", [Finite subtyping], [有限子类型化])

#bi[Two finite tree types $S$ and $T$ are in the subtype relation (“$S$ is a subtype of $T$”) if $(S, T) in mu S_f$, where the monotone function $S_f in cal(P)(cal(T)_f times cal(T)_f) -> cal(P)(cal(T)_f times cal(T)_f)$ is defined by][两个有限树类型 $S$ 与 $T$ 属于子类型关系（「$S$ 是 $T$ 的子类型」），若 $(S, T) in mu S_f$，其中单调函数 $S_f in cal(P)(cal(T)_f times cal(T)_f) -> cal(P)(cal(T)_f times cal(T)_f)$ 定义为]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ S_f (R) = & {(T, "Top") | T in cal(T)_f} \
    & union {(S_1 times S_2, T_1 times T_2) | (S_1, T_1), (S_2, T_2) in R} \
    & union {(S_1 -> S_2, T_1 -> T_2) | (T_1, S_1), (S_2, T_2) in R}. $]
]

#bi[This generating function precisely captures the effect of the standard definition of the subtype relation by a collection of inference rules:][这个生成函数恰好刻画了用一组推理规则对子类型关系所作的标准定义的效果：]

#grid(columns: (1fr, 1fr, 1fr), column-gutter: 10pt,
  rule-box(premises: (), conclusion: ([$T <: "Top"$],)),
  rule-box(premises: (([$S_1 <: T_1$], [$S_2 <: T_2$]),), conclusion: ([$S_1 times S_2 <: T_1 times T_2$],)),
  rule-box(premises: (([$T_1 <: S_1$], [$S_2 <: T_2$]),), conclusion: ([$S_1 -> S_2 <: T_1 -> T_2$],)),
)

#bi[The statement $S <: T$ above the line in the second and third rules should be read as “if the pair $(S, T)$ is in the argument to $S_f$” and below the line as “then $(S, T)$ is in the result.” #h(1fr) □][第二条与第三条规则横线上方的陈述 $S <: T$ 应读作「若序对 $(S, T)$ 在 $S_f$ 的参数中」，横线下方的陈述应读作「则 $(S, T)$ 在结果中」。#h(1fr) □]

#thm("Definition", "定义", "21.3.2", [Infinite subtyping], [无限子类型化])

#bi[Two (finite or infinite) tree types $S$ and $T$ are in the subtype relation if $(S, T) in nu S$, where $S in cal(P)(cal(T) times cal(T)) -> cal(P)(cal(T) times cal(T))$ is defined by:][两个（有限或无限）树类型 $S$ 与 $T$ 属于子类型关系，若 $(S, T) in nu S$，其中 $S in cal(P)(cal(T) times cal(T)) -> cal(P)(cal(T) times cal(T))$ 定义为：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ S(R) = & {(T, "Top") | T in cal(T)} \
    & union {(S_1 times S_2, T_1 times T_2) | (S_1, T_1), (S_2, T_2) in R} \
    & union {(S_1 -> S_2, T_1 -> T_2) | (T_1, S_1), (S_2, T_2) in R}. $]
]

#bi[Note that the inference rule presentation of this relation is precisely the same as for the inductive relation above: all that changes is that we consider a larger universe of types and take a greatest instead of a least fixed point. #h(1fr) □][注意，这个关系的推理规则表述与上面归纳关系的表述完全相同：改变的只是我们考虑更大的类型论域，并取最大不动点而非最小不动点。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.3.3 [«]]: Check that $nu S$ is not the whole of $cal(T) times cal(T)$ by exhibiting a pair $(S, T)$ that is not in $nu S$. #h(1fr) □][#text(weight: "bold")[练习 21.3.3［«］]：给出一个不在 $nu S$ 中的对 $(S, T)$，以验证 $nu S$ 不是整个 $cal(T) times cal(T)$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.3.4 [«]]: Is there a pair of types $(S, T)$ that is related by $nu S$, but not by $mu S$? What about a pair of types $(S, T)$ that is related by $nu S_f$, but not by $mu S_f$? #h(1fr) □][#text(weight: "bold")[练习 21.3.4［«］]：是否存在由 $nu S$ 关联、但不由 $mu S$ 关联的类型对 $(S, T)$？那么由 $nu S_f$ 关联、但不由 $mu S_f$ 关联的类型对 $(S, T)$ 又如何？#h(1fr) □]

#p2[One fundamental property of the subtype relation on infinite tree types—the fact that it is transitive—should be verified right away.][
  无限树类型上子类型关系的一项基本性质——传递性——应当立即加以验证。
]

#bi[(We have already seen in §16.1 that subtyping on finite types is transitive.)][（我们已在 §16.1 看到有限类型上的子类型化是传递的。）]

#bi[If the subtype relation were not transitive, the critical property of preservation of types under evaluation would immediately fail.][如果子类型关系不是传递的，那么「求值下类型的维型性」这一关键性质就会立刻失效。]

#bi[To see this, suppose that there were types $S$, $T$, and $U$ with $S <: T$ and $T <: U$ but not $S <: U$.][为看清这一点，假设存在类型 $S$、$T$、$U$，使得 $S <: T$、$T <: U$，但并非 $S <: U$。]

#bi[Let $s$ be a value of type $S$ and $f$ a function of type $U -> "Top"$.][令 $s$ 是类型 $S$ 的值，$f$ 是类型 $U -> "Top"$ 的函数。]

#bi[Then the term $(lambda x : T . f x) s$ could be typed, using the rule of subsumption once for each application, but this term reduces in one step to the ill-typed term $f s$.][那么项 $(lambda x : T . f x) s$ 可以被定型（每次应用使用一次包含规则），但该项一步归约到不良类型的项 $f s$。]

#thm("Definition", "定义", "21.3.5", "", "")

#bi[A relation $R subset.eq U times U$ is *transitive* if $R$ is closed under the monotone function $"TR"(R) = {(x, y) | exists z in U. (x, z), (z, y) in R}$—i.e., if $"TR"(R) subset.eq R$. #h(1fr) □][关系 $R subset.eq U times U$ 是*传递的*，若 $R$ 在单调函数 $"TR"(R) = {(x, y) | exists z in U. (x, z), (z, y) in R}$ 下封闭——即 $"TR"(R) subset.eq R$。#h(1fr) □]

#thm("Lemma", "引理", "21.3.6", "", "")

#bi[Let $F in cal(P)(U times U) -> cal(P)(U times U)$ be a monotone function. If $"TR"(F(R)) subset.eq F("TR"(R))$ for any $R subset.eq U times U$, then $nu F$ is transitive. #h(1fr) □][设 $F in cal(P)(U times U) -> cal(P)(U times U)$ 是单调函数。若对任意 $R subset.eq U times U$ 都有 $"TR"(F(R)) subset.eq F("TR"(R))$，则 $nu F$ 是传递的。#h(1fr) □]

#bi[*Proof:* Since $nu F$ is a fixed point, $nu F = F(nu F)$, implying $"TR"(nu F) = "TR"(F(nu F))$.][*证明：*由于 $nu F$ 是不动点，$nu F = F(nu F)$，故 $"TR"(nu F) = "TR"(F(nu F))$。]

#bi[Therefore, by the lemma’s assumption, $"TR"(nu F) subset.eq F("TR"(nu F))$.][因此，由引理的假设，$"TR"(nu F) subset.eq F("TR"(nu F))$。]

#bi[In other words, $"TR"(nu F)$ is $F$-consistent, so, by the principle of coinduction, $"TR"(nu F) subset.eq nu F$.][换言之，$"TR"(nu F)$ 是 $F$-一致的，于是由共归纳原则，$"TR"(nu F) subset.eq nu F$。]

#bi[Equivalently, $nu F$ is transitive by Definition 21.3.5. #h(1fr) □][等价地，由定义 21.3.5，$nu F$ 是传递的。#h(1fr) □]

#p2[This lemma is reminiscent of the traditional technique for establishing redundancy of the transitivity rule in inference systems, often called “cut-elimination proofs” (see §16.1).][
  这个引理让人想起在推理系统中证明传递规则冗余的传统技术，通常称为「切消除证明」（见 §16.1）。
]

#bi[The condition $"TR"(F(R)) subset.eq F("TR"(R))$ corresponds to the crucial step in this technique: given that a certain statement can be obtained by taking some statements from $R$, applying rules from $F$, and then applying the rule of transitivity $"TR"$, we argue that the statement can instead be obtained by reversing the steps—first applying the rule of transitivity, and then rules from $F$.][条件 $"TR"(F(R)) subset.eq F("TR"(R))$ 对应这一技术中的关键步骤：已知某个陈述可以通过从 $R$ 中取一些陈述、应用 $F$ 中的规则、再应用传递规则 $"TR"$ 得到，我们论证该陈述也可以反过来得到——先应用传递规则，再应用 $F$ 中的规则。]

#bi[We use the lemma to establish transitivity of the subtype relation.][我们用这个引理来建立子类型关系的传递性。]

#thm("Theorem", "定理", "21.3.7", "", "")

#bi[$nu S$ is transitive. #h(1fr) □][$nu S$ 是传递的。#h(1fr) □]

#bi[*Proof:* By Lemma 21.3.6, it suffices to show that $"TR"(S(R)) subset.eq S("TR"(R))$ for any $R subset.eq cal(T) times cal(T)$.][*证明：*由引理 21.3.6，只需证明对任意 $R subset.eq cal(T) times cal(T)$ 有 $"TR"(S(R)) subset.eq S("TR"(R))$。]

#bi[Let $(S, T) in "TR"(S(R))$. By the definition of $"TR"$, there exists some $U in cal(T)$ such that $(S, U), (U, T) in S(R)$.][设 $(S, T) in "TR"(S(R))$。由 $"TR"$ 的定义，存在某个 $U in cal(T)$ 使得 $(S, U), (U, T) in S(R)$。]

#bi[Our goal is to show that $(S, T) in S("TR"(R))$. Consider the possible shapes of $U$.][我们的目标是证明 $(S, T) in S("TR"(R))$。考虑 $U$ 的可能形状。]

#bi[*Case:* $U = "Top"$. Since $(U, T) in S(R)$, the definition of $S$ implies that $T$ must be $"Top"$.][*情形：*$U = "Top"$。由于 $(U, T) in S(R)$，由 $S$ 的定义可知 $T$ 必为 $"Top"$。]

#bi[But $(A, "Top") in S(Q)$ for any $A$ and $Q$; in particular, $(S, T) = (S, "Top") in S("TR"(R))$.][但对任意 $A$ 与 $Q$ 都有 $(A, "Top") in S(Q)$；特别地，$(S, T) = (S, "Top") in S("TR"(R))$。]

#bi[*Case:* $U = U_1 times U_2$. If $T = "Top"$, then $(S, T) in S("TR"(R))$ as in the previous case.][*情形：*$U = U_1 times U_2$。若 $T = "Top"$，则同上一情形可得 $(S, T) in S("TR"(R))$。]

#bi[Otherwise, $(U, T) in S(R)$ implies $T = T_1 times T_2$, with $(U_1, T_1), (U_2, T_2) in R$.][否则，由 $(U, T) in S(R)$ 得 $T = T_1 times T_2$，且 $(U_1, T_1), (U_2, T_2) in R$。]

#bi[Similarly, $(S, U) in S(R)$ implies $S = S_1 times S_2$, with $(S_1, U_1), (S_2, U_2) in R$.][类似地，由 $(S, U) in S(R)$ 得 $S = S_1 times S_2$，且 $(S_1, U_1), (S_2, U_2) in R$。]

#bi[By the definition of $"TR"$, we have $(S_1, T_1), (S_2, T_2) in "TR"(R)$, from which $(S_1 times S_2, T_1 times T_2) in S("TR"(R))$ follows from the definition of $S$.][由 $"TR"$ 的定义，有 $(S_1, T_1), (S_2, T_2) in "TR"(R)$，再由 $S$ 的定义推出 $(S_1 times S_2, T_1 times T_2) in S("TR"(R))$。]

#bi[*Case:* $U = U_1 -> U_2$. Similar. #h(1fr) □][*情形：*$U = U_1 -> U_2$。类似。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.3.8 [Recommended, ««]]: Show that the subtype relation on infinite tree types is also reflexive. #h(1fr) □][#text(weight: "bold")[练习 21.3.8［推荐，««］]：证明无限树类型上的子类型关系也是自反的。#h(1fr) □]

#p2[The following section continues the discussion of transitivity by comparing its treatment in standard accounts of subtyping for finite types and in the present account of subtyping for infinite tree types.][
  下一节继续讨论传递性，比较有限类型子类型化的标准论述与本节对无限树类型子类型化的论述中对它的处理。
]

#bi[It can be skipped or skimmed on a first reading.][初读时可以跳过或略读。]

#sec("21.4", [A Digression on Transitivity], [关于传递性的题外话])

#bi[We saw in Chapter 16 that standard formulations of inductively defined subtype relations generally come in two forms: a declarative presentation that is optimized for readability and an algorithmic presentation that corresponds more or less directly to an implementation.][第 16 章已经看到，归纳定义的子类型关系的标准表述一般有两种形式：为可读性优化的声明式表述，以及或多或少直接对应实现的算法式表述。]

#bi[In simple systems, the two presentations are fairly similar; in more complex systems, they can be quite different, and proving that they define the same relation on types can pose a significant challenge.][在简单系统中，两种表述相当接近；在更复杂的系统中，它们可能差别很大，而证明它们定义类型上的同一关系可能是一项重大挑战。]

#bi[(We will see an example of this in Chapter 28; many others have been studied.)][（我们将在第 28 章看到一个例子；还有许多其他例子已被研究。）]

#p2[One of the most distinctive differences between declarative and algorithmic presentations is that declarative presentations include an explicit rule of transitivity—if $S <: U$ and $U <: T$ then $S <: T$—while algorithmic systems do not.][
  声明式表述与算法式表述最显著的区别之一是：声明式表述包含一条显式的传递规则——若 $S <: U$ 且 $U <: T$，则 $S <: T$——而算法式系统不包含。
]

#bi[This rule is useless in an algorithm, since applying it in a goal-directed manner would involve guessing $U$.][这条规则在算法中毫无用处，因为以目标导向的方式应用它需要猜测 $U$。]

#p2[The rule of transitivity plays two useful roles in declarative systems.][
  传递规则在声明式系统中有两个有用的作用。
]

#bi[First, it makes it obvious to the reader that the subtype relation is, indeed, transitive.][第一，它让读者一眼看出子类型关系确实是传递的。]

#bi[Second, transitivity often allows other rules to be stated in simpler, more primitive forms; in algorithmic presentations, these simple rules need to be combined into heavier mega-rules that take into account all possible combinations of the simpler ones.][第二，传递性常常允许其他规则以更简单、更原始的形式陈述；在算法式表述中，这些简单规则需要合并成更笨重的「巨型规则」，把简单规则的所有可能组合都考虑进去。]

#bi[For example, in the presence of transitivity, the rules for “depth subtyping” within record fields, “width subtyping” by adding new fields, and “permutation” of fields can be stated separately, making them all easier to understand, as we did in §15.2.][例如，在存在传递性时，记录字段内部的「深度子类型化」、通过增加新字段实现的「宽度子类型化」以及字段的「置换」可以分别陈述，使它们都更易于理解，正如我们在 §15.2 所做的那样。]

#bi[Without transitivity, the three rules must be merged into a single one that takes width, depth, and permutation into account all at once, as we did in §16.1.][没有传递性时，这三条规则必须合并成一条同时考虑宽度、深度与置换的规则，正如我们在 §16.1 所做的那样。]

#p2[Somewhat surprisingly, the possibility of giving a declarative presentation with the rule of transitivity turns out to be a consequence of a “trick” that can be played with inductive, but not coinductive, definitions.][
  有点令人惊讶的是，能够给出带传递规则的声明式表述，其实是只能对归纳定义（而不能对共归纳定义）玩的一个「把戏」的结果。
]

#bi[To see why, observe that the property of transitivity is a closure property—it demands that the subtype relation be closed under the transitivity rule.][要看清原因，注意传递性是一种闭包性质——它要求子类型关系在传递规则下封闭。]

#bi[Since the subtype relation for finite types is itself defined as the closure of a set of rules, we can achieve closure under transitivity simply by adding it to the other rules.][由于有限类型的子类型关系本身就是一组规则的闭包，我们只需把传递规则加入其他规则，就能获得在传递性下的封闭。]

#bi[This is a general property of inductive definitions and closure properties: the union of two sets of rules, when applied inductively, generates the least relation that is closed under both sets of rules separately.][这是归纳定义与闭包性质的一般性质：两组规则的并，在按归纳方式应用时，生成分别在这两组规则下都封闭的最小关系。]

#bi[This fact can be formulated more abstractly in terms of generating functions:][这一事实可以用生成函数更抽象地表述：]

#thm("Proposition", "命题", "21.4.1", "", "")

#bi[Suppose $F$ and $G$ are monotone functions, and let $H(X) = F(X) union G(X)$. Then $mu H$ is the smallest set that is both $F$-closed and $G$-closed. #h(1fr) □][设 $F$ 与 $G$ 是单调函数，令 $H(X) = F(X) union G(X)$。那么 $mu H$ 是同时在 $F$ 下与 $G$ 下封闭的最小集合。#h(1fr) □]

#bi[*Proof:* First, we show that $mu H$ is closed under both $F$ and $G$.][*证明：*首先，我们证明 $mu H$ 在 $F$ 与 $G$ 下都封闭。]

#bi[By definition, $mu H = H(mu H) = F(mu H) union G(mu H)$, so $F(mu H) subset.eq mu H$ and $G(mu H) subset.eq mu H$.][按定义，$mu H = H(mu H) = F(mu H) union G(mu H)$，故 $F(mu H) subset.eq mu H$ 且 $G(mu H) subset.eq mu H$。]

#bi[Second, we show that $mu H$ is the least set closed under both $F$ and $G$.][其次，我们证明 $mu H$ 是在 $F$ 与 $G$ 下都封闭的最小集合。]

#bi[Suppose there is some set $X$ such that $F(X) subset.eq X$ and $G(X) subset.eq X$. Then $H(X) = F(X) union G(X) subset.eq X$, that is, $X$ is $H$-closed.][假设存在某个集合 $X$ 使得 $F(X) subset.eq X$ 且 $G(X) subset.eq X$。那么 $H(X) = F(X) union G(X) subset.eq X$，即 $X$ 是 $H$-闭的。]

#bi[Since $mu H$ is the least $H$-closed set (by the Knaster-Tarski theorem), we have $mu H subset.eq X$. #h(1fr) □][由于 $mu H$ 是最小的 $H$-闭集（由 Knaster-Tarski 定理），我们有 $mu H subset.eq X$。#h(1fr) □]

#p2[Unfortunately, this trick for achieving transitive closure does not work when we are dealing with coinductive definitions.][
  不幸的是，当我们处理共归纳定义时，这个获得传递闭包的把戏行不通。
]

#bi[As the following exercise shows, adding transitivity to the rules generating a coinductively defined relation always gives us a degenerate relation.][正如接下来的练习所示，把传递性加入生成共归纳定义关系的规则，总是得到一个退化的关系。]

#bi[#text(weight: "bold")[Exercise 21.4.2 [«]]: Suppose $F$ is a generating function on the universe $U$. Show that the greatest fixed point $nu F_"TR"$ of the generating function][#text(weight: "bold")[练习 21.4.2［«］]：设 $F$ 是全集 $U$ 上的生成函数。证明生成函数]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ F_"TR"(R) = F(R) union "TR"(R) $]
]

#bi[is the total relation on $U times U$. #h(1fr) □][的最大不动点 $nu F_"TR"$ 是 $U times U$ 上的全关系。#h(1fr) □]

#bi[In the coinductive setting, then, we drop declarative presentations and work just with algorithmic ones.][于是在共归纳的设定下，我们放弃声明式表述，只使用算法式表述。]

#sec("21.5", [Membership Checking], [成员资格检查])

#bi[We now turn our attention to the central question of the chapter: how to decide, given a generating function $F$ on some universe $U$ and an element $x in U$, whether or not $x$ falls in the greatest fixed point of $F$.][现在我们转向本章的核心问题：给定某个全集 $U$ 上的生成函数 $F$ 与元素 $x in U$，如何判定 $x$ 是否属于 $F$ 的最大不动点。]

#bi[Membership checking for least fixed points is addressed more briefly (in Exercise 21.5.13).][最小不动点的成员资格检查会在（练习 21.5.13 中）更简要地讨论。]

#p2[A given element $x in U$ can, in general, be generated by $F$ in many ways.][
  一般说来，给定元素 $x in U$ 可以由 $F$ 以多种方式生成。
]

#bi[That is, there can be more than one set $X subset.eq U$ such that $x in F(X)$.][也就是说，可能存在不止一个集合 $X subset.eq U$ 使得 $x in F(X)$。]

#bi[Call any such set $X$ a *generating set* for $x$.][称任何这样的集合 $X$ 为 $x$ 的*生成集*。]

#bi[Because of the monotonicity of $F$, any superset of a generating set for $x$ is also a generating set for $x$, so it makes sense to restrict our attention to minimal generating sets.][由于 $F$ 的单调性，$x$ 的生成集的任何超集也是 $x$ 的生成集，因此把注意力限制在极小生成集上是合理的。]

#bi[Going one step further, we can focus on the class of “invertible” generating functions, where each $x$ has at most one minimal generating set.][再进一步，我们可以关注「可逆的」生成函数这一类，其中每个 $x$ 至多有一个极小生成集。]

#thm("Definition", "定义", "21.5.1", "", "")

#bi[A generating function $F$ is said to be *invertible* if, for all $x in U$, the collection of sets $G_x = {X subset.eq U | x in F(X)}$ either is empty or contains a unique member that is a subset of all the others.][若对所有 $x in U$，集合族 $G_x = {X subset.eq U | x in F(X)}$ 要么为空，要么包含一个所有其他成员都是其超集的唯一成员，则称生成函数 $F$ 是*可逆的*。]

#bi[When $F$ is invertible, the partial function $"support"_F in U harpoon.rt cal(P)(U)$ is defined as follows:][当 $F$ 可逆时，部分函数 $"support"_F in U harpoon.rt cal(P)(U)$ 定义如下：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "support"_F (x) = cases(
    X & "if" X in G_x "and" forall X' in G_x. X subset.eq X',
    arrow.t & "if" G_x = emptyset,
  ) $]
]

#bi[The support function is lifted to sets as follows:][支撑函数按如下方式提升到集合上：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "support"_F (X) = cases(
    union.big_(x in X) "support"_F (x) & "if" forall x in X. "support"_F (x) arrow.b,
    arrow.t & "otherwise",
  ) $]
]

#bi[When $F$ is clear from context, we will often omit the subscript in $"support"_F$ (and similar functions based on $F$ that we define later). #h(1fr) □][当 $F$ 从上下文中清楚时，我们常省略 $"support"_F$ 中的下标（以及后面定义的基于 $F$ 的类似函数）。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.5.2 [««]]: Verify that $S_f$ and $S$, the generating functions for the subtyping relations from Definitions 21.3.1 and 21.3.2, are invertible, and give their support functions. #h(1fr) □][#text(weight: "bold")[练习 21.5.2［««］]：验证定义 21.3.1 与 21.3.2 中子类型关系的生成函数 $S_f$ 与 $S$ 是可逆的，并给出它们的支撑函数。#h(1fr) □]

#p2[Our goal is to develop algorithms for checking membership in the least and greatest fixed points of a generating function $F$.][
  我们的目标是开发算法，检查元素是否属于生成函数 $F$ 的最小不动点与最大不动点。
]

#bi[The basic steps in these algorithms will involve “running $F$ backwards”: to check membership for an element $x$, we need to ask how $x$ could have been generated by $F$.][这些算法的基本步骤是「反向运行 $F$」：要检查元素 $x$ 的成员资格，我们需要问 $x$ 可能是如何由 $F$ 生成的。]

#bi[The advantage of an invertible $F$ is that there is at most one way to generate a given $x$.][可逆 $F$ 的好处是，生成给定 $x$ 的方式至多只有一种。]

#bi[For a non-invertible $F$, elements can be generated in multiple ways, leading to a combinatorial explosion in the number of paths that the algorithm must explore.][对不可逆的 $F$，元素可以以多种方式生成，导致算法必须探索的路径数量组合爆炸。]

#bi[From now on, we restrict our attention to invertible generating functions.][从现在起，我们把注意力限制在可逆生成函数上。]

#thm("Definition", "定义", "21.5.3", "", "")

#bi[An element $x$ is *$F$-supported* if $"support"_F (x) arrow.b$; otherwise, $x$ is *$F$-unsupported*.][若 $"support"_F (x) arrow.b$，则称元素 $x$ 是 *$F$-有支撑的*；否则称 $x$ 是 *$F$-无支撑的*。]

#bi[An $F$-supported element is called *$F$-ground* if $"support"_F (x) = emptyset$. #h(1fr) □][若 $"support"_F (x) = emptyset$，则称 $F$-有支撑的元素 $x$ 是 *$F$-有基的*。#h(1fr) □]

#bi[Note that an unsupported element $x$ does not appear in $F(X)$ for any $X$, while a ground $x$ is in $F(X)$ for every $X$.][注意，无支撑的元素 $x$ 对任何 $X$ 都不出现在 $F(X)$ 中，而有基的 $x$ 对每个 $X$ 都在 $F(X)$ 中。]

#p2[An invertible function can be visualized as a support graph.][
  可逆函数可以可视化为一个*支撑图*。
]

#bi[For example, Figure 21-2 defines a function $E$ on the universe ${a, b, c, d, e, f, g, h, i}$ by showing which elements are needed to support a given element of the universe: for a given $x$, the set $"support"_E (x)$ contains every $y$ for which there is an arrow from $x$ to $y$.][例如，图 21-2 通过显示支持全集中给定元素需要哪些元素，定义了全集 ${a, b, c, d, e, f, g, h, i}$ 上的函数 $E$：对给定的 $x$，集合 $"support"_E (x)$ 包含每个使得图中存在从 $x$ 到 $y$ 的箭头的 $y$。]

#bi[An unsupported element is denoted by a slashed circle.][无支撑的元素用带斜线的圆圈表示。]

#bi[In this example, $i$ is the only unsupported element and $g$ is the only ground element.][在这个例子中，$i$ 是唯一无支撑的元素，$g$ 是唯一有基的元素。]

#bi[(Note that, according to our definition, $h$ is supported, even though its support set includes an unsupported element.)][（注意，按我们的定义，$h$ 是有支撑的，尽管它的支撑集包含一个无支撑元素。）]

#bi[#text(weight: "bold")[Exercise 21.5.4 [«]]: Give inference rules corresponding to this function, as we did in Example 21.1.3. Check that $E({b, c}) = {g, a, d}$, that $E({a, i}) = {g, h}$, and that the sets of elements marked in the figure as $mu E$ and $nu E$ are indeed the least and the greatest fixed points of $E$. #h(1fr) □][#text(weight: "bold")[练习 21.5.4［«］]：像例 21.1.3 那样给出与该函数对应的推理规则。验证 $E({b, c}) = {g, a, d}$、$E({a, i}) = {g, h}$，并验证图中标记为 $mu E$ 与 $nu E$ 的元素集合确实分别是 $E$ 的最小不动点与最大不动点。#h(1fr) □]

#fig("assets/fig/fig_p314_0.png", [Figure 21-2: A sample support function.], [图 21-2：一个支撑函数示例。], 100)

#p2[Thinking about the graph in Figure 21-2 suggests the idea that an element $x$ is in the greatest fixed point iff no unsupported element is reachable from $x$ in the support graph.][
  思考图 21-2 会提示这样一个想法：元素 $x$ 属于最大不动点，当且仅当在支撑图中从 $x$ 出发不可达任何无支撑元素。
]

#bi[This suggests an algorithmic strategy for checking whether $x$ is in $nu F$: enumerate all elements reachable from $x$ via the support function; return failure if an unsupported element occurs in the enumeration; otherwise, succeed.][这提示了一种检查 $x$ 是否属于 $nu F$ 的算法策略：枚举通过支撑函数从 $x$ 可达的所有元素；若枚举中出现无支撑元素则返回失败；否则成功。]

#bi[Observe, however, that there can be cycles of reachability between the elements, and the enumeration procedure must take some precautions against falling into an infinite loop.][然而要注意，元素之间可能存在可达性环，枚举过程必须采取一些预防措施，以免陷入无限循环。]

#bi[We will pursue this idea for the remainder of this section.][本节余下部分我们将沿着这一想法展开。]

#thm("Definition", "定义", "21.5.5", "", "")

#bi[Suppose $F$ is an invertible generating function. Define the boolean-valued function $"gfp"_F$ (or just $"gfp"$) as follows:][设 $F$ 是可逆生成函数。如下定义布尔值函数 $"gfp"_F$（或简写 $"gfp"$）：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "gfp"(X) = & "if support"(X) arrow.t "then false" \
    & "else if support"(X) subset.eq X "then true" \
    & "else gfp"("support"(X) union X). $]
]

#bi[Intuitively, $"gfp"$ starts from $X$ and keeps enriching it using support until either it becomes consistent or else an unsupported element is found.][直观上，$"gfp"$ 从 $X$ 出发，不断用支撑扩充它，直到它变为一致的，或者发现无支撑元素。]

#bi[We extend $"gfp"$ to individual elements by taking $"gfp"(x) = "gfp"({x})$. #h(1fr) □][我们通过取 $"gfp"(x) = "gfp"({x})$ 把 $"gfp"$ 扩充到单个元素。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.5.6 [«]]: Another observation that can be made from Figure 21-2 is that an element $x$ of $nu F$ is not a member of $mu F$ if $x$ participates in a cycle in the support graph (or if there is a path from $x$ to an element that participates in a cycle). Is the converse also true—that is, if $x$ is a member of $nu F$ but not $mu F$, is it necessarily the case that $x$ leads to a cycle? #h(1fr) □][#text(weight: "bold")[练习 21.5.6［«］]：从图 21-2 还能作出另一个观察：$nu F$ 的元素 $x$ 不属于 $mu F$，若 $x$ 参与支撑图中的一个环（或者存在从 $x$ 到某个参与环的元素的路径）。反过来是否也成立——也就是说，若 $x$ 是 $nu F$ 的成员但不是 $mu F$ 的成员，是否必然有 $x$ 通向一个环？#h(1fr) □]

#p2[The remainder of the section is devoted to proving the correctness and termination of $"gfp"$.][
  本节余下部分致力于证明 $"gfp"$ 的正确性与终止性。
]

#bi[(First-time readers may want to skip this material and jump to the next section.)][（初读的读者可能想跳过这些材料，直接进入下一节。）]

#bi[We start by observing a couple of properties of the support function.][我们先观察支撑函数的两条性质。]

#thm("Lemma", "引理", "21.5.7", "", "")

#bi[$X subset.eq F(Y)$ iff $"support"_F (X) arrow.b$ and $"support"_F (X) subset.eq Y$. #h(1fr) □][$X subset.eq F(Y)$ 当且仅当 $"support"_F (X) arrow.b$ 且 $"support"_F (X) subset.eq Y$。#h(1fr) □]

#bi[*Proof:* It suffices to show that $x in F(Y)$ iff $"support"(x) arrow.b$ and $"support"(x) subset.eq Y$.][*证明：*只需证明 $x in F(Y)$ 当且仅当 $"support"(x) arrow.b$ 且 $"support"(x) subset.eq Y$。]

#bi[Suppose first that $x in F(Y)$.][先设 $x in F(Y)$。]

#bi[Then $Y in G_x = {X subset.eq U | x in F(X)}$—that is, $G_x != emptyset$.][那么 $Y in G_x = {X subset.eq U | x in F(X)}$——即 $G_x != emptyset$。]

#bi[Therefore, since $F$ is invertible, $"support"(x)$, the smallest set in $G_x$, exists and $"support"(x) subset.eq Y$.][因此，由于 $F$ 可逆，$G_x$ 中的最小集合 $"support"(x)$ 存在，且 $"support"(x) subset.eq Y$。]

#bi[Conversely, if $"support"(x) subset.eq Y$, then $F("support"(x)) subset.eq F(Y)$ by monotonicity.][反之，若 $"support"(x) subset.eq Y$，则由单调性得 $F("support"(x)) subset.eq F(Y)$。]

#bi[But $x in F("support"(x))$ by the definition of support, so $x in F(Y)$. #h(1fr) □][但由支撑的定义，$x in F("support"(x))$，故 $x in F(Y)$。#h(1fr) □]

#thm("Lemma", "引理", "21.5.8", "", "")

#bi[Suppose $P$ is a fixed point of $F$. Then $X subset.eq P$ iff $"support"_F (X) arrow.b$ and $"support"_F (X) subset.eq P$. #h(1fr) □][设 $P$ 是 $F$ 的不动点。那么 $X subset.eq P$ 当且仅当 $"support"_F (X) arrow.b$ 且 $"support"_F (X) subset.eq P$。#h(1fr) □]

#bi[*Proof:* Recall that $P = F(P)$ and apply Lemma 21.5.7. #h(1fr) □][*证明：*回忆 $P = F(P)$，并应用引理 21.5.7。#h(1fr) □]

#p2[Now we can prove partial correctness of $"gfp"$.][
  现在我们可以证明 $"gfp"$ 的部分正确性。
]

#bi[(We are not concerned with total correctness yet, because some generating functions will make $"gfp"$ diverge. We prove termination for a restricted class of generating functions later in the section.)][（我们暂时不关心完全正确性，因为有些生成函数会使 $"gfp"$ 发散。本节稍后我们会为一类受限的生成函数证明终止性。）]

#thm("Theorem", "定理", "21.5.9", "", "")

#bi[1. If $"gfp"_F (X) = "true"$, then $X subset.eq nu F$.][（1）若 $"gfp"_F (X) = "true"$，则 $X subset.eq nu F$。]

#bi[2. If $"gfp"_F (X) = "false"$, then $X subset.eq.not nu F$. #h(1fr) □][（2）若 $"gfp"_F (X) = "false"$，则 $X subset.eq.not nu F$。#h(1fr) □]

#bi[*Proof:* The proof of each clause proceeds by induction on the recursive structure of a run of the algorithm.][*证明：*每个子句的证明都对算法一次运行的递归结构作归纳。]

#bi[1. From the definition of $"gfp"$, it is easy to see that there are two cases where $"gfp"(X)$ can return $"true"$.][（1）由 $"gfp"$ 的定义容易看出，$"gfp"(X)$ 返回 $"true"$ 有两种情形。]

#bi[If $"gfp"(X) = "true"$ because $"support"(X) subset.eq X$, then, by Lemma 21.5.7, we have $X subset.eq F(X)$, i.e., $X$ is $F$-consistent; thus, $X subset.eq nu F$ by the coinduction principle.][若 $"gfp"(X) = "true"$ 是因为 $"support"(X) subset.eq X$，则由引理 21.5.7 得 $X subset.eq F(X)$，即 $X$ 是 $F$-一致的；于是由共归纳原则，$X subset.eq nu F$。]

#bi[On the other hand, if $"gfp"(X) = "true"$ because $"gfp"("support"(X) union X) = "true"$, then, by the induction hypothesis, $"support"(X) union X subset.eq nu F$, and so $X subset.eq nu F$.][另一方面，若 $"gfp"(X) = "true"$ 是因为 $"gfp"("support"(X) union X) = "true"$，则由归纳假设 $"support"(X) union X subset.eq nu F$，从而 $X subset.eq nu F$。]

#bi[2. Again, there are two ways to get $"gfp"(X) = "false"$.][（2）同样，得到 $"gfp"(X) = "false"$ 有两种方式。]

#bi[Suppose first that $"gfp"(X) = "false"$ because $"support"(X) arrow.t$. Then $X subset.eq.not nu F$ by Lemma 21.5.8.][先设 $"gfp"(X) = "false"$ 是因为 $"support"(X) arrow.t$。那么由引理 21.5.8 得 $X subset.eq.not nu F$。]

#bi[On the other hand, suppose $"gfp"(X) = "false"$ because $"gfp"("support"(X) union X) = "false"$.][另一方面，设 $"gfp"(X) = "false"$ 是因为 $"gfp"("support"(X) union X) = "false"$。]

#bi[By the induction hypothesis, $"support"(X) union X subset.eq.not nu F$. Equivalently, $X subset.eq.not nu F$ or $"support"(X) subset.eq.not nu F$.][由归纳假设，$"support"(X) union X subset.eq.not nu F$。等价地，$X subset.eq.not nu F$ 或 $"support"(X) subset.eq.not nu F$。]

#bi[Either way, $X subset.eq.not nu F$ (using Lemma 21.5.8 in the second case). #h(1fr) □][无论哪种情况都有 $X subset.eq.not nu F$（第二种情况用到引理 21.5.8）。#h(1fr) □]

#p2[Next, we identify a sufficient termination condition for $"gfp"$, giving a class of generating functions for which the algorithm is guaranteed to terminate.][
  接下来，我们给出 $"gfp"$ 的一个充分终止条件，从而给出一类保证算法终止的生成函数。
]

#bi[To describe the class, we need some additional terminology.][为描述这一类，我们需要一些额外的术语。]

#thm("Definition", "定义", "21.5.10", "", "")

#bi[Given an invertible generating function $F$ and an element $x in U$, the set $"pred"_F (x)$ (or just $"pred"(x)$) of *immediate predecessors* of $x$ is][给定可逆生成函数 $F$ 与元素 $x in U$，$x$ 的*直接前驱*集合 $"pred"_F (x)$（或简写 $"pred"(x)$）为]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "pred"(x) = cases(
    emptyset & "if support"(x) arrow.t,
    "support"(x) & "if support"(x) arrow.b,
  ) $]
]

#bi[and its extension to sets $X subset.eq U$ is][它到集合 $X subset.eq U$ 的扩充为]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "pred"(X) = union.big_(x in X) "pred"(x). $]
]

#bi[The set $"reachable"_F (X)$ (or just $"reachable"(X)$) of all elements reachable from a set $X$ via support is defined as][通过支撑从集合 $X$ 可达的所有元素构成的集合 $"reachable"_F (X)$（或简写 $"reachable"(X)$）定义为]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "reachable"(X) = union.big_(n >= 0) "pred"^n (X), $]
]

#bi[and its extension to single elements $x in U$ is $"reachable"(x) = "reachable"({x})$. An element $y in U$ is reachable from an element $x$ if $y in "reachable"(x)$. #h(1fr) □][它到单个元素 $x in U$ 的扩充为 $"reachable"(x) = "reachable"({x})$。若 $y in "reachable"(x)$，则称元素 $y in U$ 从元素 $x$ 可达。#h(1fr) □]

#thm("Definition", "定义", "21.5.11", "", "")

#bi[An invertible generating function $F$ is said to be *finite state* if $"reachable"(x)$ is finite for each $x in U$. #h(1fr) □][若对每个 $x in U$，$"reachable"(x)$ 有限，则称可逆生成函数 $F$ 是*有限状态的*。#h(1fr) □]

#p2[For a finite-state generating function, the search space explored by $"gfp"$ is finite and $"gfp"$ always terminates:][
  对有限状态生成函数，$"gfp"$ 探索的搜索空间有限，$"gfp"$ 总是终止：
]

#thm("Theorem", "定理", "21.5.12", "", "")

#bi[If $"reachable"_F (X)$ is finite, then $"gfp"_F (X)$ is defined. Consequently, if $F$ is finite state, then $"gfp"_F (X)$ terminates for any finite $X subset.eq U$. #h(1fr) □][若 $"reachable"_F (X)$ 有限，则 $"gfp"_F (X)$ 有定义。因此，若 $F$ 是有限状态的，则对任意有限 $X subset.eq U$，$"gfp"_F (X)$ 终止。#h(1fr) □]

#bi[*Proof:* For each recursive call $"gfp"(Y)$ in the call graph generated by the original invocation $"gfp"(X)$, we have $Y subset.eq "reachable"(X)$.][*证明：*对原调用 $"gfp"(X)$ 生成的调用图中的每个递归调用 $"gfp"(Y)$，都有 $Y subset.eq "reachable"(X)$。]

#bi[Moreover, $Y$ strictly increases on each call.][此外，$Y$ 在每次调用时严格增大。]

#bi[Since $"reachable"(X)$ is finite, $m(Y) = |"reachable"(X)| - |Y|$ serves as a termination measure for $"gfp"$. #h(1fr) □][由于 $"reachable"(X)$ 有限，$m(Y) = |"reachable"(X)| - |Y|$ 可作为 $"gfp"$ 的终止度量。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.5.13 [«««]]: Suppose $F$ is an invertible generating function. Define the function $"lfp"_F$ (or just $"lfp"$) as follows:][#text(weight: "bold")[练习 21.5.13［«««］]：设 $F$ 是可逆生成函数。如下定义函数 $"lfp"_F$（或简写 $"lfp"$）：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "lfp"(X) = & "if support"(X) arrow.t "then false" \
    & "else if" X = emptyset "then true" \
    & "else lfp"("support"(X)). $]
]

#bi[Intuitively, $"lfp"$ works by starting with a set $X$ and using the support relation to reduce it until it becomes empty.][直观上，$"lfp"$ 从集合 $X$ 出发，利用支撑关系不断缩减它，直到它变为空集。]

#bi[Prove that this algorithm is partially correct, in the sense that 1. If $"lfp"_F (X) = "true"$, then $X subset.eq mu F$. 2. If $"lfp"_F (X) = "false"$, then $X subset.eq.not mu F$.][证明该算法是部分正确的，即：（1）若 $"lfp"_F (X) = "true"$，则 $X subset.eq mu F$。（2）若 $"lfp"_F (X) = "false"$，则 $X subset.eq.not mu F$。]

#bi[Can you find a class of generating functions for which $"lfp"_F$ is guaranteed to terminate on all finite inputs? #h(1fr) □][你能否找到一类生成函数，使得 $"lfp"_F$ 在所有有限输入上都保证终止？#h(1fr) □]

#sec("21.6", [More Efficient Algorithms], [更高效的算法])

#bi[Although the $"gfp"$ algorithm is correct, it is not very efficient, since it has to recompute the support of the whole set $X$ every time it makes a recursive call.][虽然 $"gfp"$ 算法是正确的，但效率不高，因为每次递归调用它都必须重新计算整个集合 $X$ 的支撑。]

#bi[For example, in the following trace of $"gfp"$ on the function $E$ from Figure 21-2,][例如，在下面 $"gfp"$ 作用于图 21-2 中函数 $E$ 的追踪中，]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "gfp"({a}) \
    = "gfp"({a, b, c}) \
    = "gfp"({a, b, c, e, f, g}) \
    = "gfp"({a, b, c, e, f, g, d}) \
    = "true". $]
]

#bi[Note that $"support"(a)$ is recomputed four times.][注意 $"support"(a)$ 被重新计算了四次。]

#bi[We can refine the algorithm to eliminate this redundant recomputation by maintaining a set $A$ of assumptions whose support sets have already been considered and a set $X$ of goals whose support has not yet been considered.][我们可以改进算法，消除这种冗余重算：维护一个集合 $A$，其中的假设的支撑集已经被考虑过；再维护一个集合 $X$，其中的目标的支撑尚未被考虑。]

#thm("Definition", "定义", "21.6.1", "", "")

#bi[Suppose $F$ is an invertible generating function. Define the function $"gfpa"_F$ (or just $"gfpa"$) as follows (the superscript “a” is for “assumptions”):][设 $F$ 是可逆生成函数。如下定义函数 $"gfpa"_F$（或简写 $"gfpa"$）（上标「a」表示 assumptions）：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "gfpa"(A, X) = & "if support"(X) arrow.t "then false" \
    & "else if" X = emptyset "then true" \
    & "else gfpa"(A union X, "support"(X) without (A union X)). $]
]

#bi[In order to check $x in nu F$, compute $"gfpa"(emptyset, {x})$. #h(1fr) □][要检查 $x in nu F$，计算 $"gfpa"(emptyset, {x})$。#h(1fr) □]

#p2[This algorithm (like the two following algorithms in this section) computes the support of each element at most once.][
  这个算法（以及本节接下来的两个算法）对每个元素的支撑至多计算一次。
]

#bi[A trace for the above example looks like this:][上例的追踪如下：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "gfpa"(emptyset, {a}) \
    = "gfpa"({a}, {b, c}) \
    = "gfpa"({a, b, c}, {e, f, g}) \
    = "gfpa"({a, b, c, e, f, g}, {d}) \
    = "gfpa"({a, b, c, e, f, g, d}, emptyset) \
    = "true". $]
]

#bi[Naturally, the correctness statement for this algorithm is slightly more elaborate than the one we saw in the previous section.][自然，这个算法的正确性陈述比上一节看到的稍微复杂一些。]

#thm("Theorem", "定理", "21.6.2", "", "")

#bi[1. If $"support"_F (A) subset.eq A union X$ and $"gfpa"_F (A, X) = "true"$, then $A union X subset.eq nu F$.][（1）若 $"support"_F (A) subset.eq A union X$ 且 $"gfpa"_F (A, X) = "true"$，则 $A union X subset.eq nu F$。]

#bi[2. If $"gfpa"_F (A, X) = "false"$, then $X subset.eq.not nu F$. #h(1fr) □][（2）若 $"gfpa"_F (A, X) = "false"$，则 $X subset.eq.not nu F$。#h(1fr) □]

#bi[*Proof:* Similar to 21.5.9. #h(1fr) □][*证明：*与 21.5.9 类似。#h(1fr) □]

#p2[The remainder of this section examines two more variations on the $"gfp"$ algorithm that correspond more closely to well-known subtyping algorithms for recursive types.][
  本节余下部分考察 $"gfp"$ 算法的另外两种变体，它们更接近众所周知的递归类型子类型化算法。
]

#bi[First-time readers may want to skip to the beginning of the next section.][初读的读者可以直接跳到下一节开头。]

#thm("Definition", "定义", "21.6.3", "", "")

#bi[A small variation on $"gfpa"$ has the algorithm pick just one element at a time from $X$ and expand its support.][$"gfpa"$ 的一个小变体让算法每次只从 $X$ 中取一个元素并展开它的支撑。]

#bi[The new algorithm is called $"gfps"_F$ (or just $"gfps"$, “s” being for “single”).][新算法称为 $"gfps"_F$（或简写 $"gfps"$，其中「s」表示 single）。]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "gfps"(A, X) = & "if" X = emptyset "then true" \
    & "else let" x "be some element of" X "in" \
    & quad "if" x in A "then gfps"(A, X without {x}) \
    & quad "else if support"(x) arrow.t "then false" \
    & quad "else gfps"(A union {x}, (X union "support"(x)) without (A union {x})). $]
]

#bi[The correctness statement (i.e., the invariant of the recursive “loop”) for this algorithm is exactly the same as Theorem 21.6.2.][这个算法的正确性陈述（即递归「循环」的不变式）与定理 21.6.2 完全相同。]

#p2[Unlike the above algorithm, many existing algorithms for recursive subtyping take just one candidate element, rather than a set, as an argument.][
  与上面的算法不同，许多现有的递归子类型化算法只取一个候选元素（而不是一个集合）作为参数。
]

#bi[Another small modification to our algorithm makes it more similar to these.][对我们的算法再作一点小改动，就能使它更像这些算法。]

#bi[The modified algorithm is no longer tail recursive, since it uses the call stack to remember subgoals that have not yet been checked.][修改后的算法不再是尾递归的，因为它利用调用栈来记住尚未检查的子目标。]

#bi[Another change is that the algorithm both takes a set of assumptions $A$ as an argument and returns a new set of assumptions as a result.][另一项改动是，该算法既接受假设集合 $A$ 作为参数，又返回一个新的假设集合作为结果。]

#bi[This allows it to record the subtyping assumptions that have been generated during completed recursive calls and reuse them in later calls.][这使它能够记录在已完成的递归调用中生成的子类型化假设，并在后续调用中重用它们。]

#bi[In effect, the set of assumptions is “threaded” through the recursive call graph—whence the name of the algorithm, $"gfpt"$.][实际上，假设集合被「贯穿」于递归调用图之中——算法名 $"gfpt"$ 由此而来。]

#thm("Definition", "定义", "21.6.4", "", "")

#bi[Given an invertible generating function $F$, define the function $"gfpt"_F$ (or just $"gfpt"$) as follows:][给定可逆生成函数 $F$，如下定义函数 $"gfpt"_F$（或简写 $"gfpt"$）：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "gfpt"(A, x) = & "if" x in A "then" A \
    & "else if support"(x) arrow.t "then fail" \
    & "else let" {x_1, dots.c, x_n} = "support"(x) "in" \
    & quad "let" A_0 = A union {x} "in" \
    & quad "let" A_1 = "gfpt"(A_0, x_1) "in" \
    & quad dots.c \
    & quad "let" A_n = "gfpt"(A_(n-1), x_n) "in" \
    & quad A_n. $]
]

#bi[To check $x in nu F$, compute $"gfpt"(emptyset, x)$. If this call succeeds, then $x in nu F$; if it fails, then $x in.not nu F$.][要检查 $x in nu F$，计算 $"gfpt"(emptyset, x)$。若该调用成功，则 $x in nu F$；若失败，则 $x in.not nu F$。]

#bi[We use the following convention for failure: if an expression $B$ fails, then “$"let" A = B "in" C$” also fails.][我们对失败采用如下约定：若表达式 $B$ 失败，则「$"let" A = B "in" C$」也失败。]

#bi[This avoids writing explicit “exception handling” clauses for every recursive invocation of $"gfpt"$. #h(1fr) □][这避免了为 $"gfpt"$ 的每次递归调用编写显式的「异常处理」子句。#h(1fr) □]

#p2[The correctness statement for this algorithm must again be refined from what we had above, taking into account the non-tail-recursive nature of this formulation by positing an extra “stack” $X$ of elements whose supports remain to be checked.][
  这个算法的正确性陈述又必须在上面的基础上进一步细化，考虑到这种表述的非尾递归性质，引入一个额外的元素「栈」$X$，存放其支撑仍待检查的元素。
]

#thm("Lemma", "引理", "21.6.5", "", "")

#bi[1. If $"gfpt"_F (A, x) = A'$, then $A union {x} subset.eq A'$.][（1）若 $"gfpt"_F (A, x) = A'$，则 $A union {x} subset.eq A'$。]

#bi[2. For all $X$, if $"support"_F (A) subset.eq A union X union {x}$ and $"gfpt"_F (A, x) = A'$, then $"support"_F (A') subset.eq A' union X$. #h(1fr) □][（2）对所有 $X$，若 $"support"_F (A) subset.eq A union X union {x}$ 且 $"gfpt"_F (A, x) = A'$，则 $"support"_F (A') subset.eq A' union X$。#h(1fr) □]

#bi[*Proof:* Part (1) is a routine induction on the recursive structure of a run of the algorithm.][*证明：*第（1）部分是对算法一次运行的递归结构的常规归纳。]

#bi[Part (2) also goes by induction on the recursive structure of a run of the algorithm.][第（2）部分同样对算法一次运行的递归结构作归纳。]

#bi[If $x in A$, then $A' = A$ and the desired conclusion follows immediately from the assumption.][若 $x in A$，则 $A' = A$，所需结论直接由假设得出。]

#bi[On the other hand, suppose $A' != A$, and consider the special case where $"support"(x)$ contains two elements $x_1$ and $x_2$—the general case (not shown here) is proved similarly, using an inner induction on the size of $"support"(x)$.][另一方面，设 $A' != A$，考虑 $"support"(x)$ 包含两个元素 $x_1$ 与 $x_2$ 的特殊情形——一般情形（此处未展示）类似地证明，对 $"support"(x)$ 的大小作内层归纳。]

#bi[The algorithm calculates $A_0$, $A_1$, and $A_2$ and returns $A_2$.][算法计算 $A_0$、$A_1$、$A_2$ 并返回 $A_2$。]

#bi[We want to show, for an arbitrary $X_0$, that if $"support"(A) subset.eq A union {x} union X_0$, then $"support"(A_2) subset.eq A_2 union X_0$.][我们要证明：对任意 $X_0$，若 $"support"(A) subset.eq A union {x} union X_0$，则 $"support"(A_2) subset.eq A_2 union X_0$。]

#bi[Let $X_1 = X_0 union {x_2}$.][令 $X_1 = X_0 union {x_2}$。]

#bi[Since][由于]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "support"(A_0) &= "support"(A) union "support"(x) \
    &= "support"(A) union {x_1, x_2} \
    &subset.eq A union {x} union X_0 union {x_1, x_2} \
    &= A_0 union X_0 union {x_1, x_2} \
    &= A_0 union X_1 union {x_1}, $]
]

#bi[we can apply the induction hypothesis to the first recursive call by instantiating the universally quantified $X$ with $X_1$.][我们可以把全称量化的 $X$ 实例化为 $X_1$，对第一次递归调用应用归纳假设。]

#bi[This yields $"support"(A_1) subset.eq A_1 union X_1 = A_1 union {x_2} union X_0$.][这得到 $"support"(A_1) subset.eq A_1 union X_1 = A_1 union {x_2} union X_0$。]

#bi[Now, we can apply the induction hypothesis to the second recursive call by instantiating the universally quantified $X$ with $X_0$ to obtain the desired result: $"support"(A_2) subset.eq A_2 union X_0$. #h(1fr) □][现在，我们可以把全称量化的 $X$ 实例化为 $X_0$，对第二次递归调用应用归纳假设，得到所需结果：$"support"(A_2) subset.eq A_2 union X_0$。#h(1fr) □]

#thm("Theorem", "定理", "21.6.6", "", "")

#bi[1. If $"gfpt"_F (emptyset, x) = A'$, then $x in nu F$.][（1）若 $"gfpt"_F (emptyset, x) = A'$，则 $x in nu F$。]

#bi[2. If $"gfpt"_F (emptyset, x) = "fail"$, then $x in.not nu F$. #h(1fr) □][（2）若 $"gfpt"_F (emptyset, x) = "fail"$，则 $x in.not nu F$。#h(1fr) □]

#bi[*Proof:* For part (1), observe that, by Lemma 21.6.5(1), $x in A'$.][*证明：*对第（1）部分，注意由引理 21.6.5（1），$x in A'$。]

#bi[Instantiating part (2) of the lemma with $X = emptyset$, we obtain $"support"(A') subset.eq A'$—that is, $A'$ is $F$-consistent by Lemma 21.5.7, and so $A' subset.eq nu F$ by coinduction.][把引理的第（2）部分实例化为 $X = emptyset$，得到 $"support"(A') subset.eq A'$——即由引理 21.5.7，$A'$ 是 $F$-一致的，于是由共归纳得 $A' subset.eq nu F$。]

#bi[For part (2), we argue (by an easy induction on the depth of a run of the $"gfpt"_F$ algorithm, using Lemma 21.5.8) that if, for some $A$, we have $"gfpt"_F (A, x) = "fail"$, then $x in.not nu F$. #h(1fr) □][对第（2）部分，我们论证（对 $"gfpt"_F$ 算法一次运行的深度作简单归纳，使用引理 21.5.8）：若对某个 $A$ 有 $"gfpt"_F (A, x) = "fail"$，则 $x in.not nu F$。#h(1fr) □]

#bi[Since all of the algorithms in this section examine the reachable set, a sufficient termination condition for all of them is the same as that of the original $"gfp"$ algorithm: they terminate on all inputs when $F$ is finite state.][由于本节所有算法都检查可达集，它们的一个充分终止条件与原始 $"gfp"$ 算法相同：当 $F$ 是有限状态时，它们在所有输入上都终止。]

#sec("21.7", [Regular Trees], [正则树])

#bi[At this point, we have developed generic algorithms for checking membership in a set defined as the greatest fixed point of a generating function $F$, assuming that $F$ is invertible and finite state; separately, we have shown how to define subtyping between infinite trees as the greatest fixed point of a particular generating function $S$.][至此，我们已开发出通用算法，用于检查元素是否属于定义为生成函数 $F$ 最大不动点的集合，前提是 $F$ 可逆且有限状态；另外，我们已说明如何把无限树之间的子类型化定义为特定生成函数 $S$ 的最大不动点。]

#bi[The obvious next step is to instantiate one of our algorithms with $S$.][显然的下一步是用 $S$ 实例化我们的某个算法。]

#bi[Of course, this concrete algorithm will not terminate on all inputs, since in general the set of states reachable from a given pair of infinite types can be infinite.][当然，这个具体算法不会在所有输入上终止，因为一般说来，从给定的一对无限类型可达的状态集合可能是无限的。]

#bi[But, as we shall see in this section, if we restrict ourselves to infinite types of a certain well-behaved form, so-called regular types, then the sets of reachable states will be guaranteed to remain finite and the subtype checking algorithm will always terminate.][但是，正如本节将看到的，如果我们限制在一类具有良好性态的无限类型——即所谓的正则类型——那么可达状态集合保证保持有限，子类型检查算法将总是终止。]

#thm("Definition", "定义", "21.7.1", "", "")

#bi[A tree type $S$ is a *subtree* of a tree type $T$ if $S = lambda sigma . T(pi, sigma)$ for some $pi$—that is, if the function $S$ from paths to symbols can be obtained from the function $T$ by adding some constant prefix $pi$ to the argument paths we give to $T$; the prefix $pi$ corresponds to the path from the root of $T$ to the root of $S$.][若对某个 $pi$ 有 $S = lambda sigma . T(pi, sigma)$，则称树类型 $S$ 是树类型 $T$ 的*子树*——也就是说，从路径到符号的函数 $S$ 可以通过给传给 $T$ 的参数路径加上某个常量前缀 $pi$ 而从函数 $T$ 得到；前缀 $pi$ 对应于从 $T$ 的根到 $S$ 的根的路径。]

#bi[We write $"subtrees"(T)$ for the set of all subtrees of $T$. #h(1fr) □][用 $"subtrees"(T)$ 表示 $T$ 的所有子树构成的集合。#h(1fr) □]

#thm("Definition", "定义", "21.7.2", "", "")

#bi[A tree type $T in cal(T)$ is *regular* if $"subtrees"(T)$ is finite—i.e., if $T$ has finitely many distinct subtrees.][若 $"subtrees"(T)$ 有限——即 $T$ 只有有限多棵不同的子树——则称树类型 $T in cal(T)$ 是*正则的*。]

#bi[The set of regular tree types is written $cal(T)_r$. #h(1fr) □][正则树类型的集合记作 $cal(T)_r$。#h(1fr) □]

#thm("Examples", "例", "21.7.3", "", "")

#bi[1. Every finite tree type is regular; the number of distinct subtrees is at most the number of nodes.][（1）每个有限树类型都是正则的；不同子树的数目至多是结点数。]

#bi[The number of distinct subtrees of a tree type can be strictly less than the number of nodes.][树类型的不同子树数目可以严格小于结点数。]

#bi[For example, $T = "Top" -> ("Top" times "Top")$ has five nodes but only three distinct subtrees ($T$ itself, $"Top" times "Top"$, and $"Top"$).][例如，$T = "Top" -> ("Top" times "Top")$ 有五个结点，但只有三棵不同的子树（$T$ 本身、$"Top" times "Top"$ 与 $"Top"$）。]

#bi[2. Some infinite tree types are regular.][（2）有些无限树类型是正则的。]

#bi[For example, the tree $T = "Top" times ("Top" times ("Top" times dots.c))$ has just two distinct subtrees ($T$ itself and $"Top"$).][例如，树 $T = "Top" times ("Top" times ("Top" times dots.c))$ 只有两棵不同的子树（$T$ 本身与 $"Top"$）。]

#bi[3. The tree type $T = B times (A times (B times (A times (A times (B times (A times (A times (A times (B times dots.c))))))))))$, where pairs of consecutive $B$s are separated by increasingly many $A$s, is not regular.][（3）树类型 $T = B times (A times (B times (A times (A times (B times (A times (A times (A times (B times dots.c))))))))))$（其中相邻的两个 $B$ 之间隔着越来越多的 $A$）不是正则的。]

#bi[Because $T$ is irregular, the set $"reachable"_S (T, T)$ containing all the subtyping pairs needed to justify the statement $T <: T$ is infinite. #h(1fr) □][由于 $T$ 不是正则的，包含证成陈述 $T <: T$ 所需的所有子类型化对的集合 $"reachable"_S (T, T)$ 是无限的。#h(1fr) □]

#thm("Proposition", "命题", "21.7.4", "", "")

#bi[The restriction $S_r$ of the generating function $S$ to regular tree types is finite state. #h(1fr) □][生成函数 $S$ 到正则树类型上的限制 $S_r$ 是有限状态的。#h(1fr) □]

#bi[*Proof:* We need to show that for any pair $(S, T)$ of regular tree types, the set $"reachable"_(S_r) (S, T)$ is finite.][*证明：*我们需要证明：对任意一对正则树类型 $(S, T)$，集合 $"reachable"_(S_r) (S, T)$ 有限。]

#bi[Observe that $"reachable"_(S_r) (S, T) subset.eq "subtrees"(S) times "subtrees"(T)$; the latter is finite, since both $"subtrees"(S)$ and $"subtrees"(T)$ are. #h(1fr) □][注意 $"reachable"_(S_r) (S, T) subset.eq "subtrees"(S) times "subtrees"(T)$；后者有限，因为 $"subtrees"(S)$ 与 $"subtrees"(T)$ 都有限。#h(1fr) □]

#p2[This means that we can obtain a decision procedure for the subtype relation on regular tree types by instantiating one of the membership algorithms with $S$.][
  这意味着，我们可以用 $S$ 实例化某个成员资格算法，从而得到正则树类型上子类型关系的判定过程。
]

#bi[Naturally, for this to work in a practical implementation, regular trees must be represented by some finite structures.][自然，要在实际实现中做到这一点，正则树必须用某种有限结构表示。]

#bi[One such representation, µ-notation, is discussed in the next section.][下一节讨论一种这样的表示——µ-记法。]

#sec("21.8", [µ-Types], [µ-类型])

#bi[This section develops the finite µ-notation, defines subtyping on µ-expressions, and establishes the correspondence between this notion of subtyping and the subtyping on tree types.][本节发展有限的 µ-记法，定义 µ-表达式上的子类型化，并建立这种子类型化概念与树类型上子类型化之间的对应关系。]

#thm("Definition", "定义", "21.8.1", "", "")

#bi[Let $X$ range over a fixed countable set ${X_1, X_2, dots.c}$ of type variables.][设 $X$ 取值于一个固定的可数类型变量集合 ${X_1, X_2, dots.c}$。]

#bi[The set $cal(T)_m^("raw")$ of *raw µ-types* is the set of expressions defined by the following grammar:][*原始 µ-类型*的集合 $cal(T)_m^("raw")$ 是由如下文法定义的表达式集合：]

#grammar((
  ([$T$], [$X | "Top" | T times T | T -> T | mu X . T$]),
))

#bi[The syntactic operator $mu$ is a binder, and gives rise, in the standard way, to notions of bound and free variables, closed raw µ-types, and equivalence of raw µ-types up to renaming of bound variables.][语法算子 $mu$ 是一个绑定子，按标准方式产生约束变量与自由变量、封闭原始 µ-类型、以及原始 µ-类型在约束变量改名下的等价等概念。]

#bi[$"FV"(T)$ denotes the set of free variables of a raw µ-type $T$.][$"FV"(T)$ 表示原始 µ-类型 $T$ 的自由变量集合。]

#bi[The capture-avoiding substitution $[X |-> S]T$ of a raw µ-type $S$ for free occurrences of $X$ in a raw µ-type $T$ is defined as usual. #h(1fr) □][用原始 µ-类型 $S$ 对原始 µ-类型 $T$ 中 $X$ 的自由出现作避免捕获的替换 $[X |-> S]T$，按通常方式定义。#h(1fr) □]

#p2[Raw µ-types have to be restricted a little to achieve a tight correspondence with regular trees: we want to be able to “read off” a tree type as the infinite unfolding of a given µ-type, but there are raw µ-types that cannot be reasonably interpreted as representations of tree types.][
  为了与正则树建立紧密对应，必须对原始 µ-类型稍加限制：我们希望能把一个树类型「读出」为给定 µ-类型的无限展开，但有些原始 µ-类型不能被合理地解释为树类型的表示。
]

#bi[These types have subexpressions of the form $mu X . mu X_1 dots.c mu X_n . X$, where the variables $X_1$ through $X_n$ are distinct from $X$.][这些类型含有形如 $mu X . mu X_1 dots.c mu X_n . X$ 的子表达式，其中变量 $X_1$ 到 $X_n$ 都不同于 $X$。]

#bi[For example, consider $T = mu X . X$.][例如，考虑 $T = mu X . X$。]

#bi[Unfolding of $T$ gives $T$ again, so we cannot read off any tree by unfolding $T$.][$T$ 的展开又得到 $T$，因此通过展开 $T$ 无法读出任何树。]

#bi[This leads us to the following restriction.][这引导我们作出如下限制。]

#thm("Definition", "定义", "21.8.2", "", "")

#bi[A raw µ-type $T$ is *contractive* if, for any subexpression of $T$ of the form $mu X . mu X_1 dots.c mu X_n . S$, the body $S$ is not $X$.][若对 $T$ 的任意形如 $mu X . mu X_1 dots.c mu X_n . S$ 的子表达式，体 $S$ 都不是 $X$，则称原始 µ-类型 $T$ 是*收缩的*。]

#bi[Equivalently, a raw µ-type is contractive if every occurrence of a $mu$-bound variable in the body is separated from its binder by at least one $arrow.r$ or $times$.][等价地，原始 µ-类型是收缩的，若体中每个 $mu$-约束变量的出现都至少被一个 $arrow.r$ 或 $times$ 与其绑定子隔开。]

#bi[A raw µ-type is called simply a *µ-type* if it is contractive.][收缩的原始 µ-类型简称为 *µ-类型*。]

#bi[The set of µ-types is written $cal(T)_m$.][µ-类型的集合记作 $cal(T)_m$。]

#bi[When $T$ is a µ-type, we write $"µ-height"(T)$ for the number of $mu$-bindings at the front of $T$. #h(1fr) □][当 $T$ 是 µ-类型时，用 $"µ-height"(T)$ 表示 $T$ 前端的 $mu$-绑定数目。#h(1fr) □]

#p2[The common understanding of µ-types as finite notation for infinite regular tree types is formalized by the following function.][
  把 µ-类型理解为无限正则树类型的有限记法，这一通常理解由如下函数形式化。
]

#thm("Definition", "定义", "21.8.3", "", "")

#bi[The function $"treeof"$, mapping closed µ-types to tree types, is defined inductively as follows:][把封闭 µ-类型映到树类型的函数 $"treeof"$ 按如下方式归纳定义：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "treeof"("Top")(bullet) &= "Top" \
    "treeof"(T_1 -> T_2)(bullet) &= arrow.r \
    "treeof"(T_1 -> T_2)(i, pi) &= "treeof"(T_i)(pi) \
    "treeof"(T_1 times T_2)(bullet) &= times \
    "treeof"(T_1 times T_2)(i, pi) &= "treeof"(T_i)(pi) \
    "treeof"(mu X . T)(pi) &= "treeof"([X |-> mu X . T] T)(pi). $]
]

#fig("assets/fig/fig_p323_0.png", [Figure 21-3: Sample treeof application.], [图 21-3：treeof 的应用示例。], 100)

#bi[To verify that this definition is proper (i.e., exhaustive and terminating), note the following:][为验证该定义是恰当的（即穷尽的且终止的），注意以下几点：]

#bi[1. Every recursive use of $"treeof"$ on the right-hand side reduces the lexicographic size of the pair $(|pi|, "µ-height"(T))$: the cases for $S -> T$ and $S times T$ reduce $|pi|$ and the case for $mu X . T$ preserves $|pi|$ but reduces $"µ-height"(T)$.][（1）右端每次对 $"treeof"$ 的递归使用都减小对 $(|pi|, "µ-height"(T))$ 的字典序大小：$S -> T$ 与 $S times T$ 的情形减小 $|pi|$，$mu X . T$ 的情形保持 $|pi|$ 但减小 $"µ-height"(T)$。]

#bi[2. All recursive calls preserve contractiveness and closure of the argument types.][（2）所有递归调用都保持参数类型的收缩性与封闭性。]

#bi[In particular, the type $mu X . T$ is contractive and closed iff its unfolding $[X |-> mu X . T]T$ is.][特别地，类型 $mu X . T$ 是收缩且封闭的，当且仅当其展开 $[X |-> mu X . T]T$ 是。]

#bi[This justifies the unfolding step in the definition of $"treeof"(mu X . T)$.][这为 $"treeof"(mu X . T)$ 定义中的展开步骤提供了依据。]

#bi[The $"treeof"$ function is lifted to pairs of types by defining $"treeof"(S, T) = ("treeof"(S), "treeof"(T))$. #h(1fr) □][$"treeof"$ 函数通过定义 $"treeof"(S, T) = ("treeof"(S), "treeof"(T))$ 提升到类型对上。#h(1fr) □]

#bi[An sample application of $"treeof"$ to a µ-type is shown in Figure 21-3.][图 21-3 展示了 $"treeof"$ 作用于一个 µ-类型的示例。]

#p2[The subtype relation for tree types was defined in §21.3 as the greatest fixed point of the generating function $S$.][
  树类型的子类型关系在 §21.3 中定义为生成函数 $S$ 的最大不动点。
]

#bi[In the present section, we extended the syntax of types with µ-types, whose behavior is intuitively described by the rules of (right and left, correspondingly) µ-folding:][本节中，我们用 µ-类型扩展了类型的语法，其行为直观上由（分别对应右与左的）µ-折叠规则描述：]

#grid(columns: (1fr, 1fr), column-gutter: 14pt,
  rule-box(premises: (([$S <: [X |-> mu X . T] T$],),), conclusion: ([$S <: mu X . T$],)),
  rule-box(premises: (([$[X |-> mu X . S] S <: T$],),), conclusion: ([$mu X . S <: T$],)),
)

#bi[Formally, we define subtyping for µ-types by giving a generating function $S_m$, with three clauses identical to the definition of $S$ and two additional clauses corresponding to the µ-folding rules.][形式地，我们通过给出生成函数 $S_m$ 来定义 µ-类型的子类型化：其中三个子句与 $S$ 的定义相同，另两个子句对应 µ-折叠规则。]

#thm("Definition", "定义", "21.8.4", "", "")

#bi[Two µ-types $S$ and $T$ are said to be in the subtype relation if $(S, T) in nu S_m$, where the monotone function $S_m in cal(P)(cal(T)_m times cal(T)_m) -> cal(P)(cal(T)_m times cal(T)_m)$ is defined by:][若 $(S, T) in nu S_m$，则称两个 µ-类型 $S$ 与 $T$ 属于子类型关系，其中单调函数 $S_m in cal(P)(cal(T)_m times cal(T)_m) -> cal(P)(cal(T)_m times cal(T)_m)$ 定义为：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ S_m (R) = & {(S, "Top") | S in cal(T)_m} \
    & union {(S_1 times S_2, T_1 times T_2) | (S_1, T_1), (S_2, T_2) in R} \
    & union {(S_1 -> S_2, T_1 -> T_2) | (T_1, S_1), (S_2, T_2) in R} \
    & union {(S, mu X . T) | (S, [X |-> mu X . T] T) in R} \
    & union {(mu X . S, T) | ([X |-> mu X . S] S, T) in R, T != "Top", "and" T != mu Y . T_1}. $]
]

#bi[Note that this definition does not embody precisely the µ-folding rules above: we have introduced an asymmetry between its final and penultimate clauses to make it invertible (otherwise, the clauses would overlap).][注意，这个定义并不精确体现上面的 µ-折叠规则：我们在最后两个子句之间引入了不对称，以使它可逆（否则这些子句会重叠）。]

#bi[However, as the next exercise shows, $S_m$ generates the same subtype relation as the more natural generating function $S_d$ whose clauses exactly correspond to the inference rules. #h(1fr) □][然而，正如接下来的练习所示，$S_m$ 生成的子类型关系与更自然的生成函数 $S_d$ 相同，后者的子句恰好对应那些推理规则。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 21.8.5 [«««]]: Write down the function $S_d$ mentioned above, and demonstrate that it is not invertible. Prove that $nu S_d = nu S_m$. #h(1fr) □][#text(weight: "bold")[练习 21.8.5［«««］]：写出上述函数 $S_d$，并说明它不可逆。证明 $nu S_d = nu S_m$。#h(1fr) □]

#p2[The generating function $S_m$ is invertible because the corresponding support function is well-defined:][
  生成函数 $S_m$ 是可逆的，因为对应的支撑函数是良定义的：
]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "support"_(S_m)(S, T) = cases(
    emptyset & "if" T = "Top",
    {(S_1, T_1), (S_2, T_2)} & "if" S = S_1 times S_2 "and" T = T_1 times T_2,
    {(T_1, S_1), (S_2, T_2)} & "if" S = S_1 -> S_2 "and" T = T_1 -> T_2,
    {(S, [X |-> mu X . T_1] T_1)} & "if" T = mu X . T_1,
    {([X |-> mu X . S_1] S_1, T)} & "if" S = mu X . S_1 "and" T != mu X . T_1 "and" T != "Top",
    arrow.t & "otherwise",
  ) $]
]

#p2[The subtype relation on µ-types so far has been introduced independently of the previously defined subtyping on tree types.][
  到目前为止，µ-类型上的子类型关系是独立于先前定义的树类型子类型化引入的。
]

#bi[Since we think of µ-types as just a way of representing regular types in a finite form, it is necessary to ensure that the two notions of subtyping correspond to each other.][既然我们把 µ-类型只看作以有限形式表示正则类型的一种方式，就必须确保这两种子类型化概念相互对应。]

#bi[The next theorem (21.8.7) establishes this correspondence.][下一个定理（21.8.7）建立了这种对应。]

#bi[But first, we need a technical lemma.][但首先，我们需要一个技术性引理。]

#thm("Lemma", "引理", "21.8.6", "", "")

#bi[Suppose that $R subset.eq cal(T)_m times cal(T)_m$ is $S_m$-consistent. For any $(S, T) in R$, there is some $(S', T') in R$ such that $"treeof"(S', T') = "treeof"(S, T)$ and neither $S'$ nor $T'$ starts with $mu$. #h(1fr) □][设 $R subset.eq cal(T)_m times cal(T)_m$ 是 $S_m$-一致的。对任意 $(S, T) in R$，存在某个 $(S', T') in R$，使得 $"treeof"(S', T') = "treeof"(S, T)$，且 $S'$ 与 $T'$ 都不以 $mu$ 开头。#h(1fr) □]

#bi[*Proof:* By induction on the total number of $mu$s at the front of $S$ and $T$.][*证明：*对 $S$ 与 $T$ 前端的 $mu$ 的总数作归纳。]

#bi[If neither $S$ nor $T$ starts with $mu$, then we can take $(S', T') = (S, T)$.][若 $S$ 与 $T$ 都不以 $mu$ 开头，则可取 $(S', T') = (S, T)$。]

#bi[On the other hand, if $(S, T) = (S, mu X . T_1)$, then by the $S_m$-consistency of $R$, we have $(S, T) in S_m (R)$, so $(S'', T'') = (S, [X |-> mu X . T_1] T_1) in R$.][另一方面，若 $(S, T) = (S, mu X . T_1)$，则由 $R$ 的 $S_m$-一致性，有 $(S, T) in S_m (R)$，故 $(S'', T'') = (S, [X |-> mu X . T_1] T_1) in R$。]

#bi[Since $T$ is contractive, the result $T''$ of unfolding $T$ has one fewer $mu$ at the front than $T$ does.][由于 $T$ 是收缩的，展开 $T$ 所得的结果 $T''$ 前端的 $mu$ 比 $T$ 少一个。]

#bi[By the induction hypothesis, there is some $(S', T') in R$ such that neither $S'$ nor $T'$ starts with $mu$ and such that $"treeof"(S'', T'') = (S', T')$.][由归纳假设，存在某个 $(S', T') in R$，使得 $S'$ 与 $T'$ 都不以 $mu$ 开头，且 $"treeof"(S'', T'') = (S', T')$。]

#bi[Since, by the definition of $"treeof"$, $"treeof"(S, T) = "treeof"(S'', T'')$, the pair $(S', T')$ is the one we need.][由于按 $"treeof"$ 的定义有 $"treeof"(S, T) = "treeof"(S'', T'')$，序对 $(S', T')$ 正是我们需要的。]

#bi[The case where $(S, T) = (mu X . S_1, T)$ is similar. #h(1fr) □][$(S, T) = (mu X . S_1, T)$ 的情形类似。#h(1fr) □]

#thm("Theorem", "定理", "21.8.7", "", "")

#bi[Let $(S, T) in cal(T)_m times cal(T)_m$. Then $(S, T) in nu S_m$ iff $"treeof"(S, T) in nu S$. #h(1fr) □][设 $(S, T) in cal(T)_m times cal(T)_m$。那么 $(S, T) in nu S_m$ 当且仅当 $"treeof"(S, T) in nu S$。#h(1fr) □]

#bi[*Proof:* First, let us consider the “only if” direction—that $(S, T) in nu S_m$ implies $"treeof"(S, T) in nu S$.][*证明：*首先考虑「仅当」方向——即 $(S, T) in nu S_m$ 蕴含 $"treeof"(S, T) in nu S$。]

#bi[Let $(A, B) = "treeof"(S, T) in cal(T) times cal(T)$.][令 $(A, B) = "treeof"(S, T) in cal(T) times cal(T)$。]

#bi[By the coinduction principle, the result will follow if we can exhibit an $S$-consistent set $Q in cal(T) times cal(T)$ such that $(A, B) in Q$.][由共归纳原则，只要能给出一个 $S$-一致的集合 $Q in cal(T) times cal(T)$ 使得 $(A, B) in Q$，结论便随之成立。]

#bi[Our claim is that $Q = "treeof"(nu S_m)$ is such a set.][我们断言 $Q = "treeof"(nu S_m)$ 就是这样的集合。]

#bi[To verify this, we must show that $(A', B') in S(Q)$ for every $(A', B') in Q$.][为验证这一点，必须证明对每个 $(A', B') in Q$ 都有 $(A', B') in S(Q)$。]

#p2[Let $(S', T') in nu S_m$ be a pair of µ-types such that $"treeof"(S', T') = (A', B')$.][
  设 $(S', T') in nu S_m$ 是一对 µ-类型，使得 $"treeof"(S', T') = (A', B')$。
]

#bi[By Lemma 21.8.6, we may assume that neither $S'$ nor $T'$ starts with $mu$.][由引理 21.8.6，可以假定 $S'$ 与 $T'$ 都不以 $mu$ 开头。]

#bi[Since $nu S_m$ is $S_m$-consistent, $(S', T')$ must be supported by one of the clauses in the definition of $S_m$—i.e., it must have one of the following shapes.][由于 $nu S_m$ 是 $S_m$-一致的，$(S', T')$ 必由 $S_m$ 定义中的某个子句支撑——即它必具有下列形状之一。]

#bi[*Case:* $(S', T') = (S', "Top")$. Then $B' = "Top"$, and $(A', B') in S(Q)$ by the definition of $S$.][*情形：*$(S', T') = (S', "Top")$。那么 $B' = "Top"$，由 $S$ 的定义得 $(A', B') in S(Q)$。]

#bi[*Case:* $(S', T') = (S_1 times S_2, T_1 times T_2)$ with $(S_1, T_1), (S_2, T_2) in nu S_m$.][*情形：*$(S', T') = (S_1 times S_2, T_1 times T_2)$，且 $(S_1, T_1), (S_2, T_2) in nu S_m$。]

#bi[By the definition of $"treeof"$, we have $B' = "treeof"(T') = B_1 times B_2$, where each $B_i = "treeof"(T_i)$.][由 $"treeof"$ 的定义，$B' = "treeof"(T') = B_1 times B_2$，其中每个 $B_i = "treeof"(T_i)$。]

#bi[Similarly, $A' = A_1 times A_2$, where $A_i = "treeof"(S_i)$.][类似地，$A' = A_1 times A_2$，其中 $A_i = "treeof"(S_i)$。]

#bi[Applying $"treeof"$ to these pairs gives $(A_1, B_1), (A_2, B_2) in Q$.][对这些对应用 $"treeof"$ 得 $(A_1, B_1), (A_2, B_2) in Q$。]

#bi[But then, by the definition of $S$, we have $(A, B) = (A_1 times A_2, B_1 times B_2) in S(Q)$.][但于是由 $S$ 的定义，有 $(A, B) = (A_1 times A_2, B_1 times B_2) in S(Q)$。]

#bi[*Case:* $(S', T') = (S_1 -> S_2, T_1 -> T_2)$ with $(T_1, S_1), (S_2, T_2) in nu S_m$. Similar.][*情形：*$(S', T') = (S_1 -> S_2, T_1 -> T_2)$，且 $(T_1, S_1), (S_2, T_2) in nu S_m$。类似。]

#p2[Next, let us check the “if” direction of the theorem—that $"treeof"(S, T) in nu S$ implies $(S, T) in nu S_m$.][
  接下来检查定理的「若」方向——即 $"treeof"(S, T) in nu S$ 蕴含 $(S, T) in nu S_m$。
]

#bi[By the coinduction principle, it suffices to exhibit an $S_m$-consistent set $R in cal(T)_m times cal(T)_m$ with $(S, T) in R$.][由共归纳原则，只需给出一个 $S_m$-一致的集合 $R in cal(T)_m times cal(T)_m$ 且 $(S, T) in R$。]

#bi[We claim that $R = {(S', T') in cal(T)_m times cal(T)_m | "treeof"(S', T') in nu S}$.][我们断言 $R = {(S', T') in cal(T)_m times cal(T)_m | "treeof"(S', T') in nu S}$。]

#bi[Clearly, $(S, T) in R$.][显然 $(S, T) in R$。]

#bi[To finish the proof, we must now show that $(S', T') in R$ implies $(S', T') in S_m (R)$.][为完成证明，现在必须证明 $(S', T') in R$ 蕴含 $(S', T') in S_m (R)$。]

#p2[Note that, since $nu S$ is $S$-consistent, any pair $(A', B') in nu S$ must have one of the forms $(A', "Top")$, $(A_1 times A_2, B_1 times B_2)$, or $(A_1 -> A_2, B_1 -> B_2)$.][
  注意，由于 $nu S$ 是 $S$-一致的，任何对 $(A', B') in nu S$ 必具有 $(A', "Top")$、$(A_1 times A_2, B_1 times B_2)$ 或 $(A_1 -> A_2, B_1 -> B_2)$ 之一的形式。
]

#bi[From this and the definition of $"treeof"$, we see that any pair $(S', T') in R$ must have one of the forms $(S', "Top")$, $(S_1 times S_2, T_1 times T_2)$, $(S_1 -> S_2, T_1 -> T_2)$, $(S', mu X . T_1)$, or $(mu X . S_1, T')$.][由此及 $"treeof"$ 的定义可知，任何对 $(S', T') in R$ 必具有 $(S', "Top")$、$(S_1 times S_2, T_1 times T_2)$、$(S_1 -> S_2, T_1 -> T_2)$、$(S', mu X . T_1)$ 或 $(mu X . S_1, T')$ 之一的形式。]

#bi[We consider each of these cases in turn.][我们依次考虑这些情形。]

#bi[*Case:* $(S', T') = (S', "Top")$. Then $(S', T') in S_m (R)$ immediately, by the definition of $S_m$.][*情形：*$(S', T') = (S', "Top")$。那么由 $S_m$ 的定义立即得 $(S', T') in S_m (R)$。]

#bi[*Case:* $(S', T') = (S_1 times S_2, T_1 times T_2)$. Let $(A', B') = "treeof"(S', T')$.][*情形：*$(S', T') = (S_1 times S_2, T_1 times T_2)$。令 $(A', B') = "treeof"(S', T')$。]

#bi[Then $(A', B') = (A_1 times A_2, B_1 times B_2)$, with $A_i = "treeof"(S_i)$ and $B_i = "treeof"(T_i)$.][那么 $(A', B') = (A_1 times A_2, B_1 times B_2)$，其中 $A_i = "treeof"(S_i)$、$B_i = "treeof"(T_i)$。]

#bi[Since $(A', B') in nu S$, the $S$-consistency of $nu S$ implies that $(A_i, B_i) in nu S$, which in turn yields $(S_i, T_i) in R$, by the definition of $R$.][由于 $(A', B') in nu S$，$nu S$ 的 $S$-一致性蕴含 $(A_i, B_i) in nu S$；再由 $R$ 的定义得 $(S_i, T_i) in R$。]

#bi[The definition of $S_m$ yields $(S', T') = (S_1 times S_2, T_1 times T_2) in S_m (R)$.][由 $S_m$ 的定义得 $(S', T') = (S_1 times S_2, T_1 times T_2) in S_m (R)$。]

#bi[*Case:* $(S', T') = (S_1 -> S_2, T_1 -> T_2)$. Similar.][*情形：*$(S', T') = (S_1 -> S_2, T_1 -> T_2)$。类似。]

#bi[*Case:* $(S', T') = (S', mu X . T_1)$. Let $T'' = [X |-> mu X . T_1] T_1$.][*情形：*$(S', T') = (S', mu X . T_1)$。令 $T'' = [X |-> mu X . T_1] T_1$。]

#bi[By definition, $"treeof"(T'') = "treeof"(T')$.][按定义，$"treeof"(T'') = "treeof"(T')$。]

#bi[Therefore, by the definition of $R$, we have $(S', T'') in R$, and so $(S', T') in S_m (R)$, by the definition of $S_m$.][因此由 $R$ 的定义有 $(S', T'') in R$，再由 $S_m$ 的定义得 $(S', T') in S_m (R)$。]

#bi[*Case:* $(S', T') = (mu X . S_1, T')$. If $T' = "Top"$ or $T'$ starts with $mu$, then one of the cases above applies; otherwise, the argument is similar to the previous one. #h(1fr) □][*情形：*$(S', T') = (mu X . S_1, T')$。若 $T' = "Top"$ 或 $T'$ 以 $mu$ 开头，则上述某个情形适用；否则论证与上一情形类似。#h(1fr) □]

#p2[The correspondence established by the theorem is a statement of soundness and completeness of subtyping between µ-types, as defined in this section, with respect to the ordinary subtype relation between infinite tree types, restricted to those tree types that can be represented by finite µ-expressions.][
  该定理建立的对应，是关于本节定义的 µ-类型之间子类型化相对于无限树类型之间通常子类型关系（限制在可由有限 µ-表达式表示的那些树类型上）的可靠性与完备性陈述。
]

#sec("21.9", [Counting Subexpressions], [子表达式计数])

#bi[Instantiating the generic algorithm $"gfpt"$ (21.6.4) with the specific support function $"support"_(S_m)$ for the subtype relation on µ-types (21.8.4) yields the subtyping algorithm shown in Figure 21-4.][把通用算法 $"gfpt"$（21.6.4）与 µ-类型子类型关系（21.8.4）的具体支撑函数 $"support"_(S_m)$ 相结合，得到图 21-4 所示的子类型化算法。]

#bi[The argument in Section 21.6 shows that the termination of this algorithm can be guaranteed if $"reachable"_(S_m)(S, T)$ is finite for any pair of µ-types $(S, T)$.][§21.6 的论证表明，若对任意一对 µ-类型 $(S, T)$，$"reachable"_(S_m)(S, T)$ 有限，则该算法的终止性可以得到保证。]

#bi[The present section is devoted to proving that this is the case (Proposition 21.9.11).][本节致力于证明情况正是如此（命题 21.9.11）。]

#fig("assets/fig/fig_p327_0.png", [Figure 21-4: Concrete subtyping algorithm for µ-types.], [图 21-4：µ-类型的具体子类型化算法。], 100)

#p2[At first glance, the property seems almost obvious, but proving it rigorously requires a surprising amount of work.][
  乍看之下，这一性质几乎显而易见，但要严格证明它却需要惊人的工作量。
]

#bi[The difficulty is that there are two possible ways of defining the set of “closed subexpressions” of a µ-type.][困难在于，定义 µ-类型的「封闭子表达式」集合有两种可能方式。]

#bi[One, which we call *top-down subexpressions*, directly corresponds to the subexpressions generated by $"support"_(S_m)$.][一种我们称为*自顶向下子表达式*，它直接对应于由 $"support"_(S_m)$ 生成的子表达式。]

#bi[The other, called *bottom-up subexpressions*, supports a straightforward proof that the set of closed subexpressions of every closed µ-type is finite.][另一种称为*自底向上子表达式*，它支持一个直接证明：每个封闭 µ-类型的封闭子表达式集合都是有限的。]

#bi[The termination proof proceeds by defining both of these sets and showing that the former is a subset of the latter (Proposition 21.9.10).][终止性证明先定义这两个集合，再证明前者是后者的子集（命题 21.9.10）。]

#bi[The development here is based on Brandt and Henglein’s (1997).][这里的展开基于 Brandt 与 Henglein（1997）的工作。]

#thm("Definition", "定义", "21.9.1", "", "")

#bi[A µ-type $S$ is a *top-down subexpression* of a µ-type $T$, written $S subset.eq.sq T$, if the pair $(S, T)$ is in the least fixed point of the following generating function:][若序对 $(S, T)$ 属于如下生成函数的最小不动点，则称 µ-类型 $S$ 是 µ-类型 $T$ 的*自顶向下子表达式*，记作 $S subset.eq.sq T$：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "TD"(R) = & {(T, T) | T in cal(T)_m} \
    & union {(S, T_1 times T_2) | (S, T_1) in R} \
    & union {(S, T_1 times T_2) | (S, T_2) in R} \
    & union {(S, T_1 -> T_2) | (S, T_1) in R} \
    & union {(S, T_1 -> T_2) | (S, T_2) in R} \
    & union {(S, mu X . T) | (S, [X |-> mu X . T] T) in R}. $]
]

#bi[#text(weight: "bold")[Exercise 21.9.2 [«]]: Give an equivalent definition of the relation $S subset.eq.sq T$ as a set of inference rules. #h(1fr) □][#text(weight: "bold")[练习 21.9.2［«］]：用一组推理规则给出关系 $S subset.eq.sq T$ 的等价定义。#h(1fr) □]

#p2[From the definition of $"support"_(S_m)$ it is easy to see that, for any µ-types $S$ and $T$, all the pairs contained in $"support"_(S_m)(S, T)$ are formed from top-down subexpressions of $S$ and $T$:][
  由 $"support"_(S_m)$ 的定义容易看出，对任意 µ-类型 $S$ 与 $T$，$"support"_(S_m)(S, T)$ 中包含的所有对都由 $S$ 与 $T$ 的自顶向下子表达式构成：
]

#thm("Lemma", "引理", "21.9.3", "", "")

#bi[If $(S', T') in "support"_(S_m)(S, T)$, then either $S' subset.eq.sq S$ or $S' subset.eq.sq T$, and either $T' subset.eq.sq S$ or $T' subset.eq.sq T$. #h(1fr) □][若 $(S', T') in "support"_(S_m)(S, T)$，则 $S' subset.eq.sq S$ 或 $S' subset.eq.sq T$，且 $T' subset.eq.sq S$ 或 $T' subset.eq.sq T$。#h(1fr) □]

#bi[*Proof:* Straightforward inspection of the definition of $"support"_(S_m)$. #h(1fr) □][*证明：*直接检查 $"support"_(S_m)$ 的定义即可。#h(1fr) □]

#bi[Also, the top-down subexpression relation is transitive:][此外，自顶向下子表达式关系是传递的：]

#thm("Lemma", "引理", "21.9.4", "", "")

#bi[If $S subset.eq.sq U$ and $U subset.eq.sq T$, then $S subset.eq.sq T$. #h(1fr) □][若 $S subset.eq.sq U$ 且 $U subset.eq.sq T$，则 $S subset.eq.sq T$。#h(1fr) □]

#bi[*Proof:* The statement of the lemma is equivalent to $forall U, T. U subset.eq.sq T arrow.r.double (forall S. S subset.eq.sq U arrow.r.double S subset.eq.sq T)$.][*证明：*引理的陈述等价于 $forall U, T. U subset.eq.sq T arrow.r.double (forall S. S subset.eq.sq U arrow.r.double S subset.eq.sq T)$。]

#bi[In other words, we must show that $mu "TD" subset.eq R$, where $R = {(U, T) | forall S. S subset.eq.sq U arrow.r.double S subset.eq.sq T}$.][换言之，我们必须证明 $mu "TD" subset.eq R$，其中 $R = {(U, T) | forall S. S subset.eq.sq U arrow.r.double S subset.eq.sq T}$。]

#bi[By the induction principle, it suffices to show that $R$ is $"TD"$-closed—that is, that $"TD"(R) subset.eq R$.][由归纳原则，只需证明 $R$ 是 $"TD"$-闭的——即 $"TD"(R) subset.eq R$。]

#bi[So suppose $(U, T) in "TD"(R)$.][于是设 $(U, T) in "TD"(R)$。]

#bi[Proceed by cases on the clauses in the definition of $"TD"$.][对 $"TD"$ 定义中的子句作情形分析。]

#bi[*Case:* $(U, T) = (T, T)$. Clearly, $(T, T) in R$.][*情形：*$(U, T) = (T, T)$。显然 $(T, T) in R$。]

#bi[*Case:* $(U, T) = (U, T_1 times T_2)$ and $(U, T_1) in R$.][*情形：*$(U, T) = (U, T_1 times T_2)$ 且 $(U, T_1) in R$。]

#bi[Since $(U, T_1) in R$, it must be the case that $S subset.eq.sq U arrow.r.double S subset.eq.sq T_1$ for all $S$.][由于 $(U, T_1) in R$，必有对所有 $S$ 都有 $S subset.eq.sq U arrow.r.double S subset.eq.sq T_1$。]

#bi[By the definition of $subset.eq.sq$, it must also be the case that $S subset.eq.sq U arrow.r.double S subset.eq.sq T_1 times T_2$ for all $S$.][由 $subset.eq.sq$ 的定义，也必有对所有 $S$ 都有 $S subset.eq.sq U arrow.r.double S subset.eq.sq T_1 times T_2$。]

#bi[Thus, $(U, T) = (U, T_1 times T_2) in R$, by the definition of $R$.][因此由 $R$ 的定义，$(U, T) = (U, T_1 times T_2) in R$。]

#bi[*Other cases:* Similar. #h(1fr) □][*其他情形：*类似。#h(1fr) □]

#thm("Proposition", "命题", "21.9.5", "", "")

#bi[If $(S', T') in "reachable"_(S_m)(S, T)$, then $S' subset.eq.sq S$ or $S' subset.eq.sq T$, and $T' subset.eq.sq S$ or $T' subset.eq.sq T$. #h(1fr) □][若 $(S', T') in "reachable"_(S_m)(S, T)$，则 $S' subset.eq.sq S$ 或 $S' subset.eq.sq T$，且 $T' subset.eq.sq S$ 或 $T' subset.eq.sq T$。#h(1fr) □]

#bi[*Proof:* By induction on the definition of $"reachable"_(S_m)$, using transitivity of $subset.eq.sq$. #h(1fr) □][*证明：*对 $"reachable"_(S_m)$ 的定义作归纳，使用 $subset.eq.sq$ 的传递性。#h(1fr) □]

#p2[The finiteness of $"reachable"_(S_m)(S, T)$ will follow (in Proposition 21.9.11) from the above proposition and the fact that any µ-type $U$ has only a finite number of top-down subexpressions.][
  $"reachable"_(S_m)(S, T)$ 的有限性将（在命题 21.9.11 中）由上述命题以及「任何 µ-类型 $U$ 只有有限多个自顶向下子表达式」这一事实推出。
]

#bi[Unfortunately, the latter fact is not obvious from the definition of $subset.eq.sq$.][不幸的是，后一事实从 $subset.eq.sq$ 的定义来看并不明显。]

#bi[Attempting to prove it by structural induction on $U$ using the definition of $"TD"$ does not work because the last clause of $"TD"$ breaks the induction: to construct the subexpressions of $U = mu X . T$, it refers to a potentially larger expression $[X |-> mu X . T]T$.][试图用 $"TD"$ 的定义对 $U$ 作结构归纳来证明它行不通，因为 $"TD"$ 的最后一个子句破坏了归纳：为构造 $U = mu X . T$ 的子表达式，它引用了一个可能更大的表达式 $[X |-> mu X . T]T$。]

#p2[The alternative notion of bottom-up subexpressions avoids this problem by performing the substitution of µ-types for recursion variables after calculating the subexpressions instead of before.][
  另一种自底向上子表达式的概念避免了这个问题：它在计算子表达式之后（而不是之前）执行用 µ-类型替换递归变量。
]

#bi[This change will lead to a simple proof of finiteness.][这一改动将带来一个简单的有限性证明。]

#thm("Definition", "定义", "21.9.6", "", "")

#bi[A µ-type $S$ is a *bottom-up subexpression* of a µ-type $T$, written $S ⪯ T$, if the pair $(S, T)$ is in the least fixed point of the following generating function:][若序对 $(S, T)$ 属于如下生成函数的最小不动点，则称 µ-类型 $S$ 是 µ-类型 $T$ 的*自底向上子表达式*，记作 $S ⪯ T$：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "BU"(R) = & {(T, T) | T in cal(T)_m} \
    & union {(S, T_1 times T_2) | (S, T_1) in R} \
    & union {(S, T_1 times T_2) | (S, T_2) in R} \
    & union {(S, T_1 -> T_2) | (S, T_1) in R} \
    & union {(S, T_1 -> T_2) | (S, T_2) in R} \
    & union {([X |-> mu X . T] S, mu X . T) | (S, T) in R}. $]
]

#p2[This new definition of subexpressions differs from the old one only in the clause for a type starting with a $mu$ binder.][
  这个新的子表达式定义与旧定义只在以 $mu$ 绑定子开头的类型的子句上不同。
]

#bi[To obtain the top-down subexpressions of such a type, we unfolded it first and then collected the subexpressions of the unfolding.][为得到这种类型的自顶向下子表达式，我们先展开它，然后收集展开式的子表达式。]

#bi[To obtain the bottom-up subexpressions, we first collect the (not necessarily closed) subexpressions of the body, and then close them by applying the unfolding substitution.][为得到自底向上子表达式，我们先收集体中的（不一定封闭的）子表达式，然后通过应用展开替换使它们封闭。]

#bi[#text(weight: "bold")[Exercise 21.9.7 [««]]: Give an equivalent definition of the relation $S ⪯ T$ as a set of inference rules. #h(1fr) □][#text(weight: "bold")[练习 21.9.7［««］]：用一组推理规则给出关系 $S ⪯ T$ 的等价定义。#h(1fr) □]

#p2[The fact that an expression has only finitely many bottom-up subexpressions is easily proved.][
  「一个表达式只有有限多个自底向上子表达式」这一事实容易证明。
]

#thm("Lemma", "引理", "21.9.8", "", "")

#bi[${S | S ⪯ T}$ is finite for each $T$. #h(1fr) □][${S | S ⪯ T}$ 对每个 $T$ 都是有限的。#h(1fr) □]

#bi[*Proof:* Straightforward structural induction on $T$, using the following observations, which follow from the definition of $"BU"$ and $⪯$:][*证明：*对 $T$ 作直接的结构归纳，使用下列由 $"BU"$ 与 $⪯$ 的定义得出的观察：]

#bi[• if $T = "Top"$ or $T = X$ then ${S | S ⪯ T} = {T}$;][• 若 $T = "Top"$ 或 $T = X$，则 ${S | S ⪯ T} = {T}$；]

#bi[• if $T = T_1 times T_2$ or $T = T_1 -> T_2$ then ${S | S ⪯ T} = {T} union {S | S ⪯ T_1} union {S | S ⪯ T_2}$;][• 若 $T = T_1 times T_2$ 或 $T = T_1 -> T_2$，则 ${S | S ⪯ T} = {T} union {S | S ⪯ T_1} union {S | S ⪯ T_2}$；]

#bi[• if $T = mu X . T'$ then ${S | S ⪯ T} = {T} union {[X |-> T]S | S ⪯ T'}$. #h(1fr) □][• 若 $T = mu X . T'$，则 ${S | S ⪯ T} = {T} union {[X |-> T]S | S ⪯ T'}$。#h(1fr) □]

#p2[To prove that the bottom-up subexpressions of a type include its top-down subexpressions, we will need the following lemma relating bottom-up subexpressions and substitution.][
  为证明一个类型的自底向上子表达式包含其自顶向下子表达式，我们需要下面这个联系自底向上子表达式与替换的引理。
]

#thm("Lemma", "引理", "21.9.9", "", "")

#bi[If $S ⪯ [X |-> Q]T$, then either $S ⪯ Q$ or else $S = [X |-> Q]S'$ for some $S'$ with $S' ⪯ T$. #h(1fr) □][若 $S ⪯ [X |-> Q]T$，则要么 $S ⪯ Q$，要么对某个满足 $S' ⪯ T$ 的 $S'$ 有 $S = [X |-> Q]S'$。#h(1fr) □]

#bi[*Proof:* By structural induction on $T$.][*证明：*对 $T$ 作结构归纳。]

#bi[*Case:* $T = "Top"$. Only the reflexivity clause of $"BU"$ allows $"Top"$ as the right-hand element of the pair, so we must have $S = "Top"$.][*情形：*$T = "Top"$。只有 $"BU"$ 的自反子句允许 $"Top"$ 作为对的右元素，故必有 $S = "Top"$。]

#bi[Taking $S' = "Top"$ yields the desired result.][取 $S' = "Top"$ 即得所需结果。]

#bi[*Case:* $T = Y$. If $Y = X$, we have $S ⪯ [X |-> Q]T = Q$, and the desired result holds by assumption.][*情形：*$T = Y$。若 $Y = X$，则 $S ⪯ [X |-> Q]T = Q$，所需结果由假设成立。]

#bi[If $Y != X$, we have $S = [X |-> Q]T = Y$.][若 $Y != X$，则 $S = [X |-> Q]T = Y$。]

#bi[Only the reflexivity clause of $"BU"$ can justify this pair, so we must have $S = Y$. Take $S' = Y$ to get the desired result.][只有 $"BU"$ 的自反子句能证成这个对，故必有 $S = Y$。取 $S' = Y$ 即得所需结果。]

#bi[*Case:* $T = T_1 times T_2$. We have $S ⪯ [X |-> Q]T = [X |-> Q]T_1 times [X |-> Q]T_2$.][*情形：*$T = T_1 times T_2$。有 $S ⪯ [X |-> Q]T = [X |-> Q]T_1 times [X |-> Q]T_2$。]

#bi[According to the definition of $"BU"$, there are three ways in which $S$ can be a bottom-up subexpression of this product type.][按 $"BU"$ 的定义，$S$ 成为这个积类型的自底向上子表达式有三种方式。]

#bi[We consider each in turn.][我们依次考虑。]

#bi[*Subcase:* $S = [X |-> Q]T$. Then take $S' = T$.][*子情形：*$S = [X |-> Q]T$。那么取 $S' = T$。]

#bi[*Subcase:* $S ⪯ [X |-> Q]T_1$. By the induction hypothesis, either $S ⪯ Q$ (in which case we are done) or else $S = [X |-> Q]S'$ for some $S' ⪯ T_1$.][*子情形：*$S ⪯ [X |-> Q]T_1$。由归纳假设，要么 $S ⪯ Q$（此时已完成），要么对某个 $S' ⪯ T_1$ 有 $S = [X |-> Q]S'$。]

#bi[The latter alternative implies the desired result $S' ⪯ T_1 times T_2$ by the definition of $"BU"$.][后一可能由 $"BU"$ 的定义蕴含所需结果 $S' ⪯ T_1 times T_2$。]

#bi[*Subcase:* $S ⪯ [X |-> Q]T_2$. Similar.][*子情形：*$S ⪯ [X |-> Q]T_2$。类似。]

#bi[*Case:* $T = T_1 -> T_2$. Similar to the product case.][*情形：*$T = T_1 -> T_2$。与积的情形类似。]

#bi[*Case:* $T = mu Y . T'$. We have $S ⪯ [X |-> Q]T = mu Y . [X |-> Q]T'$.][*情形：*$T = mu Y . T'$。有 $S ⪯ [X |-> Q]T = mu Y . [X |-> Q]T'$。]

#bi[There are two ways in which $S$ can be a bottom-up subexpression of this µ-type.][$S$ 成为这个 µ-类型的自底向上子表达式有两种方式。]

#bi[*Subcase:* $S = [X |-> Q]T$. Take $S' = T$.][*子情形：*$S = [X |-> Q]T$。取 $S' = T$。]

#bi[*Subcase:* $S = [Y |-> mu Y . [X |-> Q]T']S_1$ with $S_1 ⪯ [X |-> Q]T'$. Applying the induction hypothesis gives us two possible alternatives:][*子情形：*$S = [Y |-> mu Y . [X |-> Q]T']S_1$，且 $S_1 ⪯ [X |-> Q]T'$。应用归纳假设给出两种可能：]

#bi[• $S_1 ⪯ Q$. By our conventions on bound variable names, we know that $Y in.not "FV"(Q)$, so it must be that $Y in.not "FV"(S_1)$. But then $S = [Y |-> mu Y . [X |-> Q]T']S_1 = S_1$, so $S ⪯ Q$.][• $S_1 ⪯ Q$。按我们对约束变量名字的约定，已知 $Y in.not "FV"(Q)$，故必有 $Y in.not "FV"(S_1)$。但那么 $S = [Y |-> mu Y . [X |-> Q]T']S_1 = S_1$，故 $S ⪯ Q$。]

#bi[• $S_1 = [X |-> Q]S_2$ for some $S_2$ such that $S_2 ⪯ T'$. In this case, $S = [Y |-> mu Y . [X |-> Q]T']S_1 = [Y |-> mu Y . [X |-> Q]T'][X |-> Q]S_2 = [X |-> Q][Y |-> mu Y . T']S_2$.][• 对某个满足 $S_2 ⪯ T'$ 的 $S_2$ 有 $S_1 = [X |-> Q]S_2$。此时 $S = [Y |-> mu Y . [X |-> Q]T']S_1 = [Y |-> mu Y . [X |-> Q]T'][X |-> Q]S_2 = [X |-> Q][Y |-> mu Y . T']S_2$。]

#bi[Take $S' = [Y |-> mu Y . T']S_2$ to obtain the desired result. #h(1fr) □][取 $S' = [Y |-> mu Y . T']S_2$ 即得所需结果。#h(1fr) □]

#p2[The final piece of the proof establishes that every top-down subexpression of a µ-type can be found among its bottom-up subexpressions.][
  证明的最后一块确立：µ-类型的每个自顶向下子表达式都能在其自底向上子表达式中找到。
]

#thm("Proposition", "命题", "21.9.10", "", "")

#bi[If $S subset.eq.sq T$, then $S ⪯ T$. #h(1fr) □][若 $S subset.eq.sq T$，则 $S ⪯ T$。#h(1fr) □]

#bi[*Proof:* We want to show that $mu "TD" subset.eq mu "BU"$.][*证明：*我们要证明 $mu "TD" subset.eq mu "BU"$。]

#bi[By the principle of induction, this will follow if we can show that $mu "BU"$ is $"TD"$-closed—that is, $"TD"(mu "BU") subset.eq mu "BU"$.][由归纳原则，只要能证明 $mu "BU"$ 是 $"TD"$-闭的——即 $"TD"(mu "BU") subset.eq mu "BU"$——即可。]

#bi[In other words, we want to show that $(A, B) in "TD"(mu "BU")$ implies $(A, B) in mu "BU" = "BU"(mu "BU")$.][换言之，我们要证明 $(A, B) in "TD"(mu "BU")$ 蕴含 $(A, B) in mu "BU" = "BU"(mu "BU")$。]

#bi[The latter will be true if every clause of $"TD"$ that could have generated $(A, B)$ from $mu "BU"$ is matched by a clause of $"BU"$ that also generates $(A, B)$ from $mu "BU"$.][若 $"TD"$ 中每个可能从 $mu "BU"$ 生成 $(A, B)$ 的子句，都有 $"BU"$ 的一个子句与之匹配、同样从 $mu "BU"$ 生成 $(A, B)$，则后一断言成立。]

#bi[This is trivially true for all the clauses of $"TD"$ except the last, since they are exactly the same as the corresponding clauses of $"BU"$.][对 $"TD"$ 除最后一条之外的所有子句，这显然成立，因为它们与 $"BU"$ 的对应子句完全相同。]

#bi[In the last clause, $(A, B) = (S, mu X . T) in "TD"(mu "BU")$ and $(S, [X |-> mu X . T]T) in mu "BU"$ or, equivalently, $S ⪯ [X |-> mu X . T]T$.][在最后一条子句中，$(A, B) = (S, mu X . T) in "TD"(mu "BU")$，且 $(S, [X |-> mu X . T]T) in mu "BU"$，等价地 $S ⪯ [X |-> mu X . T]T$。]

#bi[By Lemma 21.9.9, either $S ⪯ mu X . T$, which is $(S, mu X . T) in mu "BU"$, what is needed, or $S = [X |-> mu X . T]S'$ for some $S'$ with $(S', T) in mu "BU"$.][由引理 21.9.9，要么 $S ⪯ mu X . T$，即 $(S, mu X . T) in mu "BU"$，正是所需；要么对某个满足 $(S', T) in mu "BU"$ 的 $S'$ 有 $S = [X |-> mu X . T]S'$。]

#bi[The latter implies $(S, mu X . T) in "BU"(mu "BU") = mu "BU"$, by the last clause of $"BU"$. #h(1fr) □][后一可能由 $"BU"$ 的最后一个子句蕴含 $(S, mu X . T) in "BU"(mu "BU") = mu "BU"$。#h(1fr) □]

#p2[Combining the facts established in this section gives us the final result.][
  把本节建立的事实结合起来，就得到最终结果。
]

#thm("Proposition", "命题", "21.9.11", "", "")

#bi[For any µ-types $S$ and $T$, the set $"reachable"_(S_m)(S, T)$ is finite. #h(1fr) □][对任意 µ-类型 $S$ 与 $T$，集合 $"reachable"_(S_m)(S, T)$ 有限。#h(1fr) □]

#bi[*Proof:* For $S$ and $T$, let $"Td"$ be the set of all their top-down subexpressions, and $"Bu"$ be the set of all their bottom-up subexpressions.][*证明：*对 $S$ 与 $T$，令 $"Td"$ 为它们所有自顶向下子表达式的集合，$"Bu"$ 为它们所有自底向上子表达式的集合。]

#bi[According to Proposition 21.9.5, $"reachable"_(S_m)(S, T) subset.eq "Td" times "Td"$.][按命题 21.9.5，$"reachable"_(S_m)(S, T) subset.eq "Td" times "Td"$。]

#bi[By Proposition 21.9.10, $"Td" times "Td" subset.eq "Bu" times "Bu"$.][由命题 21.9.10，$"Td" times "Td" subset.eq "Bu" times "Bu"$。]

#bi[By Lemma 21.9.8, the latter set is finite.][由引理 21.9.8，后一集合有限。]

#bi[Therefore, $"reachable"_(S_m)(S, T)$ is finite. #h(1fr) □][因此 $"reachable"_(S_m)(S, T)$ 有限。#h(1fr) □]

#sec("21.10", [Digression: An Exponential Algorithm], [题外话：一个指数算法])

#bi[The algorithm $"subtype"$ presented at the beginning of §21.9 (Figure 21-4) can be simplified a bit more by making it return just a boolean value rather than a new set of assumptions (see Figure 21-5).][§21.9 开头给出（图 21-4）的算法 $"subtype"$ 还可以再简化一点：让它只返回布尔值，而不是返回新的假设集合（见图 21-5）。]

#bi[The resulting procedure, $"subtypeac"$, corresponds to Amadio and Cardelli’s algorithm for checking subtyping (1993).][所得过程 $"subtypeac"$ 对应于 Amadio 与 Cardelli 检查子类型化的算法（1993）。]

#bi[It computes the same relation as the one computed by $"subtype"$, but much less efficiently because it does not remember pairs of types in the subtype relation across the recursive calls in the $arrow.r$ and $times$ cases.][它计算与 $"subtype"$ 相同的关系，但效率低得多，因为在 $arrow.r$ 与 $times$ 情形中，它不会跨递归调用记住处于子类型关系中的类型对。]

#bi[This seemingly innocent change results in a blowup of the number of recursive calls the algorithm makes.][这个看似无害的改动导致算法进行的递归调用数量爆炸。]

#bi[Whereas the number of recursive calls made by $"subtype"$ is proportional to the square of the total number of subexpressions in the two argument types (as can be seen by inspecting the proofs of Lemma 21.9.8 and Proposition 21.9.11), in the case of $"subtypeac"$ it is exponential.][$"subtype"$ 的递归调用次数与两个参数类型中子表达式总数之平方成正比（从引理 21.9.8 与命题 21.9.11 的证明可以看出），而 $"subtypeac"$ 的递归调用次数则是指数级的。]

#fig("assets/fig/fig_p332_0.png", [Figure 21-5: Amadio and Cardelli’s subtyping algorithm.], [图 21-5：Amadio 与 Cardelli 的子类型化算法。], 100)

#p2[The exponential behavior of $"subtypeac"$ can be seen clearly in the following example.][
  $"subtypeac"$ 的指数行为在下面这个例子中可以清楚看出。
]

#bi[Define families of types $S_n$ and $T_n$ inductively as follows:][如下归纳定义类型族 $S_n$ 与 $T_n$：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ S_0 &= mu X . "Top" times X & quad S_(n+1) &= mu X . X -> S_n \
    T_0 &= mu X . "Top" times ("Top" times X) & quad T_(n+1) &= mu X . X -> T_n. $]
]

#bi[Since $S_n$ and $T_n$ each contain just one occurrence of $S_(n-1)$ and $T_(n-1)$, respectively, their size (after expanding abbreviations) will be linear in $n$.][由于 $S_n$ 与 $T_n$ 各自只包含一处 $S_(n-1)$ 与 $T_(n-1)$ 的出现，它们的大小（展开缩写后）与 $n$ 成线性关系。]

#bi[Checking $S_n <: T_n$ generates an exponential derivation, however, as can be seen by the following sequence of recursive calls][然而，检查 $S_n <: T_n$ 会生成指数大小的推导，从下面的递归调用序列可以看出]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "subtypeac"(emptyset, S_n, T_n) \
    = "subtypeac"(A_1, S_n -> S_(n-1), T_n) \
    = "subtypeac"(A_2, S_n -> S_(n-1), T_n -> T_(n-1)) \
    = "subtypeac"(A_3, T_n, S_n) "and" "subtypeac"(A_3, S_(n-1), T_(n-1)) \
    = "subtypeac"(A_4, T_n -> T_(n-1), S_n) "and" dots.c \
    = "subtypeac"(A_5, T_n -> T_(n-1), S_n -> S_(n-1)) "and" dots.c \
    = underline("subtypeac"(A_6, S_n, T_n)) "and" underline("subtypeac"(A_6, T_(n-1), S_(n-1))) "and" dots.c \
    = "etc.", $]
]

#bi[where][其中]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ A_1 &= {(S_n, T_n)} \
    A_2 &= A_1 union {(S_n -> S_(n-1), T_n)} \
    A_3 &= A_2 union {(S_n -> S_(n-1), T_n -> T_(n-1))} \
    A_4 &= A_3 union {(T_n, S_n)} \
    A_5 &= A_4 union {(T_n -> T_(n-1), S_n)} \
    A_6 &= A_5 union {(T_n -> T_(n-1), S_n -> S_(n-1))}. $]
]

#bi[Notice that the initial call $"subtypeac"(emptyset, S_n, T_n)$ results in the two underlined recursive calls of the same form involving $S_(n-1)$ and $T_(n-1)$.][注意，初始调用 $"subtypeac"(emptyset, S_n, T_n)$ 产生了两个下划线标出的、形式相同并涉及 $S_(n-1)$ 与 $T_(n-1)$ 的递归调用。]

#bi[These, in turn, will each give rise to two recursive calls involving $S_(n-2)$ and $T_(n-2)$, and so on.][它们又各自产生两个涉及 $S_(n-2)$ 与 $T_(n-2)$ 的递归调用，依此类推。]

#bi[The total number of recursive calls is thus proportional to $2^n$.][因此递归调用的总数与 $2^n$ 成正比。]

#sec("21.11", [Subtyping Iso-Recursive Types], [同构递归类型的子类型化])

#bi[We remarked in §20.2 that some treatments of recursive types adopt an iso-recursive presentation, where the folding and unfolding of recursive types is witnessed explicitly by the term constructors $"fold"$ and $"unfold"$.][我们在 §20.2 提到，有些对递归类型的处理采用同构递归表述，其中递归类型的折叠与展开由项构造子 $"fold"$ 与 $"unfold"$ 显式见证。]

#bi[In such languages, the µ type constructor is “rigid,” in the sense that its position in a type affects how terms belonging to this type can be used.][在这样的语言中，µ 类型构造子是「刚性的」：它在类型中的位置会影响属于该类型的项可以如何使用。]

#p2[If we add subtyping to a language with iso-recursive types, the rigidity of the µ constructor also affects the subtype relation.][
  若给带同构递归类型的语言加上子类型化，µ 构造子的刚性也会影响子类型关系。
]

#bi[Instead of intuitively “unrolling to the limit, then subtyping,” as we have done in most of this chapter, we must define subtyping rules involving recursive types directly.][与本章大部分内容中直观的「一直展开到极限，然后再子类型化」不同，我们必须直接定义涉及递归类型的子类型化规则。]

#p2[The most common definition of iso-recursive subtyping is the *Amber rule*—so-called because it was popularized by Cardelli’s Amber language (1986):][
  同构递归子类型化最常见的定义是 *Amber 规则*——之所以这样称呼，是因为它由 Cardelli 的 Amber 语言（1986）普及：
]

#rule-box(label: "S-Amber",
  premises: (([$Sigma, X <: Y tack S <: T$],),),
  conclusion: ([$Sigma tack mu X . S <: mu Y . T$],),
)

#bi[Intuitively, this rule can be read, “To show that $mu X . S$ is a subtype of $mu Y . T$ under some set of assumptions $Sigma$, it suffices to show $S <: T$ under the additional assumption that $X <: Y$.”][直观上，这条规则可以读作：「要证明在某些假设集合 $Sigma$ 下 $mu X . S$ 是 $mu Y . T$ 的子类型，只需在附加假设 $X <: Y$ 下证明 $S <: T$。」]

#bi[$Sigma$ here is just a set of pairs of recursion variables, recording the pairs of recursive types that have already been considered.][这里的 $Sigma$ 只是一个递归变量对构成的集合，记录已经被考虑过的递归类型对。]

#bi[These assumptions are used by another subtyping rule][这些假设由另一条子类型化规则使用]

#rule-box(label: "S-Assumption",
  premises: (([$(X <: Y) in Sigma$],),),
  conclusion: ([$Sigma tack X <: Y$],),
)

#bi[that allows us to conclude $X <: Y$ if we are currently assuming it.][它允许我们在当前正假设 $X <: Y$ 时得出 $X <: Y$。]

#p2[In effect, adding these two rules to the usual subtyping algorithm from Chapter 16 (and extending the other rules so that they pass $Sigma$ through from premises to conclusion) yields an algorithm that behaves somewhat like the $"subtypeac"$ algorithm in Figure 21-5, with $Sigma$ playing the role of $A$.][
  实际上，把这两条规则加入第 16 章通常的子类型化算法（并扩展其他规则，使它们把 $Sigma$ 从前提到结论传递下去），得到的算法行为有点像图 21-5 中的 $"subtypeac"$ 算法，其中 $Sigma$ 扮演 $A$ 的角色。
]

#bi[The differences are that (1) we “unfold” recursive types only when they appear on both sides of the $<:$ at once, and (2) we do not substitute the recursive types into their bodies (we just leave them as variables), which makes it easy to see that the algorithm terminates.][区别在于：（1）我们只在递归类型同时出现在 $<:$ 两侧时「展开」它们；（2）我们不把递归类型替换到它们的体中（只把它们留作变量），这使得很容易看出算法终止。]

#p2[The subtyping rules found in nominal type systems (such as Featherweight Java, Chapter 19) are closely related to the Amber rule.][
  名义类型系统（例如第 19 章的 Featherweight Java）中的子类型化规则与 Amber 规则密切相关。
]

#bi[#text(weight: "bold")[Exercise 21.11.1 [Recommended, ««]]: Find recursive types $S$ and $T$ such that $S <: T$ using the equi-recursive definition, but not using the Amber rule. #h(1fr) □][#text(weight: "bold")[练习 21.11.1［推荐，««］]：找出递归类型 $S$ 与 $T$，使得按等价递归定义有 $S <: T$，但按 Amber 规则不成立。#h(1fr) □]

#sec("21.12", [Notes], [注记])

#bi[This chapter is based on a tutorial article by Gapeyev, Levin, and Pierce (2000).][本章基于 Gapeyev、Levin 与 Pierce（2000）的一篇教程文章。]

#p2[Background on coinduction can be found in Barwise and Moss’s *Vicious Circles* (1996), Gordon’s tutorial on coinduction and functional programming (1995), and Milner and Tofte’s expository article on coinduction in programming language semantics (1991a).][
  关于共归纳的背景，可参见 Barwise 与 Moss 的 *Vicious Circles*（1996）、Gordon 关于共归纳与函数式程序设计的教程（1995），以及 Milner 与 Tofte 关于程序设计语言语义中共归纳的阐述性文章（1991a）。
]

#bi[For basic information on monotone functions and fixed points see Aczel (1977) and Davey and Priestley (1990).][关于单调函数与不动点的基础知识，见 Aczel（1977）与 Davey 和 Priestley（1990）。]

#p2[The use of coinductive proof methods in computer science dates from the 1970s, for example in the work of Milner (1980) and Park (1981) on concurrency; also see Arbib and Manes’s categorical discussion of duality in automata theory (1975).][
  共归纳证明方法在计算机科学中的使用可追溯到 1970 年代，例如 Milner（1980）与 Park（1981）关于并发的工作；另见 Arbib 与 Manes 关于自动机理论中对偶性的范畴论讨论（1975）。
]

#bi[But the use of induction in its dual “co-” form was familiar to mathematicians considerably earlier and is developed explicitly in, for example, universal algebra and category theory.][但归纳以其对偶的「共」形式的使用，数学家早在更久以前就已熟悉，并在例如泛代数与范畴论中得到了明确发展。]

#bi[Aczel’s seminal book (1988) on non-well-founded sets includes a brief historical survey.][Aczel 关于非良基集合的开创性著作（1988）包含一段简明的历史综述。]

#p2[Amadio and Cardelli (1993) gave the first subtyping algorithm for recursive types.][
  Amadio 与 Cardelli（1993）给出了第一个递归类型子类型化算法。
]

#bi[Their paper defines three relations: an inclusion relation between infinite trees, an algorithm that checks subtyping between µ-types, and a reference subtype relation between µ-types defined as the least fixed point of a set of declarative inference rules; these relations are proved to be equivalent, and connected to a model construction based on partial equivalence relations.][他们的论文定义了三种关系：无限树之间的包含关系、检查 µ-类型之间子类型化的算法，以及把 µ-类型之间的参照子类型关系定义为声明式推理规则集合的最小不动点；这些关系被证明彼此等价，并与基于部分等价关系的模型构造联系起来。]

#bi[Coinduction is not used; instead, to reason about infinite trees, a notion of finite approximations of an infinite tree is introduced.][他们没有使用共归纳；相反，为了推理无限树，引入了无限树的有限近似的概念。]

#bi[This notion plays a key role in many of the proofs.][这一概念在许多证明中起关键作用。]

#p2[Brandt and Henglein (1997) laid bare the underlying coinductive nature of Amadio and Cardelli’s system, giving a new inductive axiomatization of the subtype relation that is sound and complete with respect to that of Amadio and Cardelli.][
  Brandt 与 Henglein（1997）揭示了 Amadio 与 Cardelli 系统底层的共归纳本质，给出了子类型关系的新的归纳公理化，它相对于 Amadio 与 Cardelli 的公理化是可靠且完备的。
]

#bi[The so-called Arrow/Fix rule of the axiomatization embodies the coinductiveness of the system.][该公理化中所谓的 Arrow/Fix 规则体现了系统的共归纳性。]

#bi[The paper describes a general method for deriving an inductive axiomatization for relations that are naturally defined by coinduction and presents a detailed proof of termination for a subtyping algorithm.][该文描述了为自然由共归纳定义的关系导出归纳公理化的一般方法，并给出了子类型化算法终止性的详细证明。]

#bi[§21.9 of the present chapter closely follows the latter proof.][本章 §21.9 紧密遵循了后一证明。]

#bi[Brandt and Henglein establish that the complexity of their algorithm is $O(n^2)$.][Brandt 与 Henglein 证明了他们算法的复杂度为 $O(n^2)$。]

#p2[Kozen, Palsberg, and Schwartzbach (1993) obtain an elegant quadratic subtyping algorithm by observing that a regular recursive type corresponds to an automaton with labeled states.][
  Kozen、Palsberg 与 Schwartzbach（1993）通过观察「正则递归类型对应于带标号状态的自动机」，得到了一个优雅的二次子类型化算法。
]

#bi[They define a product of two automata that yields a conventional word automaton accepting a word iff the types corresponding to the original automata are not in the subtype relation.][他们定义两个自动机的积，得到一个传统的字自动机，它接受一个字当且仅当原自动机对应的类型不在子类型关系中。]

#bi[A linear-time emptiness test now solves the subtyping problem.][一个线性时间的空性测试即可解决子类型化问题。]

#bi[This fact, plus the quadratic complexity of product construction and linear-time conversion from types to automata, gives an overall quadratic complexity.][这一事实，加上积构造的二次复杂度与从类型到自动机的线性时间转换，给出整体的二次复杂度。]

#p2[Hosoya, Vouillon, and Pierce (2001) use a related automata-theoretic approach, associating recursive types (with unions) to tree automata in a subtyping algorithm tuned to XML processing applications.][
  Hosoya、Vouillon 与 Pierce（2001）使用相关的自动机论方法，在面向 XML 处理应用调优的子类型化算法中，把（带并集的）递归类型关联到树自动机。
]

#p2[Jim and Palsberg (1999) address type reconstruction (see Chapter 22) for languages with subtyping and recursive types.][
  Jim 与 Palsberg（1999）处理带子类型化与递归类型的语言中的类型重构（见第 22 章）。
]

#bi[As we have done in this chapter, they adopt a coinductive view of the subtype relation over infinite trees and motivate a subtype checking algorithm as a procedure building the minimal simulation (i.e., consistent set, in our terminology) from a given pair of types.][正如本章所做的那样，他们对无限树上的子类型关系采取共归纳观点，并把子类型检查算法解释为从给定类型对出发构造最小模拟（用我们的术语说，即一致集）的过程。]

#bi[They define the notions of consistency and P1-closure of a relation over types, which correspond to our consistency and reachable sets.][他们定义了类型上关系的「一致性」与「P1-闭包」概念，它们对应于我们的一致集与可达集。]

#epigraph[If you think about it long enough, you’ll see that it’s obvious. —Saul Gorn][只要想得足够久，你就会发现它是显然的。——Saul Gorn]
