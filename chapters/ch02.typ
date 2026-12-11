#import "../template.typ": *

#chapter("2", [Mathematical Preliminaries], [数学预备知识])

#bi[Before getting started, we need to establish some common notation and state a few basic mathematical facts.][在开始之前，我们需要确立一些常用记号，并陈述几条基本的数学事实。]

#bi[Most readers should just skim this chapter and refer back to it as necessary.][大多数读者只需略读本章，必要时再回来查阅即可。]

#sec("2.1", [Sets, Relations, and Functions], [集合、关系与函数])

#thm("Definition", "定义", "2.1.1", "", "")

#bi[We use standard notation for sets: curly braces for listing the elements of a set explicitly (${...}$) or showing how to construct one set from another by “comprehension” (${x in S | ...}$), $emptyset$ for the empty set, and $S without T$ for the set difference of $S$ and $T$ (the set of elements of $S$ that are not also elements of $T$).][我们对集合使用标准记号：花括号用于显式列出集合的元素（${...}$），或表示如何通过「概括」（comprehension）由一个集合构造另一个集合（${x in S | ...}$）；$emptyset$ 表示空集，$S without T$ 表示 $S$ 与 $T$ 的集合差（即属于 $S$ 但不属于 $T$ 的元素所构成的集合）。]

#bi[The size of a set $S$ is written $|S|$.][集合 $S$ 的大小写作 $|S|$。]

#bi[The powerset of $S$, i.e., the set of all the subsets of $S$, is written $cal(P)(S)$. #h(1fr) □][$S$ 的幂集，即 $S$ 的所有子集构成的集合，写作 $cal(P)(S)$。#h(1fr) □]

#thm("Definition", "定义", "2.1.2", "", "")

#bi[The set ${0, 1, 2, 3, 4, 5, dots.h}$ of natural numbers is denoted by the symbol $bb(N)$.][自然数集合 ${0, 1, 2, 3, 4, 5, dots.h}$ 用符号 $bb(N)$ 表示。]

#bi[A set is said to be countable if its elements can be placed in one-to-one correspondence with the natural numbers. #h(1fr) □][若一个集合的元素能与自然数建立一一对应，则称该集合是可数的。#h(1fr) □]

#thm("Definition", "定义", "2.1.3", "", "")

#bi[An $n$-place relation on a collection of sets $S_1, S_2, dots.h, S_n$ is a set $R subset.eq S_1 times S_2 times dots.h times S_n$ of tuples of elements from $S_1$ through $S_n$.][集合族 $S_1, S_2, dots.h, S_n$ 上的一个 $n$ 元关系，是由取自 $S_1$ 至 $S_n$ 的元素构成的元组所组成的集合 $R subset.eq S_1 times S_2 times dots.h times S_n$。]

#bi[We say that the elements $s_1 in S_1$ through $s_n in S_n$ are related by $R$ if $(s_1, dots.h, s_n)$ is an element of $R$. #h(1fr) □][若 $(s_1, dots.h, s_n)$ 是 $R$ 的元素，则称元素 $s_1 in S_1$ 到 $s_n in S_n$ 被 $R$ 所关联。#h(1fr) □]

#thm("Definition", "定义", "2.1.4", "", "")

#bi[A one-place relation on a set $S$ is called a predicate on $S$.][集合 $S$ 上的一元关系称为 $S$ 上的谓词。]

#bi[We say that $P$ is true of an element $s in S$ if $s in P$.][若 $s in P$，则称 $P$ 对元素 $s in S$ 为真。]

#bi[To emphasize this intuition, we often write $P(s)$ instead of $s in P$, regarding $P$ as a function mapping elements of $S$ to truth values. #h(1fr) □][为强调这一直观，我们常把 $P$ 看作从 $S$ 的元素到真值的函数，从而写 $P(s)$ 而不写 $s in P$。#h(1fr) □]

#thm("Definition", "定义", "2.1.5", "", "")

#bi[A two-place relation $R$ on sets $S$ and $T$ is called a binary relation.][集合 $S$ 与 $T$ 上的二元关系 $R$ 称为二元关系。]

#bi[We often write $s med R med t$ instead of $(s, t) in R$.][我们常写 $s med R med t$ 而不写 $(s, t) in R$。]

#bi[When $S$ and $T$ are the same set $U$, we say that $R$ is a binary relation on $U$. #h(1fr) □][当 $S$ 与 $T$ 是同一个集合 $U$ 时，我们说 $R$ 是 $U$ 上的二元关系。#h(1fr) □]

#thm("Definition", "定义", "2.1.6", "", "")

#bi[For readability, three- or more place relations are often written using a “mixfix” concrete syntax, where the elements in the relation are separated by a sequence of symbols that jointly constitute the name of the relation.][为便于阅读，三元及以上的关系常采用「混合式」（mixfix）具体语法来书写：关系中的各个元素由一串符号分隔，这些符号合起来构成该关系的名称。]

#bi[For example, for the typing relation for the simply typed lambda-calculus in Chapter 9, we write $Gamma tack s : T$ to mean “the triple $(Gamma, s, T)$ is in the typing relation.” #h(1fr) □][例如，对于第 9 章中简单类型 $lambda$ 演算的定型关系，我们写 $Gamma tack s : T$，意思是「三元组 $(Gamma, s, T)$ 在定型关系中」。#h(1fr) □]

#thm("Definition", "定义", "2.1.7", "", "")

#bi[The domain of a relation $R$ on sets $S$ and $T$, written $"dom"(R)$, is the set of elements $s in S$ such that $(s, t) in R$ for some $t$.][集合 $S$ 与 $T$ 上的关系 $R$ 的定义域写作 $"dom"(R)$，它由所有这样的 $s in S$ 构成：存在某个 $t$ 使得 $(s, t) in R$。]

#bi[The codomain or range of $R$, written $"range"(R)$, is the set of elements $t in T$ such that $(s, t) in R$ for some $s$. #h(1fr) □][$R$ 的陪域或值域写作 $"range"(R)$，它由所有这样的 $t in T$ 构成：存在某个 $s$ 使得 $(s, t) in R$。#h(1fr) □]

#thm("Definition", "定义", "2.1.8", "", "")

#bi[A relation $R$ on sets $S$ and $T$ is called a partial function from $S$ to $T$ if, whenever $(s, t_1) in R$ and $(s, t_2) in R$, we have $t_1 = t_2$.][若每当 $(s, t_1) in R$ 且 $(s, t_2) in R$ 时都有 $t_1 = t_2$，则称集合 $S$ 与 $T$ 上的关系 $R$ 为从 $S$ 到 $T$ 的偏函数。]

#bi[If, in addition, $"dom"(R) = S$, then $R$ is called a total function (or just function) from $S$ to $T$. #h(1fr) □][此外，若 $"dom"(R) = S$，则称 $R$ 为从 $S$ 到 $T$ 的全函数（或简称为函数）。#h(1fr) □]

#thm("Definition", "定义", "2.1.9", "", "")

#bi[A partial function $R$ from $S$ to $T$ is said to be defined on an argument $s in S$ if $s in "dom"(R)$, and undefined otherwise.][设 $R$ 是从 $S$ 到 $T$ 的偏函数。若 $s in "dom"(R)$，则称 $R$ 在参数 $s in S$ 上有定义，否则称在该参数上无定义。]

#bi[We write $f(x) arrow.t$, or $f(x) = arrow.t$, to mean “$f$ is undefined on $x$,” and $f(x) arrow.b$ to mean “$f$ is defined on $x$.”][我们写 $f(x) arrow.t$（或 $f(x) = arrow.t$）表示「$f$ 在 $x$ 上无定义」，写 $f(x) arrow.b$ 表示「$f$ 在 $x$ 上有定义」。]

#p2[In some of the implementation chapters, we will also need to define functions that may fail on some inputs (see, e.g., Figure 22-2).][在某些实现章节中，我们还需要定义可能对某些输入失败的函数（例如见图 22-2）。]

#bi[It is important to distinguish failure (which is a legitimate, observable result) from divergence; a function that may fail can be either partial (i.e., it may also diverge) or total (it must always return a result or explicitly fail)—indeed, we will often be interested in proving totality.][重要的是把失败（它是一种合法的、可观察的结果）与发散区分开；可能失败的函数既可以是偏函数（即它也可能发散），也可以是全函数（它必须总是返回一个结果或显式失败）——事实上，我们常常关心证明其全性。]

#bi[We write $f(x) = "fail"$ when $f$ returns a failure result on the input $x$.][当 $f$ 在输入 $x$ 上返回失败结果时，我们写 $f(x) = "fail"$。]

#bi[Formally, a function from $S$ to $T$ that may also fail is actually a function from $S$ to $T union {"fail"}$, where we assume that $"fail"$ does not belong to $T$. #h(1fr) □][形式地说，从 $S$ 到 $T$ 且可能失败的函数，实际上是从 $S$ 到 $T union {"fail"}$ 的函数，其中假定 $"fail"$ 不属于 $T$。#h(1fr) □]

#thm("Definition", "定义", "2.1.10", "", "")

#bi[Suppose $R$ is a binary relation on a set $S$ and $P$ is a predicate on $S$.][设 $R$ 是集合 $S$ 上的二元关系，$P$ 是 $S$ 上的谓词。]

#bi[We say that $P$ is preserved by $R$ if whenever we have $s med R med s'$ and $P(s)$, we also have $P(s')$. #h(1fr) □][若每当有 $s med R med s'$ 且 $P(s)$ 时也有 $P(s')$，则称 $P$ 被 $R$ 保持。#h(1fr) □]

#sec("2.2", [Ordered Sets], [有序集])

#thm("Definition", "定义", "2.2.1", "", "")

#bi[A binary relation $R$ on a set $S$ is reflexive if $R$ relates every element of $S$ to itself—that is, $s med R med s$ (or $(s, s) in R$) for all $s in S$.][若 $R$ 把 $S$ 的每个元素与自身关联起来，即对所有 $s in S$ 都有 $s med R med s$（或 $(s, s) in R$），则称集合 $S$ 上的二元关系 $R$ 是自反的。]

#bi[$R$ is symmetric if $s med R med t$ implies $t med R med s$, for all $s$ and $t$ in $S$.][若对 $S$ 中所有 $s$ 与 $t$，$s med R med t$ 蕴涵 $t med R med s$，则称 $R$ 是对称的。]

#bi[$R$ is transitive if $s med R med t$ and $t med R med u$ together imply $s med R med u$.][若 $s med R med t$ 与 $t med R med u$ 一起蕴涵 $s med R med u$，则称 $R$ 是传递的。]

#bi[$R$ is antisymmetric if $s med R med t$ and $t med R med s$ together imply that $s = t$. #h(1fr) □][若 $s med R med t$ 与 $t med R med s$ 一起蕴涵 $s = t$，则称 $R$ 是反对称的。#h(1fr) □]

#thm("Definition", "定义", "2.2.2", "", "")

#bi[A reflexive and transitive relation $R$ on a set $S$ is called a preorder on $S$.][集合 $S$ 上自反且传递的关系 $R$ 称为 $S$ 上的预序。]

#bi[(When we speak of “a preordered set $S$,” we always have in mind some particular preorder $R$ on $S$.)][（当我们说「预序集 $S$」时，心中总想着 $S$ 上某个特定的预序 $R$。）]

#bi[Preorders are usually written using symbols like $<=$ or $subset.eq.sq$.][预序通常用 $<=$ 或 $subset.eq.sq$ 之类的符号书写。]

#bi[We write $s < t$ (“$s$ is strictly less than $t$”) to mean $s <= t and s != t$.][我们写 $s < t$（「$s$ 严格小于 $t$」）来表示 $s <= t and s != t$。]

#p2[A preorder (on a set $S$) that is also antisymmetric is called a partial order on $S$.][（集合 $S$ 上的）预序若还是反对称的，则称为 $S$ 上的偏序。]

#bi[A partial order $<=$ is called a total order if it also has the property that, for each $s$ and $t$ in $S$, either $s <= t$ or $t <= s$. #h(1fr) □][若偏序 $<=$ 还具有如下性质——对 $S$ 中每个 $s$ 与 $t$，要么 $s <= t$，要么 $t <= s$——则称它为全序。#h(1fr) □]

#thm("Definition", "定义", "2.2.3", "", "")

#bi[Suppose that $<=$ is a partial order on a set $S$ and $s$ and $t$ are elements of $S$.][设 $<=$ 是集合 $S$ 上的偏序，$s$ 与 $t$ 是 $S$ 的元素。]

#bi[An element $j in S$ is said to be a join (or least upper bound) of $s$ and $t$ if 1. $s <= j$ and $t <= j$, and 2. for any element $k in S$ with $s <= k$ and $t <= k$, we have $j <= k$.][若（1）$s <= j$ 且 $t <= j$；（2）对任意满足 $s <= k$ 且 $t <= k$ 的元素 $k in S$，都有 $j <= k$，则称元素 $j in S$ 是 $s$ 与 $t$ 的并（或最小上界）。]

#bi[Similarly, an element $m in S$ is said to be a meet (or greatest lower bound) of $s$ and $t$ if 1. $m <= s$ and $m <= t$, and 2. for any element $n in S$ with $n <= s$ and $n <= t$, we have $n <= m$. #h(1fr) □][类似地，若（1）$m <= s$ 且 $m <= t$；（2）对任意满足 $n <= s$ 且 $n <= t$ 的元素 $n in S$，都有 $n <= m$，则称元素 $m in S$ 是 $s$ 与 $t$ 的交（或最大下界）。#h(1fr) □]

#thm("Definition", "定义", "2.2.4", "", "")

#bi[A reflexive, transitive, and symmetric relation on a set $S$ is called an equivalence on $S$. #h(1fr) □][集合 $S$ 上自反、传递且对称的关系称为 $S$ 上的等价关系。#h(1fr) □]

#thm("Definition", "定义", "2.2.5", "", "")

#bi[Suppose $R$ is a binary relation on a set $S$.][设 $R$ 是集合 $S$ 上的二元关系。]

#bi[The reflexive closure of $R$ is the smallest reflexive relation $R'$ that contains $R$.][$R$ 的自反闭包是包含 $R$ 的最小自反关系 $R'$。]

#bi[(“Smallest” in the sense that if $R''$ is some other reflexive relation that contains all the pairs in $R$, then we have $R' subset.eq R''$.)][（「最小」是指：若 $R''$ 是另一个包含 $R$ 中所有对的自反关系，则 $R' subset.eq R''$。）]

#bi[Similarly, the transitive closure of $R$ is the smallest transitive relation $R'$ that contains $R$.][类似地，$R$ 的传递闭包是包含 $R$ 的最小传递关系 $R'$。]

#bi[The transitive closure of $R$ is often written $R^+$.][$R$ 的传递闭包常写作 $R^+$。]

#bi[The reflexive and transitive closure of $R$ is the smallest reflexive and transitive relation that contains $R$.][$R$ 的自反传递闭包是包含 $R$ 的最小自反且传递的关系。]

#bi[It is often written $R^*$. #h(1fr) □][它常写作 $R^*$。#h(1fr) □]

#thm("Exercise", "练习", "2.2.6", [« « 3], [« « 3])

#bi[Suppose we are given a relation $R$ on a set $S$.][设给定集合 $S$ 上的关系 $R$。]

#bi[Define the relation $R'$ as follows:][如下定义关系 $R'$：]

$ R' = R union {(s, s) | s in S}. $

#bi[That is, $R'$ contains all the pairs in $R$ plus all pairs of the form $(s, s)$.][也就是说，$R'$ 包含 $R$ 中的所有对，再加上所有形如 $(s, s)$ 的对。]

#bi[Show that $R'$ is the reflexive closure of $R$. #h(1fr) □][证明 $R'$ 是 $R$ 的自反闭包。#h(1fr) □]

#thm("Exercise", "练习", "2.2.7", [« «, 3], [« «, 3])

#bi[Here is a more constructive definition of the transitive closure of a relation $R$.][下面给出关系 $R$ 的传递闭包的一个更具构造性的定义。]

#bi[First, we define the following sequence of sets of pairs:][首先，我们定义如下一系列对的集合：]

$ R_0 &= R \
  R_(i+1) &= R_i union {(s, u) | "for some" t, (s, t) in R_i "and" (t, u) in R_i} $

#bi[That is, we construct each $R_(i+1)$ by adding to $R_i$ all the pairs that can be obtained by “one step of transitivity” from pairs already in $R_i$.][也就是说，我们把所有能由 $R_i$ 中已有的对经「一步传递」得到的对加入 $R_i$，从而构造出每个 $R_(i+1)$。]

#bi[Finally, define the relation $R^+$ as the union of all the $R_i$:][最后，把关系 $R^+$ 定义为所有 $R_i$ 的并：]

$ R^+ = union.big_i R_i $

#bi[Show that this $R^+$ is really the transitive closure of $R$—i.e., that it satisfies the conditions given in Definition 2.2.5. #h(1fr) □][证明这个 $R^+$ 确实是 $R$ 的传递闭包，即它满足定义 2.2.5 中给出的条件。#h(1fr) □]

#thm("Exercise", "练习", "2.2.8", [« «, 3], [« «, 3])

#bi[Suppose $R$ is a binary relation on a set $S$ and $P$ is a predicate on $S$ that is preserved by $R$.][设 $R$ 是集合 $S$ 上的二元关系，$P$ 是 $S$ 上被 $R$ 保持的谓词。]

#bi[Show that $P$ is also preserved by $R^*$. #h(1fr) □][证明 $P$ 也被 $R^*$ 保持。#h(1fr) □]

#thm("Definition", "定义", "2.2.9", "", "")

#bi[Suppose we have a preorder $<=$ on a set $S$.][设集合 $S$ 上有一个预序 $<=$。]

#bi[A decreasing chain in $<=$ is a sequence $s_1, s_2, s_3, dots.h$ of elements of $S$ such that each member of the sequence is strictly less than its predecessor: $s_(i+1) < s_i$ for every $i$.][$<=$ 中的一条递减链，是 $S$ 的元素构成的一个序列 $s_1, s_2, s_3, dots.h$，其中序列的每个成员都严格小于它的前驱：对每个 $i$ 都有 $s_(i+1) < s_i$。]

#bi[(Chains can be either finite or infinite, but we are more interested in infinite ones, as in the next definition.) #h(1fr) □][（链可以是有限的，也可以是无限的，但我们更关心无限链，如下一定义所示。）#h(1fr) □]

#thm("Definition", "定义", "2.2.10", "", "")

#bi[Suppose we have a set $S$ with a preorder $<=$.][设集合 $S$ 带有一个预序 $<=$。]

#bi[We say that $<=$ is well founded if it contains no infinite decreasing chains.][若 $<=$ 中不含无限递减链，则称 $<=$ 是良基的。]

#bi[For example, the usual order on the natural numbers, with $0 < 1 < 2 < 3 < dots.h$ is well founded, but the same order on the integers, $dots.h < -3 < -2 < -1 < 0 < 1 < 2 < 3 < dots.h$ is not.][例如，自然数上的通常序 $0 < 1 < 2 < 3 < dots.h$ 是良基的，但整数上的同一序 $dots.h < -3 < -2 < -1 < 0 < 1 < 2 < 3 < dots.h$ 则不是。]

#bi[We sometimes omit mentioning $<=$ explicitly and simply speak of $S$ as a well-founded set. #h(1fr) □][我们有时省略对 $<=$ 的明确提及，而直接说 $S$ 是一个良基集合。#h(1fr) □]

#sec("2.3", [Sequences], [序列])

#thm("Definition", "定义", "2.3.1", "", "")

#bi[A sequence is written by listing its elements, separated by commas.][序列通过列出其元素来书写，元素之间用逗号分隔。]

#bi[We use comma as both the “cons” operation for adding an element to either end of a sequence and as the “append” operation on sequences.][我们把逗号既用作「cons」运算——把一个元素加到序列的任一端，也用作序列上的「append」运算。]

#bi[For example, if $a$ is the sequence $3, 2, 1$ and $b$ is the sequence $5, 6$, then $0, a$ denotes the sequence $0, 3, 2, 1$, while $a, 0$ denotes $3, 2, 1, 0$ and $b, a$ denotes $5, 6, 3, 2, 1$.][例如，若 $a$ 是序列 $3, 2, 1$，$b$ 是序列 $5, 6$，则 $0, a$ 表示序列 $0, 3, 2, 1$，而 $a, 0$ 表示 $3, 2, 1, 0$，$b, a$ 表示 $5, 6, 3, 2, 1$。]

#bi[(The use of comma for both “cons” and “append” operations leads to no confusion, as long as we do not need to talk about sequences of sequences.)][（只要不需要讨论「序列的序列」，把逗号同时用于「cons」与「append」两种运算就不会引起混淆。）]

#bi[The sequence of numbers from 1 to $n$ is abbreviated $1..n$ (with just two dots).][从 1 到 $n$ 的数字序列缩写为 $1..n$（只有两个点）。]

#bi[We write $|a|$ for the length of the sequence $a$.][我们用 $|a|$ 表示序列 $a$ 的长度。]

#bi[The empty sequence is written either as $bullet$ or as a blank.][空序列写作 $bullet$，或者留作空白。]

#bi[One sequence is said to be a permutation of another if it contains exactly the same elements, possibly in a different order. #h(1fr) □][若一个序列含有完全相同的元素（顺序可能不同），则称它是另一个序列的一个排列。#h(1fr) □]

#sec("2.4", [Induction], [归纳])

#bi[Proofs by induction are ubiquitous in the theory of programming languages, as in most of computer science.][归纳证明在程序设计语言理论中无处不在，正如在计算机科学的大多数领域一样。]

#bi[Many of these proofs are based on one of the following principles.][其中许多证明都基于下面这些原理之一。]

#thm("Axiom", "公理", "2.4.1", [Principle of ordinary induction on natural numbers], [自然数上的普通归纳原理])

#bi[Suppose that $P$ is a predicate on the natural numbers. Then:][设 $P$ 是自然数上的一个谓词。那么：]

#bi[If $P(0)$ \
and, for all $i$, $P(i)$ implies $P(i + 1)$, \
then $P(n)$ holds for all $n$. #h(1fr) □][若 $P(0)$，\
且对任意 $i$，$P(i)$ 蕴涵 $P(i + 1)$，\
则对任意 $n$，$P(n)$ 成立。#h(1fr) □]

#thm("Axiom", "公理", "2.4.2", [Principle of complete induction on natural numbers], [自然数上的完全归纳原理])

#bi[Suppose that $P$ is a predicate on the natural numbers. Then:][设 $P$ 是自然数上的一个谓词。那么：]

#bi[If, for each natural number $n$, \
given $P(i)$ for all $i < n$ \
we can show $P(n)$, \
then $P(n)$ holds for all $n$. #h(1fr) □][若对每个自然数 $n$，\
在给定对所有 $i < n$ 的 $P(i)$ 的情况下\
能证明 $P(n)$，\
则对任意 $n$，$P(n)$ 成立。#h(1fr) □]

#thm("Definition", "定义", "2.4.3", "", "")

#bi[The lexicographic order (or “dictionary order”) on pairs of natural numbers is defined as follows: $(m, n) <= (m', n')$ iff either $m < m'$ or else $m = m'$ and $n <= n'$. #h(1fr) □][自然数对上的字典序（lexicographic order，或称「词典序」）定义如下：$(m, n) <= (m', n')$ 当且仅当 $m < m'$，或者 $m = m'$ 且 $n <= n'$。#h(1fr) □]

#thm("Axiom", "公理", "2.4.4", [Principle of lexicographic induction], [字典序归纳原理])

#bi[Suppose that $P$ is a predicate on pairs of natural numbers.][设 $P$ 是自然数对上的一个谓词。]

#bi[If, for each pair $(m, n)$ of natural numbers, \
given $P(m', n')$ for all $(m', n') < (m, n)$ \
we can show $P(m, n)$, \
then $P(m, n)$ holds for all $m, n$. #h(1fr) □][若对每个自然数对 $(m, n)$，\
在给定对所有 $(m', n') < (m, n)$ 的 $P(m', n')$ 的情况下\
能证明 $P(m, n)$，\
则对所有 $m, n$，$P(m, n)$ 成立。#h(1fr) □]

#p2[The lexicograpic induction principle is the basis for proofs by nested induction, where some case of an inductive proof proceeds “by an inner induction.”][字典序归纳原理是嵌套归纳证明的基础：在这种证明中，某个情形会「通过内层归纳」来论证。]

#bi[It can be generalized to lexicographic induction on triples of numbers, 4-tuples, etc.][它可以推广到对数的三元组、四元组等的字典序归纳。]

#bi[(Induction on pairs is fairly common; on triples it is occasionally useful; beyond triples it is rare.)][（对二元组的归纳相当常见；对三元组偶尔有用；超过三元组就很少见了。）]

#p2[Theorem 3.3.4 in Chapter 3 will introduce yet another format for proofs by induction, called structural induction, that is particularly useful for proofs about tree structures such as terms or typing derivations.][第 3 章中的定理 3.3.4 将引入另一种归纳证明的形式，称为结构归纳，它对关于项或定型推导这类树结构的证明特别有用。]

#bi[The mathematical foundations of inductive reasoning will be considered in more detail in Chapter 21, where we will see that all these specific induction principles are instances of a single deeper idea.][归纳推理的数学基础将在第 21 章更详细地讨论，届时我们会看到，所有这些具体的归纳原理都是同一个更深刻思想的实例。]

#sec("2.5", [Background Reading], [背景阅读])

#bi[If the material summarized in this chapter is unfamiliar, you may want to start with some background reading.][如果本章概述的材料对你来说比较陌生，不妨先读一些背景材料。]

#bi[There are many sources for this, but Winskel’s book (1993) is a particularly good choice for intuitions about induction.][这方面的资料很多，但 Winskel 的书（1993）对于建立关于归纳的直观来说是特别好的选择。]

#bi[The beginning of Davey and Priestley (1990) has an excellent review of ordered sets.][Davey 与 Priestley（1990）的开头部分对有序集有极好的综述。]

#bi[Halmos (1987) is a good introduction to basic set theory.][Halmos（1987）是基础集合论的良好入门读物。]

#epigraph[A proof is a repeatable experiment in persuasion. — Jim Horning][证明是一种可重复的说服实验。—— Jim Horning]
