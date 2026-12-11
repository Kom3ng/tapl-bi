#import "../template.typ": *

#chapter("12", [Normalization], [规范化])

#p2[In this chapter, we consider another fundamental theoretical property of the pure simply typed lambda-calculus: the fact that the evaluation of a well-typed program is guaranteed to halt in a finite number of steps—i.e., every well-typed term is normalizable.][本章我们考察纯简单类型 lambda 演算的另一个基本理论性质：良类型程序的求值保证在有限步内停机——也就是说，每个良类型项都是可规范化的。]

#p2[Unlike the type-safety properties we have considered so far, the normalization property does not extend to full-blown programming languages, because these languages nearly always extend the simply typed lambda-calculus with constructs such as general recursion (§11.11) or recursive types (Chapter 20) that can be used to write nonterminating programs.][与迄今考虑的类型安全性质不同，规范化性质不能推广到完整的程序设计语言，因为这些语言几乎总是在简单类型 lambda 演算上增添诸如一般递归（§11.11）或递归类型（第 20 章）之类的构造，而用它们可以写出不停机的程序。]

#p2[However, the issue of normalization will reappear at the level of types when we discuss the metatheory of System Fω in §30-3: in this system, the language of types effectively contains a copy of the simply typed lambda-calculus, and the termination of the typechecking algorithm will hinge on the fact that a “normalization” operation on type expressions is guaranteed to terminate.][不过，当我们讨论 §30-3 中 System Fω 的元理论时，规范化问题会在类型层面重新出现：在这个系统中，类型语言实际上包含简单类型 lambda 演算的一个副本，而类型检查算法的终止性将取决于这样的事实：类型表达式上的「规范化」操作保证终止。]

#p2[Another reason for studying normalization proofs is that they are some of the most beautiful—and mind-blowing—mathematics to be found in the type theory literature, often (as here) involving the fundamental proof technique of logical relations.][研究规范化证明的另一个理由是，它们是类型论文献中最优美——也最令人大开眼界——的数学之一，而且往往（如本章）涉及逻辑关系这一基本证明技术。]

#bi[Some readers may prefer to skip this chapter on a first reading; doing so will not cause any problems in later chapters. (A full table of chapter dependencies appears on page xvi.)][有些读者可能愿意在初读时跳过本章；这样做不会给后面的章节带来任何问题。（完整的章节依赖表见第 xvi 页。）]

#sec("12.1", [Normalization for Simple Types], [简单类型的规范化])

#p2[The calculus we shall consider here is the simply typed lambda-calculus over a single base type $A$.][我们这里要考察的演算，是建立在单一基本类型 $A$ 之上的简单类型 lambda 演算。]

#bi[Normalization for this calculus is not entirely trivial to prove, since each reduction of a term can duplicate redexes in subterms.][为这个演算证明规范化并非完全平凡，因为对项的一次归约可能复制子项中的 redex。]

#bi[#text(weight: "bold")[Exercise 12.1.1 [«]]: Where do we fail if we attempt to prove normalization by a straightforward induction on the size of a well-typed term? #h(1fr) □][#text(weight: "bold")[练习 12.1.1 [«]]：若试图通过对良类型项的大小作直接归纳来证明规范化，我们会在哪里失败？#h(1fr) □]

#p2[The key issue here (as in many proofs by induction) is finding a strong enough induction hypothesis.][这里的关键问题（与许多归纳证明一样）在于找到足够强的归纳假设。]

#bi[To this end, we begin by defining, for each type $T$, a set $R_T$ of closed terms of type $T$.][为此，我们先对每个类型 $T$ 定义一个由类型 $T$ 的闭项组成的集合 $R_T$。]

#bi[We regard these sets as predicates and write $R_T(t)$ for $t in R_T$.][我们把这些集合看作谓词，并用 $R_T(t)$ 表示 $t in R_T$。]

#thm("Definition", "定义", "12.1.2", "", "")

#bi[• $R_A(t)$ iff $t$ halts.][• $R_A(t)$ 当且仅当 $t$ 停机。]

#bi[• $R_(T_1 -> T_2)(t)$ iff $t$ halts and, whenever $R_(T_1)(s)$, we have $R_(T_2)(t s)$. #h(1fr) □][• $R_(T_1 -> T_2)(t)$ 当且仅当 $t$ 停机，并且只要 $R_(T_1)(s)$，就有 $R_(T_2)(t s)$。#h(1fr) □]

#p2[This definition gives us the strengthened induction hypothesis that we need.][这个定义给出了我们所需的强化归纳假设。]

#bi[Our primary goal is to show that all programs—i.e., all closed terms of base type—halt.][我们的首要目标是证明所有程序——即所有基本类型的闭项——都停机。]

#bi[But closed terms of base type can contain subterms of functional type, so we need to know something about these as well.][但基本类型的闭项可以包含函数类型的子项，所以我们也需要对这些子项有所了解。]

#bi[Moreover, it is not enough to know that these subterms halt, because the application of a normalized function to a normalized argument involves a substitution, which may enable more evaluation steps.][此外，只知道这些子项停机还不够，因为把一个已规范化的函数应用于一个已规范化的参数会涉及一次替换，这可能使更多的求值步骤成为可能。]

#bi[So we need a stronger condition for terms of functional type: not only should they halt themselves, but, when applied to halting arguments, they should yield halting results.][因此，对函数类型的项我们需要更强的条件：它们不仅要自身停机，而且在应用于停机的参数时，还应给出停机的结果。]

#p2[The form of Definition 12.1.2 is characteristic of the logical relations proof technique.][定义 12.1.2 的形式是逻辑关系证明技术的典型形式。]

#bi[(Since we are just dealing with unary relations here, we should more properly say logical predicates.)][（由于这里处理的只是一元关系，更准确地说应称为逻辑谓词。）]

#bi[If we want to prove some property $P$ of all closed terms of type $A$, we proceed by proving, by induction on types, that all terms of type $A$ possess property $P$, all terms of type $A -> A$ preserve property $P$, all terms of type $(A -> A) -> (A -> A)$ preserve the property of preserving property $P$, and so on.][若想证明类型 $A$ 的所有闭项都具有某性质 $P$，我们就通过对类型作归纳来证明：类型 $A$ 的所有项都具有性质 $P$，类型 $A -> A$ 的所有项都保持性质 $P$，类型 $(A -> A) -> (A -> A)$ 的所有项都保持「保持性质 $P$」这一性质，依此类推。]

#bi[We do this by defining a family of predicates, indexed by types.][我们通过定义一族以类型为下标的谓词来做到这一点。]

#bi[For the base type $A$, the predicate is just $P$.][对基本类型 $A$，该谓词就是 $P$。]

#bi[For functional types, it says that the function should map values satisfying the predicate at the input type to values satisfying the predicate at the output type.][对函数类型，它说的是：函数应把满足输入类型上谓词的值映射为满足输出类型上谓词的值。]

#p2[We use this definition to carry out the proof of normalization in two steps.][我们用这个定义分两步完成规范化的证明。]

#bi[First, we observe that every element of every set $R_T$ is normalizable.][第一步，我们注意到每个集合 $R_T$ 的每个元素都是可规范化的。]

#bi[Then we show that every well-typed term of type $T$ is an element of $R_T$.][第二步，我们证明每个类型为 $T$ 的良类型项都是 $R_T$ 的元素。]

#bi[The first step is immediate from the definition of $R_T$:][第一步直接由 $R_T$ 的定义可得：]

#thm("Lemma", "引理", "12.1.3", "", "")

#bi[If $R_T(t)$, then $t$ halts. #h(1fr) □][若 $R_T(t)$，则 $t$ 停机。#h(1fr) □]

#p2[The second step is broken into two lemmas.][第二步分成两个引理。]

#bi[First, we remark that membership in $R_T$ is invariant under evaluation.][首先我们指出，$R_T$ 中的成员关系在求值下保持不变。]

#thm("Lemma", "引理", "12.1.4", "", "")

#bi[If $t : T$ and $t -> t'$, then $R_T(t)$ iff $R_T(t')$. #h(1fr) □][若 $t : T$ 且 $t -> t'$，则 $R_T(t)$ 当且仅当 $R_T(t')$。#h(1fr) □]

#bi[*Proof:* By induction on the structure of the type $T$.][*证明：*对类型 $T$ 的结构作归纳。]

#bi[Note, first, that it is clear that $t$ halts iff $t'$ does.][首先注意，显然 $t$ 停机当且仅当 $t'$ 停机。]

#bi[If $T = A$, there is nothing more to show.][若 $T = A$，则无须再证。]

#bi[Suppose, on the other hand, that $T = T_1 -> T_2$ for some $T_1$ and $T_2$.][另一方面，设 $T = T_1 -> T_2$，其中 $T_1$ 与 $T_2$ 为某两个类型。]

#bi[For the “only if” direction ($arrow.r.double$) suppose that $R_T(t)$ and that $R_(T_1)(s)$ for some arbitrary $s : T_1$.][对「仅当」方向（$arrow.r.double$），设 $R_T(t)$，并设对某个任意的 $s : T_1$ 有 $R_(T_1)(s)$。]

#bi[By definition we have $R_(T_2)(t s)$.][按定义我们有 $R_(T_2)(t s)$。]

#bi[But $t s -> t' s$, from which the induction hypothesis for type $T_2$ gives us $R_(T_2)(t' s)$.][但 $t s -> t' s$，由此对类型 $T_2$ 的归纳假设给出 $R_(T_2)(t' s)$。]

#bi[Since this holds for an arbitrary $s$, the definition of $R_T$ gives us $R_T(t')$.][由于这对任意的 $s$ 都成立，$R_T$ 的定义给出 $R_T(t')$。]

#bi[The argument for the “if” direction ($arrow.l.double$) is analogous. #h(1fr) □][对「若」方向（$arrow.l.double$）的论证是类似的。#h(1fr) □]

#p2[Next, we want to show that every term of type $T$ belongs to $R_T$.][接下来我们要证明，每个类型为 $T$ 的项都属于 $R_T$。]

#bi[Here, the induction will be on typing derivations (it would be surprising to see a proof about well-typed terms that did not somewhere involve induction on typing derivations!).][这里将通过对定型推导作归纳（若一个关于良类型项的证明在某处竟然没有用到对定型推导的归纳，那倒是怪事！）。]

#bi[The only technical difficulty here is in dealing with the $lambda$-abstraction case.][这里唯一的技术困难在于处理 $lambda$ 抽象的情形。]

#bi[Since we are arguing by induction, the demonstration that a term $lambda x : T_1 . t_2$ belongs to $R_(T_1 -> T_2)$ should involve applying the induction hypothesis to show that $t_2$ belongs to $R_(T_2)$.][由于我们是在作归纳论证，要证明项 $lambda x : T_1 . t_2$ 属于 $R_(T_1 -> T_2)$，就应当应用归纳假设去证明 $t_2$ 属于 $R_(T_2)$。]

#bi[But $R_(T_2)$ is defined to be a set of closed terms, while $t_2$ may contain $x$ free, so this does not make sense.][但 $R_(T_2)$ 被定义为一个由闭项组成的集合，而 $t_2$ 可能自由地含有 $x$，所以这说不通。]

#p2[This problem is resolved by using a standard trick to suitably generalize the induction hypothesis: instead of proving a statement involving a closed term, we generalize it to cover all closed instances of an open term $t$.][这个问题可以通过一个标准的技巧来化解：适当地推广归纳假设——不是去证明一个涉及闭项的陈述，而是把它推广到覆盖开项 $t$ 的所有闭实例。]

#thm("Lemma", "引理", "12.1.5", "", "")

#bi[If $x_1 : T_1, ..., x_n : T_n tack t : T$ and $v_1, ..., v_n$ are closed values of types $T_1, ..., T_n$ with $R_(T_i)(v_i)$ for each $i$, then $R_T([x_1 |-> v_1] ... [x_n |-> v_n] t)$. #h(1fr) □][若 $x_1 : T_1, ..., x_n : T_n tack t : T$，且 $v_1, ..., v_n$ 是类型 $T_1, ..., T_n$ 的闭值，并且对每个 $i$ 都有 $R_(T_i)(v_i)$，则 $R_T([x_1 |-> v_1] ... [x_n |-> v_n] t)$。#h(1fr) □]

#bi[*Proof:* By induction on a derivation of $x_1 : T_1, ..., x_n : T_n tack t : T$. (The most interesting case is the one for abstraction.)][*证明：*对 $x_1 : T_1, ..., x_n : T_n tack t : T$ 的推导作归纳。（最有趣的情形是抽象那一条。）]

#bi[*Case* $"T-Var"$: $t = x_i$, $T = T_i$. Immediate.][*情形* $"T-Var"$：$t = x_i$，$T = T_i$。直接可得。]

#bi[*Case* $"T-Abs"$:][*情形* $"T-Abs"$：]

#rule-box(
  premises: (),
  conclusion: (
    ([$t = lambda x : S_1 . s_2$],),
    ([$x_1 : T_1, ..., x_n : T_n, x : S_1 tack s_2 : S_2$],),
    ([$T = S_1 -> S_2$],),
  ),
)

#bi[Obviously, $[x_1 |-> v_1] ... [x_n |-> v_n] t$ evaluates to a value, since it is a value already.][显然，$[x_1 |-> v_1] ... [x_n |-> v_n] t$ 求值得到一个值，因为它本身已经是值。]

#bi[What remains to show is that $R_(S_2)(([x_1 |-> v_1] ... [x_n |-> v_n] t) s)$ for any $s : S_1$ such that $R_(S_1)(s)$.][剩下要证的是：对任意满足 $R_(S_1)(s)$ 的 $s : S_1$，都有 $R_(S_2)(([x_1 |-> v_1] ... [x_n |-> v_n] t) s)$。]

#bi[So suppose $s$ is such a term.][于是设 $s$ 是这样的项。]

#bi[By Lemma 12.1.3, we have $s ->^* v$ for some $v$.][由引理 12.1.3，存在某个 $v$ 使得 $s ->^* v$。]

#bi[By Lemma 12.1.4, $R_(S_1)(v)$.][由引理 12.1.4，$R_(S_1)(v)$。]

#bi[Now, by the induction hypothesis, $R_(S_2)([x_1 |-> v_1] ... [x_n |-> v_n] [x |-> v] s_2)$. But][现在由归纳假设，$R_(S_2)([x_1 |-> v_1] ... [x_n |-> v_n] [x |-> v] s_2)$。但]

#rule-box(
  premises: (),
  conclusion: (
    ([$(lambda x : S_1 . [x_1 |-> v_1] ... [x_n |-> v_n] s_2) s ->^* [x_1 |-> v_1] ... [x_n |-> v_n] [x |-> v] s_2,$],),
  ),
)

#bi[from which Lemma 12.1.4 gives us $R_(S_2)((lambda x : S_1 . [x_1 |-> v_1] ... [x_n |-> v_n] s_2) s)$, that is, $R_(S_2)(([x_1 |-> v_1] ... [x_n |-> v_n] (lambda x : S_1 . s_2)) s)$.][由此引理 12.1.4 给出 $R_(S_2)((lambda x : S_1 . [x_1 |-> v_1] ... [x_n |-> v_n] s_2) s)$，也就是说，$R_(S_2)(([x_1 |-> v_1] ... [x_n |-> v_n] (lambda x : S_1 . s_2)) s)$。]

#bi[Since $s$ was chosen arbitrarily, the definition of $R_(S_1 -> S_2)$ gives us $R_(S_1 -> S_2)([x_1 |-> v_1] ... [x_n |-> v_n] (lambda x : S_1 . s_2))$.][由于 $s$ 是任意选取的，$R_(S_1 -> S_2)$ 的定义给出 $R_(S_1 -> S_2)([x_1 |-> v_1] ... [x_n |-> v_n] (lambda x : S_1 . s_2))$。]

#bi[*Case* $"T-App"$:][*情形* $"T-App"$：]

#rule-box(
  premises: (),
  conclusion: (
    ([$t = t_1 t_2$],),
    ([$x_1 : T_1, ..., x_n : T_n tack t_1 : T_(11) -> T_(12)$],),
    ([$x_1 : T_1, ..., x_n : T_n tack t_2 : T_(11)$],),
    ([$T = T_(12)$],),
  ),
)

#bi[The induction hypothesis gives us $R_(T_(11) -> T_(12))([x_1 |-> v_1] ... [x_n |-> v_n] t_1)$ and $R_(T_(11))([x_1 |-> v_1] ... [x_n |-> v_n] t_2)$.][归纳假设给出 $R_(T_(11) -> T_(12))([x_1 |-> v_1] ... [x_n |-> v_n] t_1)$ 与 $R_(T_(11))([x_1 |-> v_1] ... [x_n |-> v_n] t_2)$。]

#bi[By the definition of $R_(T_(11) -> T_(12))$, $R_(T_(12))(([x_1 |-> v_1] ... [x_n |-> v_n] t_1) ([x_1 |-> v_1] ... [x_n |-> v_n] t_2))$, i.e., $R_(T_(12))([x_1 |-> v_1] ... [x_n |-> v_n] (t_1 t_2))$. #h(1fr) □][按 $R_(T_(11) -> T_(12))$ 的定义，$R_(T_(12))(([x_1 |-> v_1] ... [x_n |-> v_n] t_1) ([x_1 |-> v_1] ... [x_n |-> v_n] t_2))$，即 $R_(T_(12))([x_1 |-> v_1] ... [x_n |-> v_n] (t_1 t_2))$。#h(1fr) □]

#p2[We now obtain the normalization property as a corollary, simply by taking the term $t$ to be closed in Lemma 12.1.5 and then recalling that all the elements of $R_T$ are normalizing, for every $T$.][现在，只需在引理 12.1.5 中取项 $t$ 为闭项，再回忆对每个 $T$ 而言 $R_T$ 的所有元素都是可规范化的，我们就以推论的形式得到了规范化性质。]

#thm("Theorem", "定理", "12.1.6", [Normalization], [规范化])

#bi[If $tack t : T$, then $t$ is normalizable. #h(1fr) □][若 $tack t : T$，则 $t$ 是可规范化的。#h(1fr) □]

#bi[*Proof:* $R_T(t)$ by Lemma 12.1.5; $t$ is therefore normalizable by Lemma 12.1.3. #h(1fr) □][*证明：*由引理 12.1.5 得 $R_T(t)$；因此由引理 12.1.3，$t$ 是可规范化的。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 12.1.7 [Recommended, « « «]]: Extend the proof technique from this chapter to show that the simply typed lambda-calculus remains normalizing when extended with booleans (Figure 3-1) and products (Figure 11-5). #h(1fr) □][#text(weight: "bold")[练习 12.1.7［推荐，« « «］]：请把本章的证明技术推广开来，证明简单类型 lambda 演算在增添布尔值（图 3-1）与积（图 11-5）之后仍具有规范化性质。#h(1fr) □]

#sec("12.2", [Notes], [注记])

#p2[Normalization properties are most commonly formulated in the theoretical literature as strong normalization for calculi with full (non-deterministic) beta-reduction.][在理论文献中，规范化性质最常见的表述形式是：带完全（非确定性）β-归约的演算具有强规范化性质。]

#bi[The standard proof method was invented by Tait (1967), generalized to System F (cf. Chapter 23) by Girard (1972, 1989), and later simplified by Tait (1975).][标准的证明方法由 Tait（1967）发明，由 Girard（1972, 1989）推广到 System F（参见第 23 章），后来又由 Tait（1975）简化。]

#bi[The presentation used here is an adaptation of Tait's method to the call-by-value setting, due to Martin Hofmann (private communication).][本书采用的表述是 Martin Hofmann（私人通信）把 Tait 方法改造成适用于传值调用情形的版本。]

#bi[The classical references on the logical relations proof technique are Howard (1973), Tait (1967), Friedman (1975), Plotkin (1973, 1980), and Statman (1982, 1985a, 1985b).][关于逻辑关系证明技术的经典文献有 Howard（1973）、Tait（1967）、Friedman（1975）、Plotkin（1973, 1980）与 Statman（1982, 1985a, 1985b）。]

#bi[It is also discussed in many texts on semantics, for example those by Mitchell (1996) and Gunter (1992).][许多语义学教科书也讨论了它，例如 Mitchell（1996）与 Gunter（1992）的著作。]

#p2[Tait's strong normalization proof corresponds exactly to an algorithm for evaluating simply typed terms, known as normalization by evaluation or type-directed partial evaluation (Berger, 1993; Danvy, 1998); also see Berger and Schwichtenberg (1991), Filinski (1999), Filinski (2001), Reynolds (1998a).][Tait 的强规范化证明恰好对应一个求值简单类型项的算法，称为基于求值的规范化（normalization by evaluation）或类型导向的部分求值（Berger, 1993; Danvy, 1998）；另见 Berger 与 Schwichtenberg（1991）、Filinski（1999）、Filinski（2001）、Reynolds（1998a）。]
