#import "../template.typ": *

#chapter("28", [Metatheory of Bounded Quantification], [有界量化的元理论])

#p2[In this chapter we develop subtyping and typechecking algorithms for $F_(<:)$.][本章我们为 $F_(<:)$ 发展子类型化算法与类型检查算法。]

#bi[We study both the kernel and the full variants of the system, which behave somewhat differently.][我们研究该系统的核心变体与完整变体，二者的行为有所不同。]

#bi[Some properties are enjoyed by both but harder to prove for the full variant, while others are lost outright in full $F_(<:)$—the price we pay for the extra expressiveness of this system.][有些性质为二者所共有，但对完整变体更难证明；另一些性质则在完整 $F_(<:)$ 中被彻底丧失——这就是该系统额外表达力所付出的代价。]

#p2[We first present a typechecking algorithm that works for both systems in §28.1 and §28.2.][我们首先在 §28.1 与 §28.2 给出一个对两个系统都适用的类型检查算法。]

#bi[Then we consider subtype checking, taking first the kernel system in §28.3 and then the full system in §28.4.][接着我们讨论子类型检查：先在 §28.3 处理核心系统，再在 §28.4 处理完整系统。]

#bi[§28.5 continues the discussion of subtyping in full $F_(<:)$, focusing on the surprising fact that the subtype relation is undecidable.][§28.5 继续讨论完整 $F_(<:)$ 中的子类型化，焦点是子类型关系不可判定这一出人意料的事实。]

#bi[§28.6 shows that the kernel system has joins and meets, while the full system does not.][§28.6 说明核心系统具有并与交，而完整系统没有。]

#bi[§28.7 touches on some issues raised by bounded existentials, and §28.8 considers the effects of adding a minimal Bot type.][§28.7 涉及有界存在类型引出的若干问题，§28.8 则考虑加入最小类型 Bot 所带来的影响。]

#sec("28.1", [Exposure], [暴露])

#p2[In the typechecking algorithm in §16.2 for the simply typed lambda-calculus with subtyping, the key idea was to calculate a minimal type for each term from the minimal types of its subterms.][在 §16.2 中为带子类型化的简单类型 lambda 演算给出的类型检查算法里，关键想法是由各子项的最小类型算出每个项的最小类型。]

#bi[We can use the same basic idea for $F_(<:)$, but we need to take into account one small complication arising from the presence of type variables in the system.][对 $F_(<:)$ 我们可以沿用同一基本想法，但必须考虑系统中出现类型变量所带来的一个小麻烦。]

#bi[Consider the term][考虑下面这个项：]

#rule-box(
  premises: (),
  conclusion: (([$f = lambda X <: "Nat" -> "Nat" . lambda y : X . y space 5$], [$f : forall X <: "Nat" -> "Nat" . X -> "Nat"$]),),
)

#p2[This term is clearly well typed, since the type of the variable $y$ in the application $y space 5$ can be promoted to $"Nat" -> "Nat"$ by $"T-Sub"$.][这个项显然是良类型的，因为应用 $y space 5$ 中变量 $y$ 的类型可以经 $"T-Sub"$ 提升为 $"Nat" -> "Nat"$。]

#bi[But the minimal type of $y$ is $X$, which is not an arrow type.][但 $y$ 的最小类型是 $X$，而它不是箭头类型。]

#p2[In order to find the minimal type of the whole application, we need to find the smallest arrow type that $y$ possesses—i.e., the minimal arrow type that is a supertype of the type variable $X$.][为了求出整个应用的最小类型，我们需要找出 $y$ 所具有的最小箭头类型——也就是作为类型变量 $X$ 的超类型的最小箭头类型。]

#bi[Not too surprisingly, we can find this type by promoting the minimal type of $y$ until it becomes something other than a type variable.][不出所料，只要不断提升 $y$ 的最小类型、直到它不再是类型变量，我们就能找到这个类型。]

#p2[Formally, we write $Gamma tack S arrow.t.double T$ (pronounced “$S$ exposes to $T$ under $Gamma$”) to mean “$T$ is the least nonvariable supertype of $S$.”][形式地，我们写作 $Gamma tack S arrow.t.double T$（读作「$S$ 在 $Gamma$ 下暴露为 $T$」），意思是「$T$ 是 $S$ 的最小非变量超类型」。]

#bi[Exposure is defined by repeated promotion of variables, as shown in Figure 28-1.][暴露由变量的反复提升来定义，如图 28-1 所示。]

#fig("assets/fig/fig_p440_0.png", [Figure 28-1: Exposure Algorithm for $F_(<:)$], [图 28-1：$F_(<:)$ 的暴露算法], 100)

#p2[It is easy to see that these rules define a total function.][容易看出，这些规则定义了一个全函数。]

#bi[Moreover, the result of exposing a type is always the least supertype that has some shape other than a variable.][此外，暴露一个类型所得的结果，总是具有某种非变量形状的最小超类型。]

#bi[For example, if $Gamma = X <: "Top", Y <: "Nat" -> "Nat", Z <: Y, W <: Z$, then:][例如，若 $Gamma = X <: "Top", Y <: "Nat" -> "Nat", Z <: Y, W <: Z$，则：]

#rule-box(
  premises: (),
  conclusion: (
    ([$Gamma tack "Top" arrow.t.double "Top"$], [$Gamma tack Y arrow.t.double "Nat" -> "Nat"$], [$Gamma tack W arrow.t.double "Nat" -> "Nat"$]),
    ([$Gamma tack X arrow.t.double "Top"$], [$Gamma tack Z arrow.t.double "Nat" -> "Nat"$]),
  ),
)

#bi[The essential properties of exposure can be summarized as follows.][暴露的本质性质可概括如下。]

#thm("Lemma", "引理", "28.1.1", [Exposure], [暴露])

#bi[Suppose $Gamma tack S arrow.t.double T$. Then:][设 $Gamma tack S arrow.t.double T$。那么：]

#bi[(1) $Gamma tack S <: T$. (2) If $Gamma tack S <: U$ and $U$ is not a variable, then $Gamma tack T <: U$. #h(1fr) □][（1）$Gamma tack S <: T$。（2）若 $Gamma tack S <: U$ 且 $U$ 不是变量，则 $Gamma tack T <: U$。#h(1fr) □]

#bi[*Proof:* Part (1) goes by induction on a derivation of $Gamma tack S arrow.t.double T$, part (2) by induction on a derivation of $Gamma tack S <: U$. #h(1fr) □][*证明：*第（1）部分对 $Gamma tack S arrow.t.double T$ 的推导作归纳，第（2）部分对 $Gamma tack S <: U$ 的推导作归纳。#h(1fr) □]

#sec("28.2", [Minimal Typing], [最小定型])

#p2[The algorithm for calculating minimal types is now built along the same lines as the one for the simply typed lambda-calculus with subtyping, with one additional twist: when we typecheck an application, we calculate the minimal type of the left-hand side and then expose this type to obtain an arrow type, as shown in Figure 28-2.][计算最小类型的算法，现在按照与带子类型化的简单类型 lambda 演算相同的思路构造，只多一个转折：检查一个应用的定型时，我们先算出其左侧的最小类型，再暴露这个类型以得到一个箭头类型，如图 28-2 所示。]

#bi[If the exposure of the left-hand side does not yield an arrow type, then rule $"TA-App"$ does not apply and the application is ill-typed.][若左侧的暴露得不到箭头类型，则规则 $"TA-App"$ 不适用，该应用就是不良类型的。]

#bi[Similarly, we typecheck a type application by exposing its left-hand side to obtain a quantified type.][类似地，检查类型应用的定型时，我们暴露其左侧以得到一个量化类型。]

#fig("assets/fig/fig_p441_0.png", [Figure 28-2: Algorithmic typing for $F_(<:)$; extends $lambda_(<:)$ (16-3)], [图 28-2：$F_(<:)$ 的算法化定型；扩展 $lambda_(<:)$（16-3）], 100)

#p2[The soundness and completeness of this algorithm with respect to the original typing rules are easy to show.][这个算法相对于原来的定型规则是可靠且完备的，这一点容易证明。]

#bi[We give the proof for kernel $F_(<:)$ (the argument for full $F_(<:)$ is similar; cf. Exercise 28.2.3).][我们给出核心 $F_(<:)$ 的证明（完整 $F_(<:)$ 的论证类似；参见练习 28.2.3）。]

#thm("Theorem", "定理", "28.2.1", [Minimal typing], [最小定型])

#bi[(1) If $Gamma tack_(triangle.t) t : T$, then $Gamma tack t : T$. (2) If $Gamma tack t : T$, then $Gamma tack_(triangle.t) t : M$ with $Gamma tack M <: T$. #h(1fr) □][（1）若 $Gamma tack_(triangle.t) t : T$，则 $Gamma tack t : T$。（2）若 $Gamma tack t : T$，则存在 $M$ 使得 $Gamma tack_(triangle.t) t : M$ 且 $Gamma tack M <: T$。#h(1fr) □]

#bi[*Proof:* Part (1) is a straightforward induction on algorithmic derivations, using part (1) of Lemma 28.1.1 for the application cases.][*证明：*第（1）部分是对算法化推导的直接归纳，应用情形使用引理 28.1.1 的第（1）部分。]

#bi[Part (2) goes by induction on a derivation of $Gamma tack t : T$, with a case analysis on the final rule used in the derivation.][第（2）部分对 $Gamma tack t : T$ 的推导作归纳，并对推导中最后使用的规则作情形分析。]

#bi[The most interesting cases are those for $"T-App"$ and $"T-TApp"$.][最有意思的情形是 $"T-App"$ 与 $"T-TApp"$。]

#bi[*Case* $"T-Var"$: $t = x$ with $x : T in Gamma$. By $"TA-Var"$, $Gamma tack_(triangle.t) x : T$. By $"S-Refl"$, $Gamma tack T <: T$.][*情形* $"T-Var"$：$t = x$，且 $x : T in Gamma$。由 $"TA-Var"$ 得 $Gamma tack_(triangle.t) x : T$；由 $"S-Refl"$ 得 $Gamma tack T <: T$。]

#bi[*Case* $"T-Abs"$: $t = lambda x : T_1 . t_2$, $Gamma, x : T_1 tack t_2 : T_2$, $T = T_1 -> T_2$. By the induction hypothesis, $Gamma, x : T_1 tack_(triangle.t) t_2 : M_2$ for some $M_2$ with $Gamma, x : T_1 tack M_2 <: T_2$—i.e., with $Gamma tack M_2 <: T_2$, since subtyping does not depend on term variable bindings in the context (Lemma 26.4.4). By $"TA-Abs"$, $Gamma tack_(triangle.t) t : T_1 -> M_2$. By $"S-Refl"$ and $"S-Arrow"$, $Gamma tack T_1 -> M_2 <: T_1 -> T_2$.][
  *情形* $"T-Abs"$：$t = lambda x : T_1 . t_2$，$Gamma, x : T_1 tack t_2 : T_2$，$T = T_1 -> T_2$。由归纳假设，对某个 $M_2$ 有 $Gamma, x : T_1 tack_(triangle.t) t_2 : M_2$，且 $Gamma, x : T_1 tack M_2 <: T_2$——也就是 $Gamma tack M_2 <: T_2$，因为子类型化不依赖于类型上下文中的项变量绑定（引理 26.4.4）。由 $"TA-Abs"$ 得 $Gamma tack_(triangle.t) t : T_1 -> M_2$；由 $"S-Refl"$ 与 $"S-Arrow"$ 得 $Gamma tack T_1 -> M_2 <: T_1 -> T_2$。
]

#bi[*Case* $"T-App"$: $t = t_1 space t_2$, $Gamma tack t_1 : T_(11) -> T_(12)$, $T = T_(12)$, $Gamma tack t_2 : T_(11)$.][*情形* $"T-App"$：$t = t_1 space t_2$，$Gamma tack t_1 : T_(11) -> T_(12)$，$T = T_(12)$，$Gamma tack t_2 : T_(11)$。]

#bi[From the induction hypothesis, we obtain $Gamma tack_(triangle.t) t_1 : M_1$ and $Gamma tack_(triangle.t) t_2 : M_2$, with $Gamma tack M_1 <: T_(11) -> T_(12)$ and $Gamma tack M_2 <: T_(11)$.][由归纳假设，我们得到 $Gamma tack_(triangle.t) t_1 : M_1$ 与 $Gamma tack_(triangle.t) t_2 : M_2$，且 $Gamma tack M_1 <: T_(11) -> T_(12)$、$Gamma tack M_2 <: T_(11)$。]

#bi[Let $N_1$ be the least nonvariable supertype of $M_1$—i.e., $Gamma tack M_1 arrow.t.double N_1$. By part (2) of Lemma 28.1.1, $Gamma tack N_1 <: T_(11) -> T_(12)$.][令 $N_1$ 为 $M_1$ 的最小非变量超类型——即 $Gamma tack M_1 arrow.t.double N_1$。由引理 28.1.1 的第（2）部分，$Gamma tack N_1 <: T_(11) -> T_(12)$。]

#bi[Since we know that $N_1$ is not a variable, the inversion lemma for the subtype relation (26.4.10) tells us that $N_1 = N_(11) -> N_(12)$, with $Gamma tack T_(11) <: N_(11)$ and $Gamma tack N_(12) <: T_(12)$.][既然已知 $N_1$ 不是变量，子类型关系的反演引理（26.4.10）告诉我们 $N_1 = N_(11) -> N_(12)$，且 $Gamma tack T_(11) <: N_(11)$、$Gamma tack N_(12) <: T_(12)$。]

#bi[By transitivity, $Gamma tack M_2 <: N_(11)$, so rule $"TA-App"$ applies to give us $Gamma tack_(triangle.t) t_1 space t_2 : N_(12)$, which satisfies the requirements.][由传递性得 $Gamma tack M_2 <: N_(11)$，于是规则 $"TA-App"$ 适用，给出 $Gamma tack_(triangle.t) t_1 space t_2 : N_(12)$，它满足要求。]

#bi[*Case* $"T-TAbs"$: $t = lambda X <: T_1 . t_2$, $Gamma, X <: T_1 tack t_2 : T_2$, $T = forall X <: T_1 . T_2$.][*情形* $"T-TAbs"$：$t = lambda X <: T_1 . t_2$，$Gamma, X <: T_1 tack t_2 : T_2$，$T = forall X <: T_1 . T_2$。]

#bi[By the induction hypothesis, $Gamma, X <: T_1 tack_(triangle.t) t_2 : M_2$ for some $M_2$ with $Gamma, X <: T_1 tack M_2 <: T_2$. By $"TA-TAbs"$, $Gamma tack_(triangle.t) t : forall X <: T_1 . M_2$. By $"S-All"$, $Gamma tack forall X <: T_1 . M_2 <: forall X <: T_1 . T_2$.][由归纳假设，对某个 $M_2$ 有 $Gamma, X <: T_1 tack_(triangle.t) t_2 : M_2$，且 $Gamma, X <: T_1 tack M_2 <: T_2$。由 $"TA-TAbs"$ 得 $Gamma tack_(triangle.t) t : forall X <: T_1 . M_2$；由 $"S-All"$ 得 $Gamma tack forall X <: T_1 . M_2 <: forall X <: T_1 . T_2$。]

#bi[*Case* $"T-TApp"$: $t = t_1 space [T_2]$, $Gamma tack t_1 : forall X <: T_(11) . T_(12)$, $T = [X |-> T_2] T_(12)$, $Gamma tack T_2 <: T_(11)$.][*情形* $"T-TApp"$：$t = t_1 space [T_2]$，$Gamma tack t_1 : forall X <: T_(11) . T_(12)$，$T = [X |-> T_2] T_(12)$，$Gamma tack T_2 <: T_(11)$。]

#bi[By the induction hypothesis, we have $Gamma tack_(triangle.t) t_1 : M_1$, with $Gamma tack M_1 <: forall X <: T_(11) . T_(12)$.][由归纳假设，我们有 $Gamma tack_(triangle.t) t_1 : M_1$，且 $Gamma tack M_1 <: forall X <: T_(11) . T_(12)$。]

#bi[Let $N_1$ be the least nonvariable supertype of $M_1$—i.e., $Gamma tack M_1 arrow.t.double N_1$. By the exposure lemma (28.1.1), $Gamma tack N_1 <: forall X <: T_(11) . T_(12)$.][令 $N_1$ 为 $M_1$ 的最小非变量超类型——即 $Gamma tack M_1 arrow.t.double N_1$。由暴露引理（28.1.1）得 $Gamma tack N_1 <: forall X <: T_(11) . T_(12)$。]

#bi[But we know that $N_1$ is not a variable, so the inversion lemma for the subtype relation (26.4.10) tells us that $N_1 = forall X <: T_(11) . N_(12)$, with $Gamma, X <: T_(11) tack N_(12) <: T_(12)$.][但已知 $N_1$ 不是变量，故子类型关系的反演引理（26.4.10）告诉我们 $N_1 = forall X <: T_(11) . N_(12)$，且 $Gamma, X <: T_(11) tack N_(12) <: T_(12)$。]

#bi[Rule $"TA-TApp"$ gives us $Gamma tack_(triangle.t) t_1 space [T_2] : [X |-> T_2] N_(12)$, and the preservation of subtyping under substitution (Lemma 26.4.8) yields $Gamma tack [X |-> T_2] N_(12) <: [X |-> T_2] T_(12) = T$.][规则 $"TA-TApp"$ 给出 $Gamma tack_(triangle.t) t_1 space [T_2] : [X |-> T_2] N_(12)$，而子类型化在替换下的保持性（引理 26.4.8）给出 $Gamma tack [X |-> T_2] N_(12) <: [X |-> T_2] T_(12) = T$。]

#bi[*Case* $"T-Sub"$: $Gamma tack t : S$, $Gamma tack S <: T$. By the induction hypothesis, $Gamma tack_(triangle.t) t : M$ with $Gamma tack M <: S$. By transitivity, $Gamma tack M <: T$. #h(1fr) □][*情形* $"T-Sub"$：$Gamma tack t : S$，$Gamma tack S <: T$。由归纳假设，$Gamma tack_(triangle.t) t : M$，且 $Gamma tack M <: S$。由传递性得 $Gamma tack M <: T$。#h(1fr) □]

#thm("Corollary", "推论", "28.2.2", [Decidability of typing], [定型的可判定性])

#bi[The kernel $F_(<:)$ typing relation is decidable, given a decision procedure for the subtype relation. #h(1fr) □][给定子类型关系的判定过程，核心 $F_(<:)$ 的定型关系是可判定的。#h(1fr) □]

#bi[*Proof:* For any $Gamma$ and $t$, we can check whether there is some $T$ such that $Gamma tack_(triangle.t) t : T$ by using the algorithmic typing rules to generate a proof of $Gamma tack_(triangle.t) t : T$.][*证明：*对任意的 $Gamma$ 与 $t$，我们可以用算法化定型规则生成 $Gamma tack_(triangle.t) t : T$ 的一个证明，从而检查是否存在某个 $T$ 使得 $Gamma tack_(triangle.t) t : T$。]

#bi[If we succeed, then this $T$ is also a type for $t$ in the original typing relation, by part (1) of 28.2.1.][若成功，则由 28.2.1 的第（1）部分，这个 $T$ 也是 $t$ 在原来定型关系中的类型。]

#bi[If not, then part (2) of 28.2.1 implies that $t$ has no type in the original typing relation.][若不成功，则由 28.2.1 的第（2）部分可知，$t$ 在原来的定型关系中没有类型。]

#bi[Finally, note that the algorithmic typing rules correspond to a terminating algorithm, since they are syntax directed (at most one applies to a given term $t$) and they always reduce the size of $t$ when read from bottom to top. #h(1fr) □][最后注意，算法化定型规则对应一个会终止的算法，因为它们是语法导向的（对给定的项 $t$ 至多有一条规则适用），而且从下往上读时它们总是减小 $t$ 的规模。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 28.2.3 [« «]]: Where do the proofs above need to be changed for full $F_(<:)$? #h(1fr) □][#text(weight: "bold")[练习 28.2.3 [« «]]：对完整 $F_(<:)$，上面的证明需要改动哪些地方？#h(1fr) □]

#sec("28.3", [Subtyping in Kernel $F_(<:)$], [核心 $F_(<:)$ 中的子类型化])

#p2[In §16.1, we remarked that the declarative subtype relation for the simply typed lambda-calculus with subtyping is not syntax directed—i.e., it cannot be read directly as a subtyping algorithm—for two reasons: (1) the conclusions of $"S-Refl"$ and $"S-Trans"$ overlap with the other rules (so, reading the rules from bottom to top, we would not know which one to try to apply), and (2) the premises of $"S-Trans"$ mention a metavariable that does not appear in the conclusion (which a naive algorithm would have to somehow “guess”).][在 §16.1 中我们曾指出，带子类型化的简单类型 lambda 演算的声明式子类型关系不是语法导向的——也就是说，它不能直接读作一个子类型算法——原因有二：（1）$"S-Refl"$ 与 $"S-Trans"$ 的结论与其他规则相重叠（于是，从下往上读规则时，我们不知道该尝试应用哪一条）；（2）$"S-Trans"$ 的前提提到了一个不出现在结论中的元变量（朴素的算法必须设法「猜」出它）。]

#bi[We saw that these problems can be fixed by simply dropping the two offending rules from the system, but that, before doing so, we must fix up the system a little by combining the three separate record subtyping rules into one.][我们看到，只要从系统中删掉这两条惹麻烦的规则就能解决这些问题；但在这样做之前，必须先把系统稍作修补，把三条彼此分离的记录子类型规则合并为一条。]

#p2[For kernel $F_(<:)$, the story is similar.][对核心 $F_(<:)$，情况类似。]

#bi[Again, the offending rules are $"S-Refl"$ and $"S-Trans"$, and we obtain an algorithm by dropping these rules and fixing up the remaining rules a little to account for the essential uses of the dropped rules.][这里惹麻烦的规则同样是 $"S-Refl"$ 与 $"S-Trans"$；我们删去这两条规则，并把其余规则稍作修补以弥补被删规则的本质性用法，从而得到一个算法。]

#p2[In the simply typed lambda-calculus with subtyping, there were no essential uses of the reflexivity rule—we could just drop it without changing the set of derivable subtyping statements (Lemma 16.1.2, part 1).][在带子类型化的简单类型 lambda 演算中，自反规则没有任何本质性的用法——我们可以直接删掉它，而可导出的子类型陈述集合不变（引理 16.1.2 第 1 部分）。]

#bi[In $F_(<:)$, on the other hand, subtyping statements of the form $Gamma tack X <: X$ can be proved only by reflexivity.][另一方面，在 $F_(<:)$ 中，形如 $Gamma tack X <: X$ 的子类型陈述只能靠自反性来证明。]

#bi[So, when we remove the full reflexivity rule, we should add in its place a restricted reflexivity axiom that applies only to variables.][因此，去掉完全的自反规则时，我们应当代之以一条只适用于变量的受限自反公理。]

#rule-box(
  label: "SA-Refl-TVar",
  premises: (),
  conclusion: (([$Gamma tack_(triangle.t) X <: X$],),),
)

#p2[Similarly, to eliminate $"S-Trans"$, we must first understand which of its uses are essential.][类似地，要消去 $"S-Trans"$，我们必须先弄清楚它的哪些用法是本质性的。]

#bi[Here, the interesting interaction is with the $"S-TVar"$ rule, which allows assumptions about type variables to be used in deriving subtyping statements.][这里有意思的交互是与 $"S-TVar"$ 规则的交互，该规则允许在导出子类型陈述时使用关于类型变量的假设。]

#bi[For example, if $Gamma = W <: "Top", X <: W, Y <: X, Z <: Y$, then the statement $Gamma tack Z <: W$ cannot be proved if $"S-Trans"$ is removed from the system.][例如，若 $Gamma = W <: "Top", X <: W, Y <: X, Z <: Y$，那么一旦从系统中去掉 $"S-Trans"$，陈述 $Gamma tack Z <: W$ 就无法证明。]

#bi[An instance of $"S-Trans"$ whose left-hand subderivation is an instance of the axiom $"S-TVar"$, as in][其左侧子推导是公理 $"S-TVar"$ 之实例的 $"S-Trans"$ 实例，例如]

#rule-box(
  label: "S-Trans",
  premises: (
    ([$Z <: Y in Gamma$],),
    ([$Gamma tack Z <: Y$ #h(2pt) $"S-TVar"$], [$Gamma tack Y <: W$]),
  ),
  conclusion: (([$Gamma tack Z <: W$],),),
)

#bi[cannot, in general, be eliminated.][一般说来是无法消去的。]

#p2[Fortunately, derivations of this form are the only essential uses of transitivity in subtyping.][幸运的是，这种形式的推导是子类型化中传递性唯一的本质性用法。]

#bi[This observation can be made precise by introducing a new subtyping rule][把这一观察精确化，可以引入一条新的子类型规则]

#rule-box(
  label: "SA-Trans-TVar",
  premises: (([$X <: U in Gamma$], [$Gamma tack_(triangle.t) U <: T$]),),
  conclusion: (([$Gamma tack_(triangle.t) X <: T$],),),
)

#bi[that captures exactly this pattern of variable lookup followed by transitivity, and showing that replacing the transitivity and variable rules by this one does not change the set of derivable subtyping statements.][它恰好刻画了「先查变量、再用传递性」这一模式；再证明用这一条替换传递规则与变量规则，并不改变可导出的子类型陈述集合。]

#p2[These changes lead us to the algorithmic subtype relation for kernel $F_(<:)$, shown in Figure 28-3.][这些改动把我们引向核心 $F_(<:)$ 的算法化子类型关系，如图 28-3 所示。]

#bi[We add an arrowhead to the turnstile symbol in algorithmic typing statements so that we can distinguish them from original typing statements in discussions involving both.][我们在算法化定型陈述的转折符上加一个箭头，以便在同时涉及两者的讨论中把它们与原来的定型陈述区分开。]

#fig("assets/fig/fig_p444_0.png", [Figure 28-3: Algorithmic subtyping for kernel $F_(<:)$; extends $lambda_(<:)$ (16-2)], [图 28-3：核心 $F_(<:)$ 的算法化子类型关系；扩展 $lambda_(<:)$（16-2）], 100)

#p2[The fact that the new $"SA-Refl-TVar"$ and $"SA-Trans-TVar"$ rules are sufficient replacements for the old reflexivity and transitivity rules is captured by the next two lemmas.][新的 $"SA-Refl-TVar"$ 与 $"SA-Trans-TVar"$ 规则足以替代旧的自反规则与传递规则，这一事实由下面两条引理刻画。]

#thm("Lemma", "引理", "28.3.1", [Reflexivity of the algorithmic subtype relation], [算法化子类型关系的自反性])

#bi[$Gamma tack_(triangle.t) T <: T$ is provable for every $Gamma$ and $T$. #h(1fr) □][对每个 $Gamma$ 与 $T$，$Gamma tack_(triangle.t) T <: T$ 都是可证的。#h(1fr) □]

#bi[*Proof:* By induction on $T$. #h(1fr) □][*证明：*对 $T$ 作归纳。#h(1fr) □]

#thm("Lemma", "引理", "28.3.2", [Transitivity of the algorithmic subtype relation], [算法化子类型关系的传递性])

#bi[If $Gamma tack_(triangle.t) S <: Q$ and $Gamma tack_(triangle.t) Q <: T$, then $Gamma tack_(triangle.t) S <: T$. #h(1fr) □][若 $Gamma tack_(triangle.t) S <: Q$ 且 $Gamma tack_(triangle.t) Q <: T$，则 $Gamma tack_(triangle.t) S <: T$。#h(1fr) □]

#bi[*Proof:* By induction on the sum of the sizes of the two derivations.][*证明：*对两个推导规模之和作归纳。]

#bi[Given two derivations, we proceed by a case analysis of the final rules in both.][给定两个推导，我们对二者的最后规则作情形分析。]

#bi[If the right-hand derivation is an instance of $"SA-Top"$, then we are done, since $Gamma tack_(triangle.t) S <: "Top"$ by $"SA-Top"$.][若右侧推导是 $"SA-Top"$ 的实例，则立即得证，因为由 $"SA-Top"$ 有 $Gamma tack_(triangle.t) S <: "Top"$。]

#bi[If the left-hand derivation is an instance of $"SA-Top"$, then $Q = "Top"$ and by looking at the algorithmic rules we see that the right-hand derivation must also be an instance of $"SA-Top"$.][若左侧推导是 $"SA-Top"$ 的实例，则 $Q = "Top"$，而查看算法化规则可知右侧推导也必是 $"SA-Top"$ 的实例。]

#bi[If either derivation is an instance of $"SA-Refl-TVar"$, then we are again done since the other derivation is exactly the desired result.][若任一推导是 $"SA-Refl-TVar"$ 的实例，则同样立即得证，因为另一个推导恰好就是所要的结果。]

#bi[If the left-hand derivation ends with an instance of $"SA-Trans-TVar"$, then $S = Y$ with $Y <: U in Gamma$ and we have a subderivation with conclusion $Gamma tack_(triangle.t) U <: Q$.][若左侧推导以 $"SA-Trans-TVar"$ 的实例结尾，则 $S = Y$，且 $Y <: U in Gamma$，并且我们有一个结论为 $Gamma tack_(triangle.t) U <: Q$ 的子推导。]

#bi[By the induction hypothesis, $Gamma tack_(triangle.t) U <: T$, and, by $"SA-Trans-TVar"$ again, $Gamma tack_(triangle.t) Y <: T$, as required.][由归纳假设得 $Gamma tack_(triangle.t) U <: T$，再次使用 $"SA-Trans-TVar"$ 即得 $Gamma tack_(triangle.t) Y <: T$，这正是所需。]

#bi[If the left-hand derivation ends with an instance of $"SA-Arrow"$, then we have $S = S_1 -> S_2$ and $Q = Q_1 -> Q_2$, with subderivations $Gamma tack_(triangle.t) Q_1 <: S_1$ and $Gamma tack_(triangle.t) S_2 <: Q_2$.][若左侧推导以 $"SA-Arrow"$ 的实例结尾，则 $S = S_1 -> S_2$、$Q = Q_1 -> Q_2$，并有子推导 $Gamma tack_(triangle.t) Q_1 <: S_1$ 与 $Gamma tack_(triangle.t) S_2 <: Q_2$。]

#bi[But since we have already considered the case where the right-hand derivation is $"SA-Top"$, the only remaining possibility is that this derivation also ends with $"SA-Arrow"$; we therefore have $T = T_1 -> T_2$ and two more subderivations $Gamma tack_(triangle.t) T_1 <: Q_1$ and $Gamma tack_(triangle.t) Q_2 <: T_2$.][但既然已经考虑了右侧推导为 $"SA-Top"$ 的情形，剩下的唯一可能就是该推导也以 $"SA-Arrow"$ 结尾；于是 $T = T_1 -> T_2$，并另有两个子推导 $Gamma tack_(triangle.t) T_1 <: Q_1$ 与 $Gamma tack_(triangle.t) Q_2 <: T_2$。]

#bi[We now apply the induction hypothesis twice, obtaining $Gamma tack_(triangle.t) T_1 <: S_1$ and $Gamma tack_(triangle.t) S_2 <: T_2$. $"SA-Arrow"$ now yields $Gamma tack_(triangle.t) S_1 -> S_2 <: T_1 -> T_2$, as required.][现在两次应用归纳假设，得到 $Gamma tack_(triangle.t) T_1 <: S_1$ 与 $Gamma tack_(triangle.t) S_2 <: T_2$。$"SA-Arrow"$ 于是给出 $Gamma tack_(triangle.t) S_1 -> S_2 <: T_1 -> T_2$，这正是所需。]

#bi[If the case where the left-hand derivation ends with an instance of $"SA-All"$, the argument is similar.][若左侧推导以 $"SA-All"$ 的实例结尾，论证类似。]

#bi[We have $S = forall X <: U_1 . S_2$ and $Q = forall X <: U_1 . Q_2$, with a subderivation $Gamma, X <: U_1 tack_(triangle.t) S_2 <: Q_2$.][此时 $S = forall X <: U_1 . S_2$、$Q = forall X <: U_1 . Q_2$，并有子推导 $Gamma, X <: U_1 tack_(triangle.t) S_2 <: Q_2$。]

#bi[But again, since we have already considered the case where the right-hand derivation is $"SA-Top"$, it must end with $"SA-All"$; so $T = forall X <: U_1 . T_2$ with a subderivation $Gamma, X <: U_1 tack_(triangle.t) Q_2 <: T_2$.][但同样，既然已经考虑了右侧推导为 $"SA-Top"$ 的情形，它必以 $"SA-All"$ 结尾；于是 $T = forall X <: U_1 . T_2$，并有子推导 $Gamma, X <: U_1 tack_(triangle.t) Q_2 <: T_2$。]

#bi[We apply the induction hypothesis to obtain $Gamma, X <: U_1 tack_(triangle.t) S_2 <: T_2$, and $"SA-All"$ to obtain $Gamma tack_(triangle.t) forall X <: U_1 . S_2 <: forall X <: U_1 . T_2$. #h(1fr) □][我们应用归纳假设得到 $Gamma, X <: U_1 tack_(triangle.t) S_2 <: T_2$，再应用 $"SA-All"$ 得到 $Gamma tack_(triangle.t) forall X <: U_1 . S_2 <: forall X <: U_1 . T_2$。#h(1fr) □]

#thm("Theorem", "定理", "28.3.3", [Soundness and completeness of algorithmic subtyping], [算法化子类型关系的可靠性与完备性])

#bi[$Gamma tack S <: T$ iff $Gamma tack_(triangle.t) S <: T$. #h(1fr) □][$Gamma tack S <: T$ 当且仅当 $Gamma tack_(triangle.t) S <: T$。#h(1fr) □]

#bi[*Proof:* Both directions proceed by induction on derivations.][*证明：*两个方向都对推导作归纳。]

#bi[Soundness ($arrow.l.double$) is routine.][可靠性（$arrow.l.double$）是例行公事。]

#bi[Completeness ($arrow.r.double$) relies on Lemmas 28.3.1 and 28.3.2. #h(1fr) □][完备性（$arrow.r.double$）依赖于引理 28.3.1 与 28.3.2。#h(1fr) □]

#p2[Finally, we need to check that the subtyping rules define an algorithm that is total—i.e., that terminates on all inputs.][最后，我们需要验证这些子类型规则定义的算法是全的——即在所有输入上都终止。]

#bi[We do this by assigning a weight to each subtyping statement and checking that the algorithmic rules all have conclusions with strictly greater weight than their premises.][为此，我们给每个子类型陈述指派一个权，并验证所有算法化规则的结论之权都严格大于其各个前提之权。]

#thm("Definition", "定义", "28.3.4", "", "")

#bi[The weight of a type $T$ in a context $Gamma$, written $"weight"_Gamma (T)$, is defined as follows:][类型 $T$ 在类型上下文 $Gamma$ 中的权，写作 $"weight"_Gamma (T)$，定义如下：]

#rule-box(
  premises: (),
  conclusion: (
    ([$"weight"_Gamma (X) = "weight"_(Gamma_1)(U) + 1 quad "if" Gamma = Gamma_1, X <: U, Gamma_2$],),
    ([$"weight"_Gamma ("Top") = 1$],),
    ([$"weight"_Gamma (T_1 -> T_2) = "weight"_Gamma (T_1) + "weight"_Gamma (T_2) + 1$],),
    ([$"weight"_Gamma (forall X <: T_1 . T_2) = "weight"_(Gamma, X <: T_1)(T_2) + 1$],),
  ),
)

#bi[The weight of a subtyping statement $Gamma tack S <: T$ is the maximum weight of $S$ and $T$ in $Gamma$. #h(1fr) □][子类型陈述 $Gamma tack S <: T$ 的权是 $S$ 与 $T$ 在 $Gamma$ 中之权的最大值。#h(1fr) □]

#thm("Theorem", "定理", "28.3.5", "", "")

#bi[The subtyping algorithm terminates on all inputs. #h(1fr) □][子类型算法在所有输入上都终止。#h(1fr) □]

#bi[*Proof:* The weight of the conclusion in an instance of any of the algorithmic subtyping rules is strictly greater than the weight of any of the premises. #h(1fr) □][*证明：*任一算法化子类型规则实例的结论之权，都严格大于其任一前提之权。#h(1fr) □]

#thm("Corollary", "推论", "28.3.6", "", "")

#bi[Subtyping in kernel $F_(<:)$ is decidable. #h(1fr) □][核心 $F_(<:)$ 中的子类型化是可判定的。#h(1fr) □]

#sec("28.4", [Subtyping in Full $F_(<:)$], [完整 $F_(<:)$ 中的子类型化])

#p2[The subtype checking algorithm for full $F_(<:)$, summarized in Figure 28-4, is nearly the same as for kernel $F_(<:)$: the only change is replacing $"SA-All"$ with its more flexible variant.][完整 $F_(<:)$ 的子类型检查算法汇总于图 28-4，它与核心 $F_(<:)$ 的算法几乎相同：唯一的改动是把 $"SA-All"$ 换成它更灵活的变体。]

#bi[As with kernel $F_(<:)$, the soundness and completeness of this algorithmic relation with respect to the original subtype relation follow directly from the fact that the algorithmic relation is reflexive and transitive.][与核心 $F_(<:)$ 一样，这个算法化关系相对于原来子类型关系的可靠性与完备性，直接来自该算法化关系是自反且传递的这一事实。]

#fig("assets/fig/fig_p446_0.png", [Figure 28-4: Algorithmic subtyping for full $F_(<:)$; extends Figure 28-3], [图 28-4：完整 $F_(<:)$ 的算法化子类型关系；扩展图 28-3], 100)

#p2[For reflexivity, the argument is exactly the same as before, but transitivity is a bit more delicate.][自反性的论证与前面完全相同，但传递性要微妙一些。]

#bi[To see why, recall the proof of transitivity for kernel $F_(<:)$ from the previous section (Lemma 28.3.2).][要看清原因，回忆上一节核心 $F_(<:)$ 的传递性证明（引理 28.3.2）。]

#bi[The idea there was to take two subtyping derivations ending with the statements $Gamma tack S <: Q$ and $Gamma tack Q <: T$, and to show how to rearrange and reassemble their subderivations to construct a derivation of $Gamma tack S <: T$ without using the transitivity rule, given (as an induction hypothesis) that it is possible to do the same with pairs of smaller derivations.][那里的想法是：取两个分别以陈述 $Gamma tack S <: Q$ 与 $Gamma tack Q <: T$ 结尾的子类型推导，说明如何重排并重新拼装它们的子推导，以构造出不用传递规则的 $Gamma tack S <: T$ 的推导——前提是（作为归纳假设）对更小的推导对也能这样做。]

#bi[Now, suppose we have two derivations ending with the new $"SA-All"$ rule:][现在，假设我们有两个以新的 $"SA-All"$ 规则结尾的推导：]

#rule-box(
  label: "SA-All",
  premises: (([$Gamma tack_(triangle.t) Q_1 <: S_1$], [$Gamma, X <: Q_1 tack_(triangle.t) S_2 <: Q_2$]),),
  conclusion: (([$Gamma tack_(triangle.t) forall X <: S_1 . S_2 <: forall X <: Q_1 . Q_2$],),),
)

#rule-box(
  label: "SA-All",
  premises: (([$Gamma tack_(triangle.t) T_1 <: Q_1$], [$Gamma, X <: T_1 tack_(triangle.t) Q_2 <: T_2$]),),
  conclusion: (([$Gamma tack_(triangle.t) forall X <: Q_1 . Q_2 <: forall X <: T_1 . T_2$],),),
)

#p2[Following the pattern of the earlier proof, we would like to use the induction hypothesis to combine the left- and right-hand subderivations and finish with a single use of $"SA-All"$ with the conclusion $Gamma tack_(triangle.t) forall X <: S_1 . S_2 <: forall X <: T_1 . T_2$.][按照先前证明的模式，我们希望用归纳假设把左右两侧的子推导结合起来，最后用一次 $"SA-All"$ 收尾，结论为 $Gamma tack_(triangle.t) forall X <: S_1 . S_2 <: forall X <: T_1 . T_2$。]

#bi[For the left-hand subderivations, there is no problem; the induction hypothesis gives us a transitivity-free derivation of $Gamma tack_(triangle.t) T_1 <: S_1$.][对左侧的子推导没有问题；归纳假设给出 $Gamma tack_(triangle.t) T_1 <: S_1$ 的一个不用传递性的推导。]

#bi[For the right-hand subderivations, however, the induction hypothesis does not apply because the contexts in the subderivations are different—the upper bound for $X$ is $Q_1$ in one and $T_1$ in the other.][然而对右侧的子推导，归纳假设不适用，因为这些子推导中的类型上下文不同——$X$ 的上界在其中一个里是 $Q_1$，在另一个里是 $T_1$。]

#p2[Fortunately, we know a way to make the contexts the same: the narrowing property from Chapter 26 (Lemma 26.4.5) tells us that a valid subtyping statement remains valid if we replace a bound in the context by one of its subtypes.][幸运的是，我们知道一种让类型上下文变得相同的办法：第 26 章的窄化性质（引理 26.4.5）告诉我们，若把类型上下文中的某个上界替换为它的一个子类型，有效的子类型陈述仍然有效。]

#bi[So it would seem we can just narrow the subderivation of $Gamma, X <: Q_1 tack_(triangle.t) S_2 <: Q_2$ to $Gamma, X <: T_1 tack_(triangle.t) S_2 <: Q_2$, thereby enabling the induction hypothesis.][这样看来，我们只要把 $Gamma, X <: Q_1 tack_(triangle.t) S_2 <: Q_2$ 的子推导窄化为 $Gamma, X <: T_1 tack_(triangle.t) S_2 <: Q_2$，就能用上归纳假设了。]

#p2[However, we need to be a little careful.][不过，我们需要小心一点。]

#bi[Lemma 26.4.5 shows that we can take any derivation and construct a derivation with a narrowed conclusion, but it does not guarantee that the new derivation will be the same size as the old one.][引理 26.4.5 表明，我们可以取任一推导并构造出一个结论经过窄化的推导，但它并不保证新推导与旧推导规模相同。]

#bi[Indeed, if we examine the lemma's proof, it is clear that narrowing generally yields a bigger derivation, since it involves splicing in a copy of an arbitrarily large derivation at each place where the $"S-TVar"$ axiom is used to look up the variable being narrowed.][确实，若查看该引理的证明就很清楚：窄化一般会产生更大的推导，因为凡是 $"S-TVar"$ 公理被用来查找被窄化的变量之处，它都要拼接进一份任意大的推导的副本。]

#bi[Moreover, this splicing operation involves creating new instances of transitivity, which is precisely the rule that we are trying to show is admissible in the present system.][此外，这一拼接操作还会产生新的传递性实例，而传递规则恰恰是我们正要证明其在本系统中可容许的那条规则。]

#p2[The solution to these difficulties is to prove transitivity and narrowing together, using an induction hypothesis based on the size of the intermediate type $Q$ in the transitivity property and the original bound $Q$ in the narrowing property.][解决这些困难的办法，是把传递性与窄化放在一起证明，所用归纳假设基于传递性性质中的中间类型 $Q$ 与窄化性质中原有上界 $Q$ 的规模。]

#bi[We preface this argument with an easy lemma recording the fact that permuting the order or adding fresh type variable bindings to the context does not invalidate any derivable subtyping statements.][在展开这一论证之前，先给出一条容易的引理，记录这样一个事实：置换类型上下文中各项的次序，或向其中加入新的类型变量绑定，都不会使任何可导出的子类型陈述失效。]

#thm("Lemma", "引理", "28.4.1", [Permutation and weakening], [置换与弱化])

#bi[(1) Suppose that $Delta$ is a well-formed permutation of $Gamma$ (cf. 26.4.1). If $Gamma tack S <: T$, then $Delta tack S <: T$. (2) If $Gamma tack S <: T$ and $"dom"(Delta) inter "dom"(Gamma) = emptyset$, then $Gamma, Delta tack S <: T$. #h(1fr) □][（1）设 $Delta$ 是 $Gamma$ 的一个良构置换（参见 26.4.1）。若 $Gamma tack S <: T$，则 $Delta tack S <: T$。（2）若 $Gamma tack S <: T$ 且 $"dom"(Delta) inter "dom"(Gamma) = emptyset$，则 $Gamma, Delta tack S <: T$。#h(1fr) □]

#bi[*Proof:* Routine inductions. Part (1) is used in the $"SA-All"$ case of part (2). #h(1fr) □][*证明：*例行归纳。第（1）部分用于第（2）部分的 $"SA-All"$ 情形。#h(1fr) □]

#thm("Lemma", "引理", "28.4.2", [Transitivity and narrowing for full $F_(<:)$], [完整 $F_(<:)$ 的传递性与窄化])

#bi[(1) If $Gamma tack_(triangle.t) S <: Q$ and $Gamma tack_(triangle.t) Q <: T$, then $Gamma tack_(triangle.t) S <: T$. (2) If $Gamma, X <: Q, Delta tack_(triangle.t) M <: N$ and $Gamma tack_(triangle.t) P <: Q$ then $Gamma, X <: P, Delta tack_(triangle.t) M <: N$. #h(1fr) □][（1）若 $Gamma tack_(triangle.t) S <: Q$ 且 $Gamma tack_(triangle.t) Q <: T$，则 $Gamma tack_(triangle.t) S <: T$。（2）若 $Gamma, X <: Q, Delta tack_(triangle.t) M <: N$ 且 $Gamma tack_(triangle.t) P <: Q$，则 $Gamma, X <: P, Delta tack_(triangle.t) M <: N$。#h(1fr) □]

#bi[*Proof:* The two parts are proved simultaneously, by induction on the size of $Q$.][*证明：*两部分同时证明，对 $Q$ 的规模作归纳。]

#bi[At each stage of the induction, the argument for part (2) assumes that part (1) has been established already for the $Q$ in question; part (1) uses part (2) only for strictly smaller $Q$s.][在归纳的每一阶段，第（2）部分的论证都假定第（1）部分已对所讨论的 $Q$ 成立；而第（1）部分只对严格更小的 $Q$ 使用第（2）部分。]

#bi[1. We proceed by an inner induction on the size of the first given derivation, with a case analysis on the final rules in both derivations.][1. 我们对第一个给定推导的规模作内层归纳，并对两个推导的最后规则作情形分析。]

#bi[All but one of the cases are like the proof of Lemma 28.3.2; the difference is in the $"SA-All"$ case.][除一个情形外，其余都与引理 28.3.2 的证明相同；差别在 $"SA-All"$ 情形。]

#bi[If the right-hand derivation is an instance of $"SA-Top"$, then we are done, since $Gamma tack_(triangle.t) S <: "Top"$ by $"SA-Top"$.][若右侧推导是 $"SA-Top"$ 的实例，则立即得证，因为由 $"SA-Top"$ 有 $Gamma tack_(triangle.t) S <: "Top"$。]

#bi[If the left-hand derivation is an instance of $"SA-Top"$, then $Q = "Top"$, and, inspecting the algorithmic rules, we see that the right-hand derivation must also be an instance of $"SA-Top"$.][若左侧推导是 $"SA-Top"$ 的实例，则 $Q = "Top"$，而查看算法化规则可知右侧推导也必是 $"SA-Top"$ 的实例。]

#bi[If either derivation is an instance of $"SA-Refl-TVar"$, then we are again done, since the other derivation is exactly the desired result.][若任一推导是 $"SA-Refl-TVar"$ 的实例，则同样立即得证，因为另一个推导恰好就是所要的结果。]

#bi[If the left-hand derivation ends with an instance of $"SA-Trans-TVar"$, then we have $S = Y$ with $Y <: U in Gamma$ and a subderivation of $Gamma tack_(triangle.t) U <: Q$.][若左侧推导以 $"SA-Trans-TVar"$ 的实例结尾，则 $S = Y$，且 $Y <: U in Gamma$，并有一个 $Gamma tack_(triangle.t) U <: Q$ 的子推导。]

#bi[By the inner induction hypothesis, $Gamma tack_(triangle.t) U <: T$, and, by $"SA-Trans-TVar"$ again, $Gamma tack_(triangle.t) Y <: T$, as required.][由内层归纳假设得 $Gamma tack_(triangle.t) U <: T$，再次使用 $"SA-Trans-TVar"$ 即得 $Gamma tack_(triangle.t) Y <: T$，这正是所需。]

#bi[If the left-hand derivation ends with an instance of $"SA-Arrow"$ or $"SA-All"$, then, since we have already considered the case where the right-hand derivation ends with $"SA-Top"$, it must end with the same rule as the left.][若左侧推导以 $"SA-Arrow"$ 或 $"SA-All"$ 的实例结尾，则由于已经考虑了右侧推导以 $"SA-Top"$ 结尾的情形，它必与左侧以同一条规则结尾。]

#bi[If this rule is $"SA-Arrow"$, then we have $S = S_1 -> S_2$, $Q = Q_1 -> Q_2$, and $T = T_1 -> T_2$, with subderivations $Gamma tack_(triangle.t) Q_1 <: S_1$, $Gamma tack_(triangle.t) S_2 <: Q_2$, $Gamma tack_(triangle.t) T_1 <: Q_1$, and $Gamma tack_(triangle.t) Q_2 <: T_2$.][若这条规则是 $"SA-Arrow"$，则 $S = S_1 -> S_2$、$Q = Q_1 -> Q_2$、$T = T_1 -> T_2$，并有子推导 $Gamma tack_(triangle.t) Q_1 <: S_1$、$Gamma tack_(triangle.t) S_2 <: Q_2$、$Gamma tack_(triangle.t) T_1 <: Q_1$ 与 $Gamma tack_(triangle.t) Q_2 <: T_2$。]

#bi[We apply part (1) of the outer induction hypothesis twice (noting that $Q_1$ and $Q_2$ are both smaller than $Q$) to obtain $Gamma tack_(triangle.t) T_1 <: S_1$ and $Gamma tack_(triangle.t) S_2 <: T_2$, and then use $"SA-Arrow"$ to obtain $Gamma tack_(triangle.t) S_1 -> S_2 <: T_1 -> T_2$.][我们两次应用外层归纳假设的第（1）部分（注意 $Q_1$ 与 $Q_2$ 都小于 $Q$），得到 $Gamma tack_(triangle.t) T_1 <: S_1$ 与 $Gamma tack_(triangle.t) S_2 <: T_2$，再用 $"SA-Arrow"$ 得到 $Gamma tack_(triangle.t) S_1 -> S_2 <: T_1 -> T_2$。]

#bi[In the case where the two derivations end with $"SA-All"$, we have $S = forall X <: S_1 . S_2$, $Q = forall X <: Q_1 . Q_2$, and $T = forall X <: T_1 . T_2$, with][当两个推导都以 $"SA-All"$ 结尾时，$S = forall X <: S_1 . S_2$、$Q = forall X <: Q_1 . Q_2$、$T = forall X <: T_1 . T_2$，并有如下子推导]

#rule-box(
  premises: (),
  conclusion: (
    ([$Gamma tack_(triangle.t) Q_1 <: S_1$], [$Gamma, X <: Q_1 tack_(triangle.t) S_2 <: Q_2$]),
    ([$Gamma tack_(triangle.t) T_1 <: Q_1$], [$Gamma, X <: T_1 tack_(triangle.t) Q_2 <: T_2$]),
  ),
)

#bi[as subderivations.][作为子推导。]

#bi[By part (1) of the outer induction hypothesis ($Q_1$ being smaller than $Q$), we can combine the two subderivations for the bounds to obtain $Gamma tack_(triangle.t) T_1 <: S_1$.][由外层归纳假设的第（1）部分（$Q_1$ 小于 $Q$），我们可以把关于上界的两个子推导结合起来，得到 $Gamma tack_(triangle.t) T_1 <: S_1$。]

#bi[For the bodies, we need to work a little harder, since the two contexts do not quite agree.][至于类型体部分，我们需要多费一点功夫，因为两个类型上下文并不完全一致。]

#bi[We first use part (2) of the outer induction hypothesis (noting again that $Q_1$ is smaller than $Q$) to narrow the bound of $X$ in the derivation of $Gamma, X <: Q_1 tack_(triangle.t) S_2 <: Q_2$, obtaining $Gamma, X <: T_1 tack_(triangle.t) S_2 <: Q_2$.][我们先使用外层归纳假设的第（2）部分（再次注意 $Q_1$ 小于 $Q$），把 $Gamma, X <: Q_1 tack_(triangle.t) S_2 <: Q_2$ 的推导中 $X$ 的上界窄化，得到 $Gamma, X <: T_1 tack_(triangle.t) S_2 <: Q_2$。]

#bi[Now part (1) of the outer induction hypothesis applies ($Q_2$ being smaller than $Q$), yielding $Gamma, X <: T_1 tack_(triangle.t) S_2 <: T_2$.][现在外层归纳假设的第（1）部分适用（$Q_2$ 小于 $Q$），给出 $Gamma, X <: T_1 tack_(triangle.t) S_2 <: T_2$。]

#bi[Finally, by $"SA-All"$, $Gamma tack_(triangle.t) forall X <: S_1 . S_2 <: forall X <: T_1 . T_2$.][最后由 $"SA-All"$ 得 $Gamma tack_(triangle.t) forall X <: S_1 . S_2 <: forall X <: T_1 . T_2$。]

#bi[2. We again proceed by an inner induction on the size of the first given derivation, with a case analysis on the final rule of this derivation.][2. 我们同样对第一个给定推导的规模作内层归纳，并对该推导的最后规则作情形分析。]

#bi[Most of the cases proceed by straightforward use of the inner induction hypothesis.][大多数情形都直接使用内层归纳假设。]

#bi[The interesting case is $"SA-Trans-TVar"$ with $M = X$ and we have $Gamma, X <: Q, Delta tack_(triangle.t) Q <: N$ as a subderivation.][有意思的情形是 $M = X$ 的 $"SA-Trans-TVar"$，此时有一个 $Gamma, X <: Q, Delta tack_(triangle.t) Q <: N$ 的子推导。]

#bi[Applying the inner induction hypothesis to this subderivation yields $Gamma, X <: P, Delta tack_(triangle.t) Q <: N$.][对这个子推导应用内层归纳假设，得到 $Gamma, X <: P, Delta tack_(triangle.t) Q <: N$。]

#bi[Also, applying weakening (Lemma 28.4.1, part 2) to the second given derivation yields $Gamma, X <: P, Delta tack_(triangle.t) P <: Q$.][此外，对第二个给定推导应用弱化（引理 28.4.1 第 2 部分），得到 $Gamma, X <: P, Delta tack_(triangle.t) P <: Q$。]

#bi[Now, by part (1) of the outer induction hypothesis (with the same $Q$), we have $Gamma, X <: P, Delta tack_(triangle.t) P <: N$.][现在，由外层归纳假设的第（1）部分（使用同一个 $Q$），我们有 $Gamma, X <: P, Delta tack_(triangle.t) P <: N$。]

#bi[Rule $"SA-Trans-TVar"$ yields $Gamma, X <: P, Delta tack_(triangle.t) X <: N$, as required. #h(1fr) □][规则 $"SA-Trans-TVar"$ 给出 $Gamma, X <: P, Delta tack_(triangle.t) X <: N$，这正是所需。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 28.4.3 [« « « «]]: There is another reasonable variant of the quantifier subtyping rule that is a bit more flexible than the kernel $F_(<:)$ rule but substantially less so than the full $F_(<:)$ rule:][#text(weight: "bold")[练习 28.4.3 [« « « «]]：量词子类型规则还有另一个合理的变体，它比核心 $F_(<:)$ 的规则稍灵活，但远不如完整 $F_(<:)$ 的规则灵活：]

#rule-box(
  label: "S-All",
  premises: (([$Gamma tack S_1 <: T_1$], [$Gamma tack T_1 <: S_1$], [$Gamma, X <: T_1 tack S_2 <: T_2$]),),
  conclusion: (([$Gamma tack forall X <: S_1 . S_2 <: forall X <: T_1 . T_2$],),),
)

#p2[This rule is close to the kernel $F_(<:)$ variant, but instead of requiring that the bounds of the two quantifiers be syntactically identical, it demands only that they be equivalent—each a subtype of the other.][这条规则接近核心 $F_(<:)$ 的变体，但它不要求两个量词的上界在语法上完全相同，只要求它们等价——互为子类型。]

#bi[The difference between the kernel rule and this one actually appears only when we enrich the language with some construct whose subtyping rules generate non-trivial equivalence classes, such as records.][核心规则与这条规则之间的差别，实际上只有当我们用某个其子类型规则会产生非平凡等价类的构造（例如记录）来扩充语言时才会显现。]

#bi[For example, in pure kernel $F_(<:)$ with records, the type $forall X <: {a : "Top", b : "Top"} . X$ would not be a subtype of $forall X <: {b : "Top", a : "Top"} . X$, whereas with the above rule it would be.][例如，在带记录的纯核心 $F_(<:)$ 中，类型 $forall X <: {a : "Top", b : "Top"} . X$ 不会是 $forall X <: {b : "Top", a : "Top"} . X$ 的子类型，而在上述规则下它就会是。]

#bi[Is subtyping decidable for the system with this rule? #h(1fr) □][带这条规则的系统中子类型化是可判定的吗？#h(1fr) □]

#sec("28.5", [Undecidability of Full $F_(<:)$], [完整 $F_(<:)$ 的不可判定性])

#p2[We established in the previous section that the algorithmic subtyping rules for full $F_(<:)$ are sound and complete—that is, that the smallest relation closed under these rules contains the same statements as the smallest relation closed under the original declarative rules.][上一节我们已经确认，完整 $F_(<:)$ 的算法化子类型规则是可靠且完备的——也就是说，对这些规则封闭的最小关系，与对原来声明式规则封闭的最小关系包含相同的陈述。]

#bi[This leaves the question of whether an algorithm implementing these rules terminates on all inputs.][剩下的问题是：实现这些规则的算法是否在所有输入上都终止。]

#bi[Unfortunately—and, to many people at the time this was discovered, quite surprisingly—it does not.][不幸的是——而且对当时许多刚得知此事的人来说相当意外——它并不终止。]

#bi[#text(weight: "bold")[Exercise 28.5.1 [«]]: If the algorithmic rules for full $F_(<:)$ do not define an algorithm that always terminates, then clearly the proof of termination for the kernel $F_(<:)$ algorithm cannot be carried over to the rules for the full system. Precisely where does it break down? #h(1fr) □][#text(weight: "bold")[练习 28.5.1 [«]]：若完整 $F_(<:)$ 的算法化规则并不定义一个总是终止的算法，那么显然核心 $F_(<:)$ 算法的终止性证明无法照搬到完整系统的规则上。它究竟在哪里失效？#h(1fr) □]

#p2[Here is an example, due to Ghelli (1995), that makes the subtyping algorithm diverge.][下面是一个使子类型算法发散的例子，来自 Ghelli（1995）。]

#bi[We first define the following abbreviation:][我们先定义如下缩写：]

#rule-box(
  premises: (),
  conclusion: (([$not S = forall X <: S . X$],),),
)

#bi[The crucial property of the $not$ operator is that it allows the left- and right-hand sides of subtyping statements to be swapped.][$not$ 算子的关键性质在于，它使我们能把子类型陈述的左右两侧互换。]

#thm("Fact", "事实", "28.5.2", "", "")

#bi[$Gamma tack not S <: not T$ iff $Gamma tack T <: S$. #h(1fr) □][$Gamma tack not S <: not T$ 当且仅当 $Gamma tack T <: S$。#h(1fr) □]

#bi[*Proof:* Exercise [« «]. #h(1fr) □][*证明：*见练习 [« «]。#h(1fr) □]

#bi[Now, define a type $T$ as follows:][现在，如下定义一个类型 $T$：]

#rule-box(
  premises: (),
  conclusion: (([$T = forall X <: "Top" . not (forall Y <: X . not Y)$],),),
)

#bi[If we use the algorithmic subtyping rules bottom-to-top to attempt to construct a subtyping derivation for the statement][若我们用算法化子类型规则自下而上地为下述陈述构造子类型推导]

#rule-box(
  premises: (),
  conclusion: (([$X_0 <: T tack_(triangle.t) X_0 <: forall X_1 <: X_0 . not X_1$],),),
)

#bi[we end up in an infinite regress of larger and larger subgoals:][就会陷入子目标越来越大、无穷后退的局面：]

#rule-box(
  premises: (),
  conclusion: (
    ([$X_0 <: T tack_(triangle.t) X_0 <: forall X_1 <: X_0 . not X_1$],),
    ([$X_0 <: T tack_(triangle.t) forall X_1 <: "Top" . not (forall X_2 <: X_1 . not X_2) <: forall X_1 <: X_0 . not X_1$],),
    ([$X_0 <: T, X_1 <: X_0 tack_(triangle.t) not (forall X_2 <: X_1 . not X_2) <: not X_1$],),
    ([$X_0 <: T, X_1 <: X_0 tack_(triangle.t) X_1 <: forall X_2 <: X_1 . not X_2$],),
    ([$X_0 <: T, X_1 <: X_0 tack_(triangle.t) X_0 <: forall X_2 <: X_1 . not X_2$],),
  ),
)

#bi[etc.][等等。]

#p2[The renaming steps necessary to maintain the well-formedness of the context when new variables are added are performed tacitly here, choosing new names so as to clarify the pattern of regress.][为了在加入新变量时保持类型上下文的良构性而必需的改名步骤，在这里都默默完成了，新名字的选取是为了让后退的模式更清楚。]

#bi[The crucial trick is the “rebounding” that occurs, for instance, between the second and third lines, where the bound of $X_1$ on the left-hand side changes from $"Top"$ in line 2 to $X_0$ in line 3.][关键的技巧是所谓的「重新定界」，例如它发生在第二行与第三行之间：左侧 $X_1$ 的上界从第 2 行的 $"Top"$ 变成了第 3 行的 $X_0$。]

#bi[Since the whole left-hand side in line 2 is itself the upper-bound of $X_0$, this re-bounding creates a cyclic pattern where longer and longer chains of variables in the context must be traversed on each loop.][由于第 2 行整个左侧本身就是 $X_0$ 的上界，这种重新定界造成了一种循环模式：每绕一圈，都必须遍历类型上下文中越来越长的变量链。]

#bi[(The reader is cautioned not to look for semantic intuitions behind this example; in particular, $not T$ is a negation only in a syntactic sense.)][（提醒读者不要在这个例子背后寻找语义直觉；特别是，$not T$ 只在语法意义上才是一种否定。）]

#p2[Worse yet, not only does this particular algorithm fail to terminate on some inputs, it can be shown (Pierce, 1994) that there is no algorithm that is sound and complete for the original full $F_(<:)$ subtype relation and that terminates on all inputs.][更糟的是，不仅这个特定的算法在某些输入上不终止，还可以证明（Pierce，1994）：不存在一个对原来完整 $F_(<:)$ 子类型关系既可靠又完备、且在所有输入上都终止的算法。]

#bi[The proof of this fact is too large for this book.][这一事实的证明太长，无法纳入本书。]

#bi[However, to get a sense of its flavor, let's look at one more example.][不过，为了体会其风味，让我们再看一个例子。]

#thm("Definition", "定义", "28.5.3", "", "")

#bi[The positive and negative occurrences in a type $T$ are defined as follows.][类型 $T$ 中的正出现与负出现定义如下。]

#bi[$T$ itself is a positive occurrence in $T$.][$T$ 本身是 $T$ 中的一个正出现。]

#bi[If $T_1 -> T_2$ is a positive (respectively, negative) occurrence, then $T_1$ is a negative (resp. positive) occurrence and $T_2$ is a positive (negative) occurrence.][若 $T_1 -> T_2$ 是正（分别地，负）出现，则 $T_1$ 是负（分别地，正）出现，而 $T_2$ 是正（负）出现。]

#bi[If $forall X <: T_1 . T_2$ is a positive (respectively, negative) occurrence, then $T_1$ is a negative (resp. positive) occurrence and $T_2$ is a positive (negative) occurrence.][若 $forall X <: T_1 . T_2$ 是正（分别地，负）出现，则 $T_1$ 是负（分别地，正）出现，而 $T_2$ 是正（负）出现。]

#bi[The positive and negative occurrences in a subtyping statement $Gamma tack S <: T$ are defined as follows: the type $S$ and the bounds of type variables in $Gamma$ are negative occurrences.][子类型陈述 $Gamma tack S <: T$ 中的正出现与负出现定义如下：类型 $S$ 以及 $Gamma$ 中各类型变量的上界都是负出现。]

#bi[The type $T$ is a positive occurrence. #h(1fr) □][类型 $T$ 是正出现。#h(1fr) □]

#p2[The words “positive” and “negative” come from logic.][「正」与「负」这两个词来自逻辑学。]

#bi[According to the well-known Curry-Howard correspondence between propositions and types (§9.4), the type $S -> T$ corresponds to the logical proposition $S arrow.r.double T$, which, by the definition of logical implication, is equivalent to $not S or T$.][根据众所周知的命题与类型之间的 Curry-Howard 对应（§9.4），类型 $S -> T$ 对应于逻辑命题 $S arrow.r.double T$，而按逻辑蕴涵的定义，它等价于 $not S or T$。]

#bi[The subproposition $S$ here is obviously in a “negative” position—that is, inside of an odd number of negations—if and only if the whole implication appears inside an even number of negations.][这里的子命题 $S$ 显然处于「负」位置——也就是处于奇数个否定之内——当且仅当整个蕴涵出现在偶数个否定之内。]

#bi[Note that a positive occurrence in $T$ corresponds to a negative occurrence in $not T$.][注意，$T$ 中的正出现对应于 $not T$ 中的负出现。]

#thm("Fact", "事实", "28.5.4", "", "")

#bi[If $X$ occurs only positively in $S$ and negatively in $T$, then $X <: U tack S <: T$ iff $tack [X |-> U] S <: [X |-> U] T$. #h(1fr) □][若 $X$ 在 $S$ 中只正出现、在 $T$ 中负出现，则 $X <: U tack S <: T$ 当且仅当 $tack [X |-> U] S <: [X |-> U] T$。#h(1fr) □]

#bi[*Proof:* Exercise [« «]. #h(1fr) □][*证明：*见练习 [« «]。#h(1fr) □]

#p2[Now, let $T$ be the following type][现在，令 $T$ 为如下类型]

#rule-box(
  premises: (),
  conclusion: (([$T = forall X_0 <: "Top" . forall X_1 <: "Top" . forall X_2 <: "Top" . not (forall Y_0 <: X_0 . forall Y_1 <: X_1 . forall Y_2 <: X_2 . not X_0)$],),),
)

#bi[and consider the subtyping statement][并考虑子类型陈述]

#rule-box(
  premises: (),
  conclusion: (([#text(size: 7.1pt)[$tack_(triangle.t) T <: forall X_0 <: T . forall X_1 <: bold(P) . forall X_2 <: bold(Q) . not (forall Y_0 <: "Top" . forall Y_1 <: "Top" . forall Y_2 <: "Top" . not (forall Z_0 <: Y_0 . forall Z_1 <: Y_2 . forall Z_2 <: Y_1 . U))$]],),),
)

#p2[We can think of this statement as a description of the state of a simple computer.][我们可以把这个陈述看作对一台简单计算机状态的描述。]

#bi[The variables $X_1$ and $X_2$ are the “registers” of this machine.][变量 $X_1$ 与 $X_2$ 是这台机器的「寄存器」。]

#bi[Their current contents are the types $P$ and $Q$.][它们当前的内容是类型 $P$ 与 $Q$。]

#bi[The “instruction stream” of the machine is the third line: the first instruction is encoded in the bounds ($Y_2$ and $Y_1$—note their order) of the variables $Z_1$ and $Z_2$, and the unspecified type $U$ is the remaining instructions in the program.][机器的「指令流」是第三行：第一条指令编码在变量 $Z_1$ 与 $Z_2$ 的上界（$Y_2$ 与 $Y_1$——注意它们的次序）中，而未指定的类型 $U$ 是程序中其余的指令。]

#bi[The type $T$, the nested negations, and the bound variables $X_0$ and $Y_0$ here play much the same role as their counterparts in the simpler example above: they allow us to “turn the crank” and get back to a subgoal of the same shape as the original goal.][这里的类型 $T$、层层嵌套的否定，以及约束变量 $X_0$ 与 $Y_0$，所起的作用与上面那个简单例子中的对应物大致相同：它们使我们能「转动曲柄」，回到一个与原来目标形状相同的子目标。]

#bi[One turn of the crank will correspond to one cycle of our machine.][转动一次曲柄，就对应我们这台机器的一个周期。]

#p2[In this example, the instruction at the front of the instruction stream encodes the command “switch the contents of registers 1 and 2.”][在这个例子中，指令流最前面的那条指令编码了命令「交换寄存器 1 与 2 的内容」。]

#bi[To see this, we use the two facts stated above to calculate as follows. (The values $P$ and $Q$ in the two registers are highlighted, to make them easier to follow.)][为看清这一点，我们用上面陈述的两条事实作如下计算。（两个寄存器中的值 $P$ 与 $Q$ 被突出显示，以便于跟踪。）]

#rule-box(
  premises: (),
  conclusion: (
    ([#text(size: 8.0pt)[$tack_(triangle.t) T <: forall X_0 <: T . forall X_1 <: P . forall X_2 <: Q . not (forall Y_0 <: "Top" . forall Y_1 <: "Top" . forall Y_2 <: "Top" . not (forall Z_0 <: Y_0 . forall Z_1 <: Y_2 . forall Z_2 <: Y_1 . U))$]],),
    ([#text(size: 7.1pt)[$"iff" space tack_(triangle.t) not (forall Y_0 <: T . forall Y_1 <: bold(P) . forall Y_2 <: bold(Q) . not T) <: not (forall Y_0 <: "Top" . forall Y_1 <: "Top" . forall Y_2 <: "Top" . not (forall Z_0 <: Y_0 . forall Z_1 <: Y_2 . forall Z_2 <: Y_1 . U)) space "by Fact 28.5.4"$]],),
    ([#text(size: 7.1pt)[$"iff" space tack_(triangle.t) (forall Y_0 <: "Top" . forall Y_1 <: "Top" . forall Y_2 <: "Top" . not (forall Z_0 <: Y_0 . forall Z_1 <: Y_2 . forall Z_2 <: Y_1 . U)) <: (forall Y_0 <: T . forall Y_1 <: bold(P) . forall Y_2 <: bold(Q) . not T) space "by Fact 28.5.2"$]],),
    ([#text(size: 7.1pt)[$"iff" space tack_(triangle.t) not (forall Z_0 <: T . forall Z_1 <: bold(Q) . forall Z_2 <: bold(P) . U) <: not T space "by Fact 28.5.4"$]],),
    ([#text(size: 7.1pt)[$"iff" space tack_(triangle.t) T <: (forall Z_0 <: T . forall Z_1 <: bold(Q) . forall Z_2 <: bold(P) . U) space "by Fact 28.5.2"$]],),
  ),
)

#p2[Note that, at the end of the derivation, not only have the values $P$ and $Q$ switched places, but the instruction that caused this to happen has been used up in the process, leaving $U$ at the front of the instruction stream to be “executed” next.][注意，在推导结束时，不仅值 $P$ 与 $Q$ 互换了位置，造成这一点的指令本身也在过程中被用掉了，从而把 $U$ 留在指令流的最前面，等待下一次「执行」。]

#bi[By choosing a value of $U$ that begins in the same way as the instruction we just executed][只要选取一个开头与我们刚执行的指令相同的 $U$，即]

#rule-box(
  premises: (),
  conclusion: (([$U = not (forall Y_0 <: "Top" . forall Y_1 <: "Top" . forall Y_2 <: "Top" . not (forall Z_0 <: Y_0 . forall Z_1 <: Y_2 . forall Z_2 <: Y_1 . U'))$],),),
)

#bi[we can perform another swap and return the registers to their original state before continuing with $U'$.][我们就能再做一次交换，让寄存器回到原来的状态，然后继续执行 $U'$。]

#bi[Alternatively, we can choose other values for $U$ that cause different sorts of behavior.][或者，我们可以为 $U$ 选取会引起不同行为的其他值。]

#bi[For example, if][例如，若]

#rule-box(
  premises: (),
  conclusion: (([$U = not (forall Y_0 <: "Top" . forall Y_1 <: "Top" . forall Y_2 <: "Top" . not (forall Z_0 <: Y_0 . forall Z_1 <: Y_1 . forall Z_2 <: Y_2 . Y_1))$],),),
)

#bi[then, on the next cycle of the machine, the current value of register 1, i.e., $Q$, will appear in the position of $U$—in effect, performing an “indirect branch” through register 1 to the stream of instructions represented by $Q$.][那么在机器的下一个周期，寄存器 1 的当前值（即 $Q$）就会出现在 $U$ 的位置上——实际上就是通过寄存器 1 做一次「间接分支」，跳转到由 $Q$ 表示的指令流。]

#bi[Conditional constructs and arithmetic (successor, predecessor, and zero-test) can be encoded using a generalization of this trick.][条件构造与算术（后继、前驱与零测试）可以用这一技巧的推广来编码。]

#p2[Putting all of this together, we arrive at a proof of undecidability via a reduction from two-counter machines—a simple variant on ordinary Turing machines, consisting of a finite control and two counters, each holding a natural number—to subtyping statements.][把这一切汇总起来，我们就得到一个不可判定性证明：把双计数器机器——普通图灵机的一种简单变体，由有限控制器与两个各存放一个自然数的计数器构成——归约到子类型陈述。]

#thm("Theorem", "定理", "28.5.5", [Pierce, 1994], [Pierce，1994])

#bi[For each two-counter machine $M$, there exists a subtyping statement $S(M)$ such that $S(M)$ is derivable in full $F_(<:)$ iff the execution of $M$ halts. #h(1fr) □][对每台双计数器机器 $M$，都存在一个子类型陈述 $S(M)$，使得 $S(M)$ 在完整 $F_(<:)$ 中可导出，当且仅当 $M$ 的执行会停机。#h(1fr) □]

#p2[Thus, if we could decide whether any subtype statement is provable, then we could also decide whether any given two-counter machine will eventually halt.][于是，若能判定任何子类型陈述是否可证，我们也就能够判定任何给定的双计数器机器是否最终停机。]

#bi[Since the halting problem for two-counter machines is undecidable (cf. Hopcroft and Ullman, 1979), so is the subtyping problem for full $F_(<:)$.][既然双计数器机器的停机问题不可判定（参见 Hopcroft 与 Ullman，1979），完整 $F_(<:)$ 的子类型问题也不可判定。]

#p2[We should emphasize, again, that the undecidability of the subtype relation does not imply that the semi-algorithm for subtyping developed in §28.4 is either unsound or incomplete.][我们应当再次强调，子类型关系的不可判定性并不意味着 §28.4 发展的子类型半算法不可靠或不完备。]

#bi[If the statement $Gamma tack S <: T$ is provable according to the declarative subtyping rules, then the algorithm will definitely terminate and yield true.][若陈述 $Gamma tack S <: T$ 按声明式子类型规则可证，则算法必定终止并返回真。]

#bi[If $Gamma tack S <: T$ is not provable according to the declarative subtyping rules, then the algorithm will either diverge or yield false.][若 $Gamma tack S <: T$ 按声明式子类型规则不可证，则算法要么发散，要么返回假。]

#bi[The point is that a given subtyping statement may fail to be provable from the algorithmic rules in two different ways: either by generating an infinite sequence of subgoals (meaning that there is no finite derivation with this conclusion) or else by leading to an obvious inconsistency like $"Top" <: S -> T$.][要点在于：一个给定的子类型陈述无法由算法化规则证明，可能有两种不同的方式：要么生成无穷的子目标序列（意味着不存在以该陈述为结论的有限推导），要么导向像 $"Top" <: S -> T$ 这样明显的不一致。]

#bi[The subtyping algorithm can detect one of these cases, but not the other.][子类型算法能够检测其中一种情形，却检测不了另一种。]

#p2[Does the undecidability of full $F_(<:)$ mean that the system is useless in practice?][完整 $F_(<:)$ 的不可判定性是否意味着这个系统在实践中毫无用处？]

#bi[Actually, it is generally held that the undecidability of $F_(<:)$ is not, per se, a terribly serious deficiency.][事实上，人们普遍认为，$F_(<:)$ 的不可判定性本身并不算一个非常严重的缺陷。]

#bi[For one thing, it has been shown (Ghelli, 1995) that, in order to cause the subtype checker to diverge, we must present it with a goal with three quite special properties, each one of which is difficult to imagine programmers creating by accident.][一则，已有工作（Ghelli，1995）表明，要使子类型检查器发散，我们必须给它一个具有三个相当特殊性质的目标，其中每一条都很难想象程序员会偶然造出。]

#bi[Also, there are a number of popular languages whose typechecking or type reconstruction problems are, in principle, either extremely expensive—like ML and Haskell, as we saw in §22.7—or even undecidable, like C++ and $lambda "Prolog"$ (Felty, Gunter, Hannan, Miller, Nadathur, and Scedrov, 1988).][另外，有不少流行语言的类型检查或类型重构问题原则上要么极其昂贵——如我们在 §22.7 所见的 ML 与 Haskell——要么甚至不可判定，如 C++ 与 $lambda "Prolog"$（Felty、Gunter、Hannan、Miller、Nadathur 与 Scedrov，1988）。]

#bi[In fact, experience has shown the lack of joins and meets mentioned in the following section (cf. Exercise 28.6.3) to be a significantly more problematic shortcoming of full $F_(<:)$ than its undecidability.][事实上，经验表明，下一节提到的并与交的缺失（参见练习 28.6.3）是完整 $F_(<:)$ 一个比其不可判定性严重得多的缺点。]

#bi[#text(weight: "bold")[Exercise 28.5.6 [« « « «]]: (1) Define a variant of full $F_(<:)$ with no $"Top"$ type but with both $X <: T$ and $X$ bindings for variables (i.e., with both bounded and unbounded quantification); this variant is called completely bounded quantification. (2) Show that the subtype relation for this system is decidable. (3) Does this restriction offer a satisfactory solution to the basic problems raised in this section? In particular, does it work for languages with additional features such as numbers, records, variants, etc.? #h(1fr) □][#text(weight: "bold")[练习 28.5.6 [« « « «]]：（1）定义完整 $F_(<:)$ 的一个变体：它没有 $"Top"$ 类型，但对变量既有 $X <: T$ 绑定也有 $X$ 绑定（即同时具有有界量化与无界量化）；这个变体称为完全有界量化。（2）证明该系统的子类型关系是可判定的。（3）这一限制是否为本节提出的基本问题提供了令人满意的解决办法？特别是，它对带有数字、记录、变体等附加特性的语言是否可行？#h(1fr) □]

#sec("28.6", [Joins and Meets], [并与交])

#p2[We saw in §16.3 that a desirable property of languages with subtyping is the existence of a join for every pair of types $S$ and $T$—that is, a type $J$ that is minimal among all the common supertypes of $S$ and $T$.][我们在 §16.3 看到，带子类型化的语言有一个值得向往的性质：每一对类型 $S$ 与 $T$ 都有并——也就是存在一个类型 $J$，它在 $S$ 与 $T$ 的所有公共超类型中最小。]

#bi[We show in this section that the subtype relation of kernel $F_(<:)$ does indeed have a join for every $S$ and $T$, as well as a meet for every $S$ and $T$ with at least one subtype in common, by giving algorithms for calculating them.][本节我们通过给出计算它们的算法，说明核心 $F_(<:)$ 的子类型关系确实对每一对 $S$ 与 $T$ 都有并，并且对每一对至少有一个公共子类型的 $S$ 与 $T$ 都有交。]

#bi[(On the other hand, both of these properties fail for full $F_(<:)$; see Exercise 28.6.3.)][（另一方面，这两条性质在完整 $F_(<:)$ 中都不成立；参见练习 28.6.3。）]

#fig("assets/fig/fig_p454_0.png", [Figure 28-5: Join and meet algorithms for kernel $F_(<:)$], [图 28-5：核心 $F_(<:)$ 的并与交算法], 100)

#p2[We write $Gamma tack S or T = J$ for “$J$ is the join of $S$ and $T$ in context $Gamma$” and $Gamma tack S and T = M$ for “$M$ is the meet of $S$ and $T$ in $Gamma$.”][我们写作 $Gamma tack S or T = J$ 表示「$J$ 是 $S$ 与 $T$ 在类型上下文 $Gamma$ 中的并」，写作 $Gamma tack S and T = M$ 表示「$M$ 是 $S$ 与 $T$ 在 $Gamma$ 中的交」。]

#bi[The algorithms for calculating these relations are defined simultaneously, in Figure 28-5.][计算这两个关系的算法在图 28-5 中同时定义。]

#bi[Note that some of the cases in each definition overlap; to read the definitions as deterministic algorithms, we stipulate that the first clause that applies is always chosen.][注意，每个定义中的某些情形彼此重叠；为把这些定义读作确定性算法，我们规定总是选取第一条适用的子句。]

#p2[It is easy to check that $or$ and $and$ are total functions, in the sense that $or$ always returns a type and $and$ either returns a type or fails.][容易验证，$or$ 与 $and$ 都是全函数：$or$ 总是返回一个类型，而 $and$ 或者返回一个类型，或者失败。]

#bi[We just observe that the total weight (cf. Definition 28.3.4) of $S$ and $T$ with respect to $Gamma$ is always reduced in recursive calls.][我们只需观察到，$S$ 与 $T$ 相对于 $Gamma$ 的总权（参见定义 28.3.4）在递归调用中总是减小。]

#p2[Now let us verify that these definitions actually calculate joins and meets.][现在让我们验证这些定义确实计算出了并与交。]

#bi[The argument is divided into two parts: Proposition 28.6.1 shows that the calculated join is an upper bound of $S$ and $T$ and the meet (when it exists) is a lower bound; Proposition 28.6.2 then shows that the calculated join is less than every common upper bound of $S$ and $T$ and that the meet is greater than every common lower bound (and exists whenever $S$ and $T$ have a common lower bound).][论证分为两部分：命题 28.6.1 说明算出的并是 $S$ 与 $T$ 的上界，而交（当它存在时）是下界；命题 28.6.2 继而说明算出的并小于 $S$ 与 $T$ 的每个公共上界，而交大于每个公共下界（并且只要 $S$ 与 $T$ 有公共下界就存在）。]

#thm("Proposition", "命题", "28.6.1", "", "")

#bi[(1) If $Gamma tack S or T = J$, then $Gamma tack S <: J$ and $Gamma tack T <: J$. (2) If $Gamma tack S and T = M$, then $Gamma tack M <: S$ and $Gamma tack M <: T$. #h(1fr) □][（1）若 $Gamma tack S or T = J$，则 $Gamma tack S <: J$ 且 $Gamma tack T <: J$。（2）若 $Gamma tack S and T = M$，则 $Gamma tack M <: S$ 且 $Gamma tack M <: T$。#h(1fr) □]

#bi[*Proof:* By a straightforward induction on the size of a derivation of $Gamma tack S or T = J$ or $Gamma tack S and T = M$ (i.e., the number of recursive calls needed to calculate $J$ or $M$). #h(1fr) □][*证明：*对 $Gamma tack S or T = J$ 或 $Gamma tack S and T = M$ 的推导规模（即算出 $J$ 或 $M$ 所需的递归调用次数）作直接归纳。#h(1fr) □]

#thm("Proposition", "命题", "28.6.2", "", "")

#bi[(1) If $Gamma tack S <: V$ and $Gamma tack T <: V$, then $Gamma tack S or T = J$ for some $J$ with $Gamma tack J <: V$. (2) If $Gamma tack L <: S$ and $Gamma tack L <: T$, then $Gamma tack S and T = M$ for some $M$ with $Gamma tack L <: M$. #h(1fr) □][（1）若 $Gamma tack S <: V$ 且 $Gamma tack T <: V$，则对某个 $J$ 有 $Gamma tack S or T = J$，且 $Gamma tack J <: V$。（2）若 $Gamma tack L <: S$ 且 $Gamma tack L <: T$，则对某个 $M$ 有 $Gamma tack S and T = M$，且 $Gamma tack L <: M$。#h(1fr) □]

#bi[*Proof:* It is easiest to prove the two parts by simultaneous induction on the total sizes of algorithmic derivations of $Gamma tack_(triangle.t) S <: V$ and $Gamma tack_(triangle.t) T <: V$ for part 1 and of $Gamma tack_(triangle.t) L <: S$ and $Gamma tack_(triangle.t) L <: T$ for part 2.][*证明：*最容易的办法是对第 1 部分中 $Gamma tack_(triangle.t) S <: V$ 与 $Gamma tack_(triangle.t) T <: V$ 的算法化推导、以及第 2 部分中 $Gamma tack_(triangle.t) L <: S$ 与 $Gamma tack_(triangle.t) L <: T$ 的算法化推导的总规模作同时归纳。]

#bi[(Theorem 28.3.3 assures us that these algorithmic counterparts of the given derivations always exist.)][（定理 28.3.3 向我们保证，这些给定推导的算法化对应物总是存在的。）]

#bi[1. If either of the two derivations is an instance of $"SA-Top"$, then $V = "Top"$ and the desired result, $Gamma tack J <: V$, is immediate.][1. 若两个推导之一是 $"SA-Top"$ 的实例，则 $V = "Top"$，所需结论 $Gamma tack J <: V$ 立即成立。]

#bi[If the derivation of $Gamma tack_(triangle.t) T <: V$ is an instance of $"SA-Refl-TVar"$, then $T = V$.][若 $Gamma tack_(triangle.t) T <: V$ 的推导是 $"SA-Refl-TVar"$ 的实例，则 $T = V$。]

#bi[But then the first given derivation tells us that $Gamma tack S <: V = T$, so the first clause in the definition of the join applies, giving us $Gamma tack S or T = T$ and satisfying the requirements.][但此时第一个给定推导告诉我们 $Gamma tack S <: V = T$，于是并的定义中的第一条子句适用，给出 $Gamma tack S or T = T$，满足要求。]

#bi[Similarly, if the derivation of $Gamma tack_(triangle.t) S <: V$ is an instance of $"SA-Refl-TVar"$, then $S = V$.][类似地，若 $Gamma tack_(triangle.t) S <: V$ 的推导是 $"SA-Refl-TVar"$ 的实例，则 $S = V$。]

#bi[But then the second given derivation tells us that $Gamma tack T <: V = S$, so the second clause in the definition of the join applies, giving us $Gamma tack S or T = S$ and again satisfying the requirements.][但此时第二个给定推导告诉我们 $Gamma tack T <: V = S$，于是并的定义中的第二条子句适用，给出 $Gamma tack S or T = S$，同样满足要求。]

#bi[If the derivation of $Gamma tack_(triangle.t) S <: V$ ends with an instance of $"SA-Trans-TVar"$, then we have $S = X$ with $X <: U in Gamma$ and a subderivation of $Gamma tack_(triangle.t) U <: V$.][若 $Gamma tack_(triangle.t) S <: V$ 的推导以 $"SA-Trans-TVar"$ 的实例结尾，则 $S = X$，且 $X <: U in Gamma$，并有一个 $Gamma tack_(triangle.t) U <: V$ 的子推导。]

#bi[The third clause in the definition of the join gives us $Gamma tack S or T = J$, and the induction hypothesis yields $Gamma tack J <: V$.][并的定义中的第三条子句给出 $Gamma tack S or T = J$，而归纳假设给出 $Gamma tack J <: V$。]

#bi[Similarly if the derivation of $Gamma tack_(triangle.t) T <: V$ ends with $"SA-Trans-TVar"$.][若 $Gamma tack_(triangle.t) T <: V$ 的推导以 $"SA-Trans-TVar"$ 结尾，情况类似。]

#bi[It is now easy to check, from the form of the algorithmic subtyping rules, that the only remaining possibilities are that both of the given derivations end with either $"SA-Arrow"$ or $"SA-All"$.][现在容易从算法化子类型规则的形式看出，剩下的唯一可能就是两个给定推导都以 $"SA-Arrow"$ 或都以 $"SA-All"$ 结尾。]

#bi[If both end with $"SA-Arrow"$, then we have $S = S_1 -> S_2$, $T = T_1 -> T_2$, and $V = V_1 -> V_2$, with $Gamma tack_(triangle.t) V_1 <: S_1$, $Gamma tack_(triangle.t) S_2 <: V_2$, $Gamma tack_(triangle.t) V_1 <: T_1$, and $Gamma tack_(triangle.t) T_2 <: V_2$.][若两者都以 $"SA-Arrow"$ 结尾，则 $S = S_1 -> S_2$、$T = T_1 -> T_2$、$V = V_1 -> V_2$，并有 $Gamma tack_(triangle.t) V_1 <: S_1$、$Gamma tack_(triangle.t) S_2 <: V_2$、$Gamma tack_(triangle.t) V_1 <: T_1$ 与 $Gamma tack_(triangle.t) T_2 <: V_2$。]

#bi[By part (2) of the induction hypothesis, $Gamma tack S_1 and T_1 = M_1$ for some $M_1$ with $Gamma tack V_1 <: M_1$, and by part (1), $Gamma tack S_2 or T_2 = J_2$ for some $J_2$ with $Gamma tack J_2 <: V_2$.][由归纳假设的第（2）部分，对某个 $M_1$ 有 $Gamma tack S_1 and T_1 = M_1$，且 $Gamma tack V_1 <: M_1$；由第（1）部分，对某个 $J_2$ 有 $Gamma tack S_2 or T_2 = J_2$，且 $Gamma tack J_2 <: V_2$。]

#bi[The fifth clause in the definition of joins gives us $Gamma tack S_1 -> S_2 or T_1 -> T_2 = M_1 -> J_2$, and we obtain $Gamma tack M_1 -> J_2 <: V_1 -> V_2$ by $"S-Arrow"$.][并的定义中的第五条子句给出 $Gamma tack S_1 -> S_2 or T_1 -> T_2 = M_1 -> J_2$，再由 $"S-Arrow"$ 得到 $Gamma tack M_1 -> J_2 <: V_1 -> V_2$。]

#bi[Finally, if both of the given derivations end with $"SA-All"$, then we have $S = forall X <: U_1 . S_2$, $T = forall X <: U_1 . T_2$, and $V = forall X <: U_1 . V_2$, with $Gamma, X <: U_1 tack_(triangle.t) S_2 <: V_2$ and $Gamma, X <: U_1 tack_(triangle.t) T_2 <: V_2$.][最后，若两个给定推导都以 $"SA-All"$ 结尾，则 $S = forall X <: U_1 . S_2$、$T = forall X <: U_1 . T_2$、$V = forall X <: U_1 . V_2$，并有 $Gamma, X <: U_1 tack_(triangle.t) S_2 <: V_2$ 与 $Gamma, X <: U_1 tack_(triangle.t) T_2 <: V_2$。]

#bi[By part (1) of the induction hypothesis, $Gamma, X <: U_1 tack S_2 or T_2 = J_2$ with $Gamma, X <: U_1 tack J_2 <: V_2$.][由归纳假设的第（1）部分，$Gamma, X <: U_1 tack S_2 or T_2 = J_2$，且 $Gamma, X <: U_1 tack J_2 <: V_2$。]

#bi[The sixth clause in the definition of joins gives us $J = forall X <: U_1 . J_2$, and we obtain $Gamma tack forall X <: U_1 . J_2 <: forall X <: U_1 . V_2$ by $"S-All"$.][并的定义中的第六条子句给出 $J = forall X <: U_1 . J_2$，再由 $"S-All"$ 得到 $Gamma tack forall X <: U_1 . J_2 <: forall X <: U_1 . V_2$。]

#bi[2. If the derivation of $Gamma tack_(triangle.t) L <: T$ ends in $"SA-Top"$, then $T$ is $"Top"$, so $Gamma tack S <: T$ and, from the first clause of the definition of the meet, $Gamma tack S and T = S$.][2. 若 $Gamma tack_(triangle.t) L <: T$ 的推导以 $"SA-Top"$ 结尾，则 $T$ 是 $"Top"$，于是 $Gamma tack S <: T$，并由交的定义的第一条子句得 $Gamma tack S and T = S$。]

#bi[But, from the other given derivation, we know that $Gamma tack L <: S$, so we are finished.][但由另一个给定推导我们知道 $Gamma tack L <: S$，于是完成。]

#bi[Similarly if the derivation of $Gamma tack_(triangle.t) L <: S$ ends in $"SA-Top"$.][若 $Gamma tack_(triangle.t) L <: S$ 的推导以 $"SA-Top"$ 结尾，情况类似。]

#bi[If the derivation of $Gamma tack_(triangle.t) L <: S$ ends in $"SA-Refl-TVar"$, then $L = S$ and the other given derivation tells us $Gamma tack L = S <: T$, from which the definition of the meet yields $Gamma tack S and T = S$ and we are done.][若 $Gamma tack_(triangle.t) L <: S$ 的推导以 $"SA-Refl-TVar"$ 结尾，则 $L = S$，而另一个给定推导告诉我们 $Gamma tack L = S <: T$，由此交的定义给出 $Gamma tack S and T = S$，于是完成。]

#bi[Similarly if the derivation of $Gamma tack_(triangle.t) L <: T$ ends in $"SA-Refl-TVar"$.][若 $Gamma tack_(triangle.t) L <: T$ 的推导以 $"SA-Refl-TVar"$ 结尾，情况类似。]

#bi[The only remaining possibilities are that both of the given derivations end with $"SA-Trans-TVar"$, $"SA-Arrow"$, or $"SA-All"$.][剩下的唯一可能就是两个给定推导都以 $"SA-Trans-TVar"$、$"SA-Arrow"$ 或 $"SA-All"$ 结尾。]

#bi[If both derivations end with $"SA-Trans-TVar"$, then we have $L = X$ with $X <: U in Gamma$ and two subderivations $Gamma tack_(triangle.t) U <: S$ and $Gamma tack_(triangle.t) U <: T$.][若两个推导都以 $"SA-Trans-TVar"$ 结尾，则 $L = X$，且 $X <: U in Gamma$，并有两个子推导 $Gamma tack_(triangle.t) U <: S$ 与 $Gamma tack_(triangle.t) U <: T$。]

#bi[By part (2) of the induction hypothesis, $Gamma tack_(triangle.t) U <: M$, from which we obtain $Gamma tack L <: M$ from $"S-TVar"$ and transitivity.][由归纳假设的第（2）部分得 $Gamma tack_(triangle.t) U <: M$，再由 $"S-TVar"$ 与传递性得到 $Gamma tack L <: M$。]

#bi[If both derivations end with $"SA-Arrow"$, then we have $S = S_1 -> S_2$, $T = T_1 -> T_2$, and $L = L_1 -> L_2$, with $Gamma tack_(triangle.t) S_1 <: L_1$, $Gamma tack_(triangle.t) L_1 <: S_1$, $Gamma tack_(triangle.t) T_1 <: L_1$, and $Gamma tack_(triangle.t) L_1 <: T_1$.][若两个推导都以 $"SA-Arrow"$ 结尾，则 $S = S_1 -> S_2$、$T = T_1 -> T_2$、$L = L_1 -> L_2$，并有 $Gamma tack_(triangle.t) S_1 <: L_1$、$Gamma tack_(triangle.t) L_1 <: S_1$、$Gamma tack_(triangle.t) T_1 <: L_1$ 与 $Gamma tack_(triangle.t) L_1 <: T_1$。]

#bi[By part (1) of the induction hypothesis, $Gamma tack S_1 or T_1 = J_1$ for some $J_1$ with $Gamma tack J_1 <: L_1$, and by part (2), $Gamma tack S_2 and T_2 = M_2$ for some $M_2$ with $Gamma tack L_2 <: M_2$.][由归纳假设的第（1）部分，对某个 $J_1$ 有 $Gamma tack S_1 or T_1 = J_1$，且 $Gamma tack J_1 <: L_1$；由第（2）部分，对某个 $M_2$ 有 $Gamma tack S_2 and T_2 = M_2$，且 $Gamma tack L_2 <: M_2$。]

#bi[The definition of meets tells us that $Gamma tack S_1 -> S_2 and T_1 -> T_2 = J_1 -> M_2$, and we obtain $Gamma tack L_1 -> L_2 <: J_1 -> M_2$ by $"S-Arrow"$.][交的定义告诉我们 $Gamma tack S_1 -> S_2 and T_1 -> T_2 = J_1 -> M_2$，再由 $"S-Arrow"$ 得到 $Gamma tack L_1 -> L_2 <: J_1 -> M_2$。]

#bi[The case where both derivations end with $"SA-All"$ is similar. #h(1fr) □][两个推导都以 $"SA-All"$ 结尾的情形类似。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 28.6.3 [Recommended, « « «]]: Consider the pair of types (due to Ghelli, 1990) $S$ and $T$, and the context $Gamma$:][#text(weight: "bold")[练习 28.6.3［推荐，« « «］]：考虑下面这对类型（来自 Ghelli，1990）$S$ 与 $T$，以及类型上下文 $Gamma$：]

#rule-box(
  premises: (),
  conclusion: (
    ([$S = forall X <: Y -> Z . Y -> Z$],),
    ([$T = forall X <: Y' -> Z' . Y' -> Z'$],),
    ([$Gamma = Y <: "Top", Z <: "Top", Y' <: Y, Z' <: Z$],),
  ),
)

#bi[(1) In full $F_(<:)$, how many types are there that are subtypes of both $S$ and $T$ under $Gamma$? (2) Show that, in full $F_(<:)$, the types $S$ and $T$ have no meet under $Gamma$. (3) Find a pair of types that has no join under $Gamma$ in full $F_(<:)$. #h(1fr) □][（1）在完整 $F_(<:)$ 中，在 $Gamma$ 下同时是 $S$ 与 $T$ 之子类型的类型有多少个？（2）证明在完整 $F_(<:)$ 中，类型 $S$ 与 $T$ 在 $Gamma$ 下没有交。（3）找出一对在完整 $F_(<:)$ 中于 $Gamma$ 下没有并的类型。#h(1fr) □]

#sec("28.7", [Bounded Existentials], [有界存在类型])

#p2[To extend the kernel $F_(<:)$ typechecking algorithm to a language with existential types, we must deal with one additional subtlety.][要把核心 $F_(<:)$ 的类型检查算法推广到带存在类型的语言，我们还必须处理一个额外的微妙之处。]

#bi[Recall the declarative elimination rule for existentials:][回忆存在类型的声明式消去规则：]

#rule-box(
  label: "T-Unpack",
  premises: (
    ([$Gamma tack t_1 : {exists X <: T_(11), T_(12)}$],),
    ([$Gamma, X <: T_(11), x : T_(12) tack t_2 : T_2$],),
  ),
  conclusion: (([$Gamma tack "let" {X, x} = t_1 "in" t_2 : T_2$],),),
)

#p2[In §24-1 we remarked that the type variable $X$ appears in the context in which $t_2$'s type is calculated in the second premise but not in the context of the rule's conclusion.][在 §24-1 中我们曾指出，类型变量 $X$ 出现在第二个前提里计算 $t_2$ 之类型所用的类型上下文中，却不出现在该规则结论的类型上下文中。]

#bi[This means that the type $T_2$ must not contain $X$ free, since any free occurrences of $X$ will be out of scope in the conclusion.][这意味着类型 $T_2$ 不能自由地包含 $X$，因为 $X$ 的任何自由出现到了结论中都会超出作用域。]

#bi[This point was discussed in more detail in §25.5, where we observed that the change in the context from premise to conclusion corresponds to a negative shift of variable indices in $T_2$, when we represent types in the nameless deBruijn format; this shift will fail if $T_2$ happens to contain $X$ free.][这一点在 §25.5 中有更详细的讨论：当我们用无名的 de Bruijn 格式表示类型时，类型上下文从前提变为结论，对应于 $T_2$ 中变量索引的一次负向移位；若 $T_2$ 恰好自由地包含 $X$，这次移位就会失败。]

#p2[What are the implications of this observation for a minimal typing algorithm for a language with existentials?][这一观察对带存在类型的语言的最小定型算法意味着什么？]

#bi[In particular, what should we do with an expression like $t = "let" {X, x} = p "in" x$, where $p$ has type ${exists X, "Nat" -> X}$?][特别地，对于像 $t = "let" {X, x} = p "in" x$ 这样的表达式（其中 $p$ 具有类型 ${exists X, "Nat" -> X}$），我们该怎么办？]

#bi[The most natural type of the body $x$ is $"Nat" -> X$, which mentions the bound variable $X$.][类型体 $x$ 最自然的类型是 $"Nat" -> X$，它提到了约束变量 $X$。]

#bi[However, according to the declarative typing relation (with the subsumption rule), $x$ also has the types $"Nat" -> "Top"$ and $"Top"$.][然而按声明式定型关系（连同包含规则），$x$ 也具有类型 $"Nat" -> "Top"$ 与 $"Top"$。]

#bi[Since neither of these mentions $X$, the whole term $t$ can legally be assigned the types $"Nat" -> "Top"$ and $"Top"$ in the declarative system.][由于这两个类型都不提及 $X$，在声明式系统中整个项 $t$ 可以被合法地赋予类型 $"Nat" -> "Top"$ 与 $"Top"$。]

#bi[More generally, we are always free to promote the body of an unpacking expression to any type that does not involve the bound type variable $X$ and then apply $"T-Unpack"$.][更一般地，我们总可以把解包表达式的类型体提升为任何不涉及被绑定的类型变量 $X$ 的类型，然后再应用 $"T-Unpack"$。]

#bi[So, if we want our minimal typing algorithm to be complete, it should not simply fail when it encounters an unpacking expression where the minimal type $T_2$ of the body contains a free occurrence of the bound variable $X$.][因此，若希望最小定型算法是完备的，它在遇到类型体的最小类型 $T_2$ 含有被绑定的变量 $X$ 的自由出现的解包表达式时，就不应简单地失败。]

#bi[Instead, it should try to promote $T_2$ to some supertype that does not mention $X$.][而应当试着把 $T_2$ 提升为某个不提及 $X$ 的超类型。]

#bi[The key observation that we need to make this work is that the set of $X$-free supertypes of a given type always has a minimal element, as the following exercise (whose solution is due to Ghelli and Pierce, 1998) shows.][使这一做法可行的关键观察是：给定类型的所有不含 $X$ 的超类型构成的集合总有最小元，如下面的练习（其解答归功于 Ghelli 与 Pierce，1998）所示。]

#bi[#text(weight: "bold")[Exercise 28.7.1 [« « «]]: Give an algorithm for calculating, in kernel $F_(<:)$ with bounded existentials, the minimal $X$-free supertype of a given type $T$ with respect to a context $Gamma$, written $R_(X, Gamma)(T)$. #h(1fr) □][#text(weight: "bold")[练习 28.7.1 [« « «]]：在带上有界存在类型的核心 $F_(<:)$ 中，给出一个算法，计算给定类型 $T$ 相对于类型上下文 $Gamma$ 的最小不含 $X$ 的超类型，记作 $R_(X, Gamma)(T)$。#h(1fr) □]

#p2[The algorithmic typing rule for existential elimination can now be written like this:][存在类型消去的算法化定型规则现在可以写成这样：]

#rule-box(
  label: "TA-Unpack",
  premises: (
    ([$Gamma tack_(triangle.t) t_1 : T_1$], [$Gamma tack_(triangle.t) T_1 arrow.t.double {exists X <: T_(11), T_(12)}$]),
    ([$Gamma, X <: T_(11), x : T_(12) tack_(triangle.t) t_2 : T_2$], [$R_(X, (Gamma, X <: T_(11), x : T_(12)))(T_2) = T'_2$]),
  ),
  conclusion: (([$Gamma tack_(triangle.t) "let" {X, x} = t_1 "in" t_2 : T'_2$],),),
)

#p2[For full $F_(<:)$ with bounded existentials, the situation is more problematic, as might be expected.][对带上有界存在类型的完整 $F_(<:)$，情况如预料的那样更为棘手。]

#bi[Ghelli and Pierce (1998) give an example of a type $T$, a context $Gamma$, and a variable $X$ such that the set of $X$-free supertypes of $T$ under $Gamma$ has no minimal element.][Ghelli 与 Pierce（1998）给出了一个类型 $T$、一个类型上下文 $Gamma$ 与一个变量 $X$ 的例子，使得在 $Gamma$ 下 $T$ 的所有不含 $X$ 的超类型构成的集合没有最小元。]

#bi[It immediately follows that the typing relation for this system lacks minimal types.][由此立即得知，该系统的定型关系没有最小类型。]

#bi[#text(weight: "bold")[Exercise 28.7.2 [« « «]]: Show that the subtyping relation for a variant of full $F_(<:)$ with just bounded existential types (no universal types) is also undecidable. #h(1fr) □][#text(weight: "bold")[练习 28.7.2 [« « «]]：证明完整 $F_(<:)$ 的一个只含有界存在类型（不含全称类型）的变体，其子类型关系也是不可判定的。#h(1fr) □]

#sec("28.8", [Bounded Quantification and the Bottom Type], [有界量化与底类型])

#p2[The addition of a minimal Bot type (§15.4) somewhat complicates the metatheoretic properties of $F_(<:)$.][加入最小类型 Bot（§15.4）会在一定程度上使 $F_(<:)$ 的元理论性质变得复杂。]

#bi[The reason for this is that, in a type of the form $forall X <: "Bot" . T$, the variable $X$ is actually a synonym for $"Bot"$ inside $T$, since $X$ is a subtype of $"Bot"$ by assumption and $"Bot"$ is a subtype of $X$ by the rule $"S-Bot"$.][原因在于，在形如 $forall X <: "Bot" . T$ 的类型中，变量 $X$ 在 $T$ 内部实际上是 $"Bot"$ 的同义词，因为按假设 $X$ 是 $"Bot"$ 的子类型，而由规则 $"S-Bot"$，$"Bot"$ 又是 $X$ 的子类型。]

#bi[This, in turn, means that pairs of types such as $forall X <: "Bot" . X -> X$ and $forall X <: "Bot" . "Bot" -> "Bot"$ are equivalent in the subtype relation, even though they are not syntactically identical.][这又意味着，像 $forall X <: "Bot" . X -> X$ 与 $forall X <: "Bot" . "Bot" -> "Bot"$ 这样的类型对在子类型关系中等价，尽管它们在语法上并不相同。]

#bi[Moreover, if the ambient context contains the assumptions $X <: "Bot"$ and $Y <: "Bot"$, then the types $X -> Y$ and $Y -> X$ are equivalent even though neither of them mentions $"Bot"$ explicitly.][此外，若外围类型上下文含有假设 $X <: "Bot"$ 与 $Y <: "Bot"$，那么类型 $X -> Y$ 与 $Y -> X$ 也等价，尽管二者都没有显式提及 $"Bot"$。]

#bi[Despite these difficulties, the essential properties of kernel $F_(<:)$ can still be established in the presence of Bot.][尽管有这些困难，核心 $F_(<:)$ 的本质性质在存在 Bot 的情况下仍可建立。]

#bi[Details can be found in Pierce (1997a).][细节可见 Pierce（1997a）。]