#import "../template.typ": *

// 附录 A：部分习题解答（第 1/4 部分）

#thm("Solution", "解答", "3.2.4", "", "")

#bi[$|S_(i+1)| = |S_i|^3 + |S_i| times 3 + 3$, and $|S_0| = 0$. So $|S_3| = 59439$.][$|S_(i+1)| = |S_i|^3 + |S_i| times 3 + 3$，且 $|S_0| = 0$。因此 $|S_3| = 59439$。]

#thm("Solution", "解答", "3.2.5", "", "")

#bi[A straightforward inductive proof does the trick. When $i = 0$, there is nothing to prove. Next, supposing that $i = j + 1$, for some $j >= 0$, and that $S_j subset.eq S_i$, we must show that $S_i subset.eq S_(i+1)$—that is, for any term $t in S_i$, we must show $t in S_(i+1)$. So suppose we have $t in S_i$. By the definition of $S_i$ as the union of three sets, we know that $t$ must have one of three forms:][一个直接的归纳证明即可奏效。当 $i = 0$ 时无需证明。其次，设 $i = j + 1$，其中 $j >= 0$，并假设 $S_j subset.eq S_i$，我们要证 $S_i subset.eq S_(i+1)$——也就是说，对任意项 $t in S_i$，要证 $t in S_(i+1)$。于是设 $t in S_i$。由 $S_i$ 定义为三个集合之并可知，$t$ 必具有下列三种形式之一：]

#bi[1. $t in { "true", "false", 0 }$. In this case, we obviously have $t in S_(i+1)$, by the definition of $S_(i+1)$.][1. $t in { "true", "false", 0 }$。此时由 $S_(i+1)$ 的定义显然有 $t in S_(i+1)$。]

#bi[2. $t = "succ" t_1$, $"pred" t_1$, or $"iszero" t_1$, where $t_1 in S_j$. Since $S_j subset.eq S_i$ by the induction hypothesis, we have $t_1 in S_i$, so $t in S_(i+1)$ by definition of $S_(i+1)$.][2. $t = "succ" t_1$、$"pred" t_1$ 或 $"iszero" t_1$，其中 $t_1 in S_j$。由归纳假设 $S_j subset.eq S_i$，故 $t_1 in S_i$，于是按 $S_(i+1)$ 的定义有 $t in S_(i+1)$。]

#bi[3. $t = "if" t_1 "then" t_2 "else" t_3$, where $t_1, t_2, t_3 in S_j$. Again, since $S_j subset.eq S_i$ by the induction hypothesis, we have $t in S_(i+1)$, by the definition of $S_(i+1)$.][3. $t = "if" t_1 "then" t_2 "else" t_3$，其中 $t_1, t_2, t_3 in S_j$。同样由归纳假设 $S_j subset.eq S_i$，按 $S_(i+1)$ 的定义有 $t in S_(i+1)$。]

#thm("Solution", "解答", "3.3.4", "", "")

#bi[(We give the argument just for the depth-induction principle; the others are similar.) We are told that, for each term $s$, if $P(r)$ for all $r$ with smaller depth than $s$, then $P(s)$; we must now prove that $P(s)$ holds for all $s$. Define a new predicate $Q$ on natural numbers as follows:][（我们只给出深度归纳原则的论证，其余原则类似。）已知：对每个项 $s$，若对所有深度小于 $s$ 的 $r$ 都有 $P(r)$，则 $P(s)$；现在要证对一切 $s$ 都有 $P(s)$。如下在自然数上定义一个新谓词 $Q$：]

#block(above: 0.4em, below: 0.4em, width: 100%)[
  #align(center)[$Q(n) = forall s "with" "depth"(s) = n . P(s)$]
]

#bi[Now use natural number induction (2.4.2) to prove that $Q(n)$ holds for all $n$.][现在用自然数归纳法（2.4.2）证明对一切 $n$，$Q(n)$ 成立。]

#thm("Solution", "解答", "3.5.5", "", "")

#bi[Suppose $P$ is a predicate on derivations of evaluation statements. If, for each derivation $D$,][设 $P$ 是关于求值陈述的推导的谓词。若对每个推导 $D$，]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    premises: ([given $P(C)$ for all immediate subderivations $C$],),
    conclusion: ([we can show $P(D)$],),
  )
]

#bi[then $P(D)$ holds for all $D$.][则对一切 $D$，$P(D)$ 成立。]

#thm("Solution", "解答", "3.5.10", "", "")

#bi[The multi-step evaluation relation is defined by the following rules:][多步求值关系由下列规则定义：]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    premises: ([$t -> t'$],),
    conclusion: ([$t ->^* t'$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    premises: (),
    conclusion: ([$t ->^* t$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    premises: ([$t ->^* t'$], [$t' ->^* t''$]),
    conclusion: ([$t ->^* t''$],),
  )
]

#thm("Solution", "解答", "3.5.13", "", "")

#bi[(1) 3.5.4 and 3.5.11 fail. 3.5.7, 3.5.8, and 3.5.12 remain valid. (2) Now just 3.5.4 fails; the rest remain valid.][（1）3.5.4 与 3.5.11 不再成立；3.5.7、3.5.8 与 3.5.12 仍然成立。（2）此时只有 3.5.4 不再成立，其余仍然成立。]

#bi[The interesting fact in the second part is that, even though single-step evaluation becomes nondeterministic in the presence of this rule, the final results of multi-step evaluation are still deterministic: all roads lead to Rome. Indeed, a rigorous proof of this fact is not very hard, though it is not as trivial as before. The main observation is that the single-step evaluation relation has the so-called diamond property:][第二部分的有趣之处在于：尽管加入这条规则后单步求值变得非确定，多步求值的最终结果却仍是确定的：条条大路通罗马。事实上，严格证明这一点并不很难，只是不像以前那样平凡。关键观察是：单步求值关系具有所谓的菱形性质：]

#thm("Lemma", "引理", "A.1", [Diamond Property], [菱形性质])

#bi[If $r -> s$ and $r -> t$, with $s != t$, then there is some term $u$ such that $s -> u$ and $t -> u$. #h(1fr) □][若 $r -> s$ 且 $r -> t$，且 $s != t$，则存在某个项 $u$ 使得 $s -> u$ 且 $t -> u$。#h(1fr) □]

#bi[*Proof:* From the evaluation rules, it is clear that this situation can arise only when $r$ has the form $"if" r_1 "then" r_2 "else" r_3$. We proceed by induction on the pair of derivations used to derive $r -> s$ and $r -> t$, with a case analysis on the final rules in both derivations.][*证明：*由求值规则可以清楚看出，这种情形只可能在 $r$ 形如 $"if" r_1 "then" r_2 "else" r_3$ 时出现。我们对用来导出 $r -> s$ 与 $r -> t$ 的那一对推导作归纳，并对两个推导中最后使用的规则作情形分析。]

#bi[*Case i:* Suppose $r -> s$ by $"E-IfTrue"$ and $r -> t$ by $"E-Funny2"$. Then, from the forms of these rules, we know that $s = r_2$ and that $t = "if" "true" "then" r'_2 "else" r_3$, where $r_2 -> r'_2$. But then choosing $u = r'_2$ gives us what we need, since we know that $s -> r'_2$ and we can see that $t -> r'_2$ by $"E-IfTrue"$.][*情形 i：*设 $r -> s$ 由 $"E-IfTrue"$ 导出，$r -> t$ 由 $"E-Funny2"$ 导出。则由这些规则的形式可知 $s = r_2$，且 $t = "if" "true" "then" r'_2 "else" r_3$，其中 $r_2 -> r'_2$。此时取 $u = r'_2$ 即得所需结论：已知 $s -> r'_2$，又由 $"E-IfTrue"$ 可见 $t -> r'_2$。]

#bi[*Case ii:* Suppose the final rule in the derivations of both $r -> s$ and $r -> t$ is $"E-If"$. By the form of $"E-If"$, we know $s$ must have the form $"if" r'_1 "then" r_2 "else" r_3$ and $t$ must have the form $"if" r''_1 "then" r_2 "else" r_3$, where $r_1 -> r'_1$ and $r_1 -> r''_1$. But then, by the induction hypothesis, there is some term $r'''_1$ with $r'_1 -> r'''_1$ and $r''_1 -> r'''_1$. We can complete the argument for this case by taking $u = "if" r'''_1 "then" r_2 "else" r_3$ and observing that $s -> u$ and $t -> u$ by $"E-If"$.][*情形 ii：*设 $r -> s$ 与 $r -> t$ 的推导中最后使用的规则都是 $"E-If"$。由 $"E-If"$ 的形式可知，$s$ 必形如 $"if" r'_1 "then" r_2 "else" r_3$，$t$ 必形如 $"if" r''_1 "then" r_2 "else" r_3$，其中 $r_1 -> r'_1$ 且 $r_1 -> r''_1$。于是由归纳假设，存在某个项 $r'''_1$ 使得 $r'_1 -> r'''_1$ 且 $r''_1 -> r'''_1$。取 $u = "if" r'''_1 "then" r_2 "else" r_3$，并由 $"E-If"$ 观察到 $s -> u$ 与 $t -> u$，即完成本情形的论证。]

#bi[The arguments for the other cases are similar. #h(1fr) □][其余情形的论证类似。#h(1fr) □]

#bi[The proof of uniqueness of results now follows by a straightforward “diagram chase.” Suppose that $r ->^* s$ and $r ->^* t$.][结果唯一性的证明现在可由一个直接的「图追逐」得到。设 $r ->^* s$ 且 $r ->^* t$。]

#code("r\ns1   t1\ns2   t2\n...\ns    t")

#bi[Then we can use Lemma A.1 to “pull together” $s_1$ and $t_1$][于是可以用引理 A.1 把 $s_1$ 与 $t_1$「拉到一起」]

#code("r\ns1   t1\ns2   u2   t2\n...\ns    t")

#bi[then use it to pull together $s_2$ and $u_2$ and again to pull together $u_2$ and $t_2$][再用它把 $s_2$ 与 $u_2$ 拉到一起，并再次把 $u_2$ 与 $t_2$ 拉到一起]

#code("r\ns1   t1\ns2   u2   t2\n...\ns    t")

#bi[and so on until we have pulled together $s$ and $t$, building a complete large diamond out of individual single-step diamonds.][如此继续，直到把 $s$ 与 $t$ 拉到一起，用一个个单步菱形拼出一个完整的大菱形。]

#bi[It follows that, if $r$ can be evaluated to $v$ and to $w$, then they must be the same (they are both normal forms, so the only way they can evaluate to the same thing is to start out the same).][由此可知，若 $r$ 既能求值到 $v$ 又能求值到 $w$，则二者必相同（它们都是范式，因此它们若要能求值到同一个东西，唯一的可能就是本来就是同一个）。]

#thm("Solution", "解答", "3.5.14", "", "")

#bi[By induction on the structure of $t$.][对 $t$ 的结构作归纳。]

#bi[*Case:* $t$ is a value. Since every value is in normal form, this case cannot occur.][*情形：*$t$ 是值。由于每个值都是范式，此情形不可能出现。]

#bi[*Case:* $t = "succ" t_1$. Looking at the evaluation rules, we find that only the rule $"E-Succ"$ could possibly be used to derive $t -> t'$ and $t -> t''$ (all the other rules have left-hand sides whose outermost constructor is something other than $"succ"$). So there must be two subderivations with conclusions of the form $t_1 -> t'_1$ and $t_1 -> t''_1$. By the induction hypothesis (which applies because $t_1$ is a subterm of $t$), we obtain $t'_1 = t''_1$. But then $"succ" t'_1 = "succ" t''_1$, as required.][*情形：*$t = "succ" t_1$。查看求值规则可知，只有规则 $"E-Succ"$ 可能用来导出 $t -> t'$ 与 $t -> t''$（其余所有规则的左侧最外层构造子都不是 $"succ"$）。因此必有两个子推导，其结论分别形如 $t_1 -> t'_1$ 与 $t_1 -> t''_1$。由归纳假设（因 $t_1$ 是 $t$ 的子项而适用），得到 $t'_1 = t''_1$。于是 $"succ" t'_1 = "succ" t''_1$，如所需。]

#bi[*Case:* $t = "pred" t_1$. Here there are three evaluation rules ($"E-Pred"$, $"E-PredZero"$, and $"E-PredSucc"$) that might have been used to reduce $t$ to $t'$ and $t''$. Notice, however, that these rules do not overlap: if $t$ matches the left-hand side of one rule, then it definitely does not match the left-hand side of the others. (For example, if $t$ matches $"E-Pred"$, then $t_1$ is definitely not a value, in particular not $0$ or $"succ" v$.) This tells us that the same rule must have been used to derive $t -> t'$ and $t -> t''$. If that rule was $"E-Pred"$, then we use the induction hypothesis as in the previous case. If it was $"E-PredZero"$ or $"E-PredSucc"$, then the result is immediate.][*情形：*$t = "pred" t_1$。这里有三条求值规则（$"E-Pred"$、$"E-PredZero"$ 与 $"E-PredSucc"$）可能被用来把 $t$ 归约到 $t'$ 与 $t''$。但要注意，这些规则互不重叠：若 $t$ 匹配某条规则的左侧，则它肯定不匹配其余规则的左侧。（例如，若 $t$ 匹配 $"E-Pred"$，则 $t_1$ 肯定不是值，特别不是 $0$ 或 $"succ" v$。）这说明导出 $t -> t'$ 与 $t -> t''$ 的必是同一条规则。若该规则是 $"E-Pred"$，则如上一种情形那样使用归纳假设。若它是 $"E-PredZero"$ 或 $"E-PredSucc"$，则结果直接可得。]

#bi[*Case:* Other cases. Similar. #h(1fr) □][*情形：*其余情形。类似。#h(1fr) □]

#thm("Solution", "解答", "3.5.16", "", "")

#bi[Let us use the metavariable $t$ to range over the new set of terms extended with $"wrong"$ (including all terms with $"wrong"$ as a subphrase), and $g$ to range over the original set of “good” terms that do not involve $"wrong"$. Write $t -> _w t'$ for the new evaluation relation augmented with $"wrong"$ transitions, and $g -> _o g'$ for the original form of evaluation. Now, the claim that the two treatments agree can be formulated precisely as follows: any (original) term whose evaluation gets stuck in the original semantics will evaluate to $"wrong"$ in the new semantics, and vice versa. Formally:][我们用元变量 $t$ 表示扩充了 $"wrong"$ 之后的新项集合（包括所有以 $"wrong"$ 为子短语的项），用 $g$ 表示原来不涉及 $"wrong"$ 的「好」项集合。用 $t -> _w t'$ 表示增加了 $"wrong"$ 迁移的新求值关系，用 $g -> _o g'$ 表示原来的求值形式。现在，「两种处理方式一致」这一断言可以精确表述如下：任何（原来的）项，若其在原语义下的求值停滞，则在新语义下会求值到 $"wrong"$，反之亦然。形式地：]

#thm("Proposition", "命题", "A.2", "", "")

#bi[For all original terms $g$, ($g -> _o^* g'$, where $g'$ is stuck) iff ($g -> _w^* "wrong"$). #h(1fr) □][对一切原来的项 $g$，($g -> _o^* g'$，其中 $g'$ 停滞) 当且仅当 ($g -> _w^* "wrong"$)。#h(1fr) □]

#bi[To prove this, we proceed in several steps. First, we remark that the new transitions we have added do not invalidate Theorem 3.5.14.][为证明这一点，我们分几步进行。首先指出，我们新加入的迁移不会使定理 3.5.14 失效。]

#thm("Lemma", "引理", "A.3", "", "")

#bi[The augmented evaluation relation is deterministic. #h(1fr) □][增广后的求值关系是确定性的。#h(1fr) □]

#bi[This means that whenever $g$ can take a single step to $g'$ in the original semantics, it can also step to $g'$ in the augmented semantics, and furthermore that $g'$ is the only term $g$ can step to in the new semantics.][这意味着：只要 $g$ 在原语义下能单步走到 $g'$，它在增广语义下也能走到 $g'$；此外，在新语义下 $g'$ 是 $g$ 唯一能走到的项。]

#bi[Next, we show that a term that is (already) stuck in the original semantics will always evaluate to $"wrong"$ in the augmented semantics.][接下来我们证明：在原语义下（已经）停滞的项，在增广语义下总会求值到 $"wrong"$。]

#thm("Lemma", "引理", "A.4", "", "")

#bi[If $g$ is stuck then $g -> _w^* "wrong"$. #h(1fr) □][若 $g$ 停滞，则 $g -> _w^* "wrong"$。#h(1fr) □]

#bi[*Proof:* By induction on the structure of $g$.][*证明：*对 $g$ 的结构作归纳。]

#bi[*Case:* $g = "true"$, $"false"$, or $0$. Can't happen (we assumed that $g$ is stuck).][*情形：*$g = "true"$、$"false"$ 或 $0$。不可能发生（我们已假定 $g$ 停滞）。]

#bi[*Case:* $g = "if" g_1 "then" g_2 "else" g_3$. Since $g$ is stuck, $g_1$ must be in normal form (or else $"E-If"$ would apply). Clearly, $g_1$ cannot be $"true"$ or $"false"$ (otherwise one of $"E-IfTrue"$ or $"E-IfFalse"$ would apply and $g$ would not be stuck). Consider the remaining cases:][*情形：*$g = "if" g_1 "then" g_2 "else" g_3$。由于 $g$ 停滞，$g_1$ 必为范式（否则 $"E-If"$ 就会适用）。显然 $g_1$ 不可能是 $"true"$ 或 $"false"$（否则 $"E-IfTrue"$ 或 $"E-IfFalse"$ 之一就会适用，$g$ 就不会停滞）。考虑其余情形：]

#bi[*Subcase:* $g_1 = "if" g_(11) "then" g_(12) "else" g_(13)$. Since $g_1$ is in normal form and obviously not a value, it is stuck. The induction hypothesis tells us that $g_1 -> _w^* "wrong"$. From this, we can construct a derivation of $g -> _w^* "if wrong then" g_2 "else" g_3$. Adding a final instance of rule $"E-If-Wrong"$ yields $g -> _w^* "wrong"$, as required.][*子情形：*$g_1 = "if" g_(11) "then" g_(12) "else" g_(13)$。由于 $g_1$ 是范式且显然不是值，它停滞。归纳假设告诉我们 $g_1 -> _w^* "wrong"$。由此可以构造出 $g -> _w^* "if wrong then" g_2 "else" g_3$ 的推导。再加上规则 $"E-If-Wrong"$ 的一个末尾实例，即得 $g -> _w^* "wrong"$，如所需。]

#bi[*Subcase:* $g_1 = "succ" g_(11)$. If $g_(11)$ is a numeric value, then $g_1$ is a badbool and rule $"E-If-Wrong"$ immediately yields $g -> _w "wrong"$. Otherwise, by definition $g_1$ is stuck, and the induction hypothesis tells us that $g_1 -> _w^* "wrong"$. From this derivation, we construct a derivation of $g -> _w^* "succ wrong"$. Adding a final instance of rule $"E-Succ-Wrong"$ yields $g -> _w^* "wrong"$.][*子情形：*$g_1 = "succ" g_(11)$。若 $g_(11)$ 是数值，则 $g_1$ 是一个 badbool，规则 $"E-If-Wrong"$ 立即给出 $g -> _w "wrong"$。否则按定义 $g_1$ 停滞，归纳假设告诉我们 $g_1 -> _w^* "wrong"$。由该推导可构造出 $g -> _w^* "succ wrong"$ 的推导。再加上规则 $"E-Succ-Wrong"$ 的一个末尾实例，即得 $g -> _w^* "wrong"$。]

#bi[*Other subcases:* Similar.][*其余子情形：*类似。]

#bi[*Case:* $g = "succ" g_1$. Since $g$ is stuck, we know (from the definition of values) that $g_1$ must be in normal form and not a numeric value. There are two possibilities: either $g_1$ is $"true"$ or $"false"$, or else $g_1$ itself is not a value, hence stuck. In the first case, rule $"E-Succ-Wrong"$ immediately yields $g -> _w "wrong"$; in the second case, the induction hypothesis gives us $g_1 -> _w^* "wrong"$ and we proceed as before.][*情形：*$g = "succ" g_1$。由于 $g$ 停滞，由值的定义可知 $g_1$ 必为范式且不是数值。有两种可能：或者 $g_1$ 是 $"true"$ 或 $"false"$，或者 $g_1$ 本身不是值，因而停滞。第一种情形下，规则 $"E-Succ-Wrong"$ 立即给出 $g -> _w "wrong"$；第二种情形下，归纳假设给出 $g_1 -> _w^* "wrong"$，然后如前进行。]

#bi[*Other cases:* Similar. #h(1fr) □][*其余情形：*类似。#h(1fr) □]

#bi[Lemmas A.3 and A.4 together give us the “only if” ($arrow.r.double$) half of Proposition A.2. For the other half, we need to show that a term that is “about to go wrong” in the augmented semantics is stuck in the original semantics.][引理 A.3 与 A.4 合起来给出命题 A.2 的「仅当」（$arrow.r.double$）那一半。对于另一半，我们需要证明：在增广语义下「即将出错」的项，在原语义下是停滞的。]

#thm("Lemma", "引理", "A.5", "", "")

#bi[If $g -> _w t$ in the augmented semantics and $t$ contains $"wrong"$ as a subterm, then $g$ is stuck in the original semantics. #h(1fr) □][若在增广语义下 $g -> _w t$，且 $t$ 以 $"wrong"$ 为子项，则 $g$ 在原语义下停滞。#h(1fr) □]

#bi[*Proof:* Straightforward induction on (augmented) evaluation derivations. #h(1fr) □][*证明：*对（增广的）求值推导作直接归纳。#h(1fr) □]

#bi[Combining this with Lemma A.3 yields the “if” ($arrow.l.double$) half of Proposition A.2, and we are finished.][把它与引理 A.3 结合起来，即得命题 A.2 的「当」（$arrow.l.double$）那一半，证毕。]

#thm("Solution", "解答", "3.5.17", "", "")

#bi[We prove the two directions of the “iff” separately, in Propositions A.7 and A.9. In each case, we begin with a technical lemma establishing some useful properties of multi-(small-)step evaluation.][我们在命题 A.7 与 A.9 中分别证明「当且仅当」的两个方向。每种情形都先给出一个技术性引理，确立多（小）步求值的一些有用性质。]

#thm("Lemma", "引理", "A.6", "", "")

#bi[If $t_1 ->^* t'_1$ then $"if" t_1 "then" t_2 "else" t_3 ->^* "if" t'_1 "then" t_2 "else" t_3$ (and similarly for the other term constructors). #h(1fr) □][若 $t_1 ->^* t'_1$，则 $"if" t_1 "then" t_2 "else" t_3 ->^* "if" t'_1 "then" t_2 "else" t_3$（其余项构造子类似）。#h(1fr) □]

#bi[*Proof:* Easy induction. #h(1fr) □][*证明：*容易归纳。#h(1fr) □]

#thm("Proposition", "命题", "A.7", "", "")

#bi[If $t arrow.double.b v$ then $t ->^* v$. #h(1fr) □][若 $t arrow.double.b v$，则 $t ->^* v$。#h(1fr) □]

#bi[*Proof:* By induction on the derivation of $t arrow.double.b v$, with a case analysis on the final rule used.][*证明：*对 $t arrow.double.b v$ 的推导作归纳，并对最后使用的规则作情形分析。]

#bi[*Case B-Value:* $t = v$. Immediate.][*情形 B-Value：*$t = v$。直接可得。]

#bi[*Case B-IfTrue:* $t = "if" t_1 "then" t_2 "else" t_3$][*情形 B-IfTrue：*$t = "if" t_1 "then" t_2 "else" t_3$]

#block(above: 0.25em, below: 0.25em, width: 100%)[
  #align(center)[$t_1 arrow.double.b "true"$ #linebreak() $t_2 arrow.double.b v$]
]

#bi[By the induction hypothesis, $t_1 ->^* "true"$. By Lemma A.6, $"if" t_1 "then" t_2 "else" t_3 ->^* "if" "true" "then" t_2 "else" t_3$. By $"E-IfTrue"$, $"if" "true" "then" t_2 "else" t_3 -> t_2$. By the induction hypothesis, $t_2 ->^* v$. The result then follows by the transitivity of $->^*$.][由归纳假设，$t_1 ->^* "true"$。由引理 A.6，$"if" t_1 "then" t_2 "else" t_3 ->^* "if" "true" "then" t_2 "else" t_3$。由 $"E-IfTrue"$，$"if" "true" "then" t_2 "else" t_3 -> t_2$。再由归纳假设，$t_2 ->^* v$。结论随后由 $->^*$ 的传递性得到。]

#bi[The other cases are similar. #h(1fr) □][其余情形类似。#h(1fr) □]

#thm("Lemma", "引理", "A.8", "", "")

#bi[If $"if" t_1 "then" t_2 "else" t_3 ->^* v$, then either $t_1 ->^* "true"$ and $t_2 ->^* v$ or $t_1 ->^* "false"$ and $t_3 ->^* v$. Moreover, the evaluation sequences for $t_1$ and $t_2$ or $t_3$ are strictly shorter than the given evaluation sequence. (And similarly for the other term constructors.) #h(1fr) □][若 $"if" t_1 "then" t_2 "else" t_3 ->^* v$，则或者 $t_1 ->^* "true"$ 且 $t_2 ->^* v$，或者 $t_1 ->^* "false"$ 且 $t_3 ->^* v$。此外，$t_1$ 以及 $t_2$ 或 $t_3$ 的求值序列都严格短于给定的求值序列。（其余项构造子类似。）#h(1fr) □]

#bi[*Proof:* By induction on the length of the given evaluation sequence. Since a condition is not a value, there must be at least one step of evaluation. Proceed by case analysis on the final rule used in this step (note that it must be one of the If rules).][*证明：*对给定求值序列的长度作归纳。由于条件不是值，求值至少有一步。对这一步最后使用的规则作情形分析（注意它必是 If 规则之一）。]

#bi[*Case E-If:* $"if" t_1 "then" t_2 "else" t_3 -> "if" t'_1 "then" t_2 "else" t_3 ->^* v$, with $t_1 -> t'_1$.][*情形 E-If：*$"if" t_1 "then" t_2 "else" t_3 -> "if" t'_1 "then" t_2 "else" t_3 ->^* v$，且 $t_1 -> t'_1$。]

#bi[By the induction hypothesis, either $t'_1 ->^* "true"$ and $t_2 ->^* v$ or $t'_1 ->^* "false"$ and $t_3 ->^* v$. Adding the initial step $t_1 -> t'_1$ to the derivation of $t'_1 ->^* "true"$ or $t'_1 ->^* "false"$ yields the desired result. It is easy to check that the resulting evaluation sequences are shorter than the original.][由归纳假设，或者 $t'_1 ->^* "true"$ 且 $t_2 ->^* v$，或者 $t'_1 ->^* "false"$ 且 $t_3 ->^* v$。把开头的一步 $t_1 -> t'_1$ 加到 $t'_1 ->^* "true"$ 或 $t'_1 ->^* "false"$ 的推导上，即得所需结论。容易验证所得求值序列比原来的短。]

#bi[*Case E-IfTrue:* $"if" "true" "then" t_2 "else" t_3 -> t_2 ->^* v$. Immediate.][*情形 E-IfTrue：*$"if" "true" "then" t_2 "else" t_3 -> t_2 ->^* v$。直接可得。]

#bi[*Case E-IfFalse:* $"if" "false" "then" t_2 "else" t_3 -> t_3 ->^* v$. Immediate. #h(1fr) □][*情形 E-IfFalse：*$"if" "false" "then" t_2 "else" t_3 -> t_3 ->^* v$。直接可得。#h(1fr) □]

#thm("Proposition", "命题", "A.9", "", "")

#bi[If $t ->^* v$ then $t arrow.double.b v$. #h(1fr) □][若 $t ->^* v$，则 $t arrow.double.b v$。#h(1fr) □]

#bi[*Proof:* By induction on the number of steps of small-step evaluation in the given derivation of $t ->^* v$.][*证明：*对给定 $t ->^* v$ 的推导中小步求值的步数作归纳。]

#bi[If $t ->^* v$ in 0 steps, then $t = v$ and the result follows by $"B-Value"$. Otherwise, we proceed by case analysis on the form of $t$.][若 $t ->^* v$ 用 0 步，则 $t = v$，结论由 $"B-Value"$ 得到。否则，对 $t$ 的形式作情形分析。]

#bi[*Case:* $t = "if" t_1 "then" t_2 "else" t_3$. By Lemma A.8, either (1) $t_1 ->^* "true"$ and $t_2 ->^* v$ or (2) $t_1 ->^* "false"$ and $t_3 ->^* v$. The arguments in both cases are similar, so suppose we have case (1). Lemma A.8 also tells us that the evaluation sequences for $t_1 ->^* "true"$ and $t_2 ->^* v$ are shorter than the given one for $t$, so the induction hypothesis applies, giving us $t_1 arrow.double.b "true"$ and $t_2 arrow.double.b v$. From these, we can use rule $"B-IfTrue"$ to derive $t arrow.double.b v$.][*情形：*$t = "if" t_1 "then" t_2 "else" t_3$。由引理 A.8，或者 (1) $t_1 ->^* "true"$ 且 $t_2 ->^* v$，或者 (2) $t_1 ->^* "false"$ 且 $t_3 ->^* v$。两种情形的论证类似，故设我们处于情形 (1)。引理 A.8 还告诉我们，$t_1 ->^* "true"$ 与 $t_2 ->^* v$ 的求值序列都比给定 $t$ 的序列短，因此归纳假设适用，给出 $t_1 arrow.double.b "true"$ 与 $t_2 arrow.double.b v$。由此可用规则 $"B-IfTrue"$ 导出 $t arrow.double.b v$。]

#bi[The cases for the other term constructors are similar. #h(1fr) □][其余项构造子的情形类似。#h(1fr) □]

#thm("Solution", "解答", "4.2.1", "", "")

#bi[Each time $"eval"$ calls itself, it adds a $"try"$ handler to the call stack. Since there is one recursive call for each step of evaluation, the stack will eventually overflow. In essence, wrapping the recursive call to $"eval"$ in a $"try"$ means that it is not a tail call, although it looks like one. A better (but less readable) version of $"eval"$ is:][每次 $"eval"$ 调用自身时，都会在调用栈上增加一个 $"try"$ 处理器。由于求值的每一步都有一次递归调用，栈最终会溢出。本质上，把对 $"eval"$ 的递归调用包在 $"try"$ 里，意味着它不再是尾调用，尽管看起来像。$"eval"$ 的一个更好（但可读性较差）的版本是：]

#code("let rec eval t =\n  let t'opt = try Some (eval1 t) with NoRuleApplies -> None in\n  match t'opt with\n    Some t' -> eval t'\n  | None -> t")

#thm("Solution", "解答", "5.2.1", "", "")

#bi[The boolean functions $"or"$ and $"not"$ are:][布尔函数 $"or"$ 与 $"not"$ 定义如下：]

#code("or = λb. λc. b tru c;\nnot = λb. b fls tru;")

#thm("Solution", "解答", "5.2.2", "", "")

#bi[The successor function can be defined as:][后继函数可定义如下：]

#code("scc2 = λn. λs. λz. n s (s z);")

#thm("Solution", "解答", "5.2.3", "", "")

#bi[The multiplication function is:][乘法函数为：]

#code("times2 = λm. λn. λs. λz. m (n s) z;")

#bi[Or, more compactly:][或者更紧凑地：]

#code("times3 = λm. λn. λs. m (n s);")

#thm("Solution", "解答", "5.2.4", "", "")

#bi[Again, there is more than one way to do it:][同样，做法不止一种：]

#code("power1 = λm. λn. m (times n) c1;\npower2 = λm. λn. m n;")

#thm("Solution", "解答", "5.2.5", "", "")

#bi[The subtraction function is:][减法函数为：]

#code("subtract1 = λm. λn. n prd m;")

#thm("Solution", "解答", "5.2.6", "", "")

#bi[Evaluating $"prd" c_n$ takes $O(n)$ steps, since $"prd"$ uses $n$ to construct a sequence of $n$ pairs of numbers and then selects the first component of the last pair of the sequence.][求值 $"prd" c_n$ 需要 $O(n)$ 步，因为 $"prd"$ 用 $n$ 构造出一个含 $n$ 个数值对的序列，然后选取该序列最后一对的第一个分量。]

#thm("Solution", "解答", "5.2.7", "", "")

#bi[Here’s a simple one:][这里给出一个简单的版本：]

#code("equal = λm. λn.\n  and (iszro (m prd n))\n      (iszro (n prd m));")

#thm("Solution", "解答", "5.2.8", "", "")

#bi[This is the solution I had in mind:][这是我当时设想的解答：]

#code("nil = λc. λn. n;\ncons = λh. λt. λc. λn. c h (t c n);\nhead = λl. l (λh.λt.h) fls;\ntail = λl.\n  fst (l (λx. λp. pair (snd p) (cons x (snd p)))\n         (pair nil nil));\nisnil = λl. l (λh.λt.fls) tru;")

#bi[Here is a rather different approach:][下面是相当不同的另一种做法：]

#code("nil = pair tru tru;\ncons = λh. λt. pair fls (pair h t);\nhead = λz. fst (snd z);\ntail = λz. snd (snd z);\nisnil = fst;")

#thm("Solution", "解答", "5.2.9", "", "")

#bi[We used $"if"$ rather than $"test"$ to prevent both branches of the conditional always being evaluated, which would make $"factorial"$ diverge. To prevent this divergence when using $"test"$, we need to protect both branches by wrapping them in dummy lambda-abstractions. Since abstractions are values, our call-by-value evaluation strategy does not look underneath them, but instead passes them verbatim to $"test"$, which chooses one and passes it back. We then apply the whole $"test"$ expression to a dummy argument, say $c_0$, to force evaluation of the chosen branch.][我们用 $"if"$ 而不是 $"test"$，是为了避免条件表达式的两个分支总被求值，否则会使 $"factorial"$ 发散。使用 $"test"$ 时要避免这种发散，就需要用一个哑 lambda 抽象把两个分支包起来加以保护。由于抽象是值，我们的按值调用求值策略不会进入其内部，而是原样把它传给 $"test"$；$"test"$ 选中其中之一并原样传回。随后我们把整个 $"test"$ 表达式应用于一个哑参数，比如 $c_0$，以强制求值被选中的分支。]

#code("ff = λf. λn.\n  test\n    (iszro n) (λx. c1) (λx. (times n (f (prd n)))) c0;\nfactorial = fix ff;\nequal c6 (factorial c3);\n▶ (λx. λy. x)")

#thm("Solution", "解答", "5.2.10", "", "")

#bi[Here’s a recursive function that does the job:][下面这个递归函数可以完成任务：]

#code("cn = λf. λm. if iszero m then c0 else scc (f (pred m));\nchurchnat = fix cn;")

#bi[A quick test that it works:][一个快速验证：]

#code("equal (churchnat 4) c4;\n▶ (λx. λy. x)")

#thm("Solution", "解答", "5.2.11", "", "")

#bi[The list-summing function is:][列表求和函数为：]

#code("ff = λf. λl.\n  test (isnil l)\n    (λx. c0) (λx. (plus (head l) (f (tail l)))) c0;\nsumlist = fix ff;\nl = cons c2 (cons c3 (cons c4 nil));\nequal (sumlist l) c9;\n▶ (λx. λy. x)")

#bi[A list-summing function can also, of course, be written without using $"fix"$:][当然，求和函数也可以不用 $"fix"$ 来写：]

#code("sumlist’ = λl. l plus c0;\nequal (sumlist l) c9;\n▶ (λx. λy. x)")

#thm("Solution", "解答", "5.3.3", "", "")

#bi[By induction on the size of $t$. Assuming the desired property for terms smaller than $t$, we must prove it for $t$ itself; if we succeed, we may conclude that the property holds for all $t$. There are three cases to consider:][对 $t$ 的大小作归纳。假定所需性质对所有比 $t$ 小的项成立，我们要对 $t$ 本身证明它；若能成功，就可以断定该性质对一切 $t$ 成立。有三种情形需要考虑：]

#bi[*Case:* $t = x$. Immediate: $|italic("FV")(t)| = |{x}| = 1 = "size"(t)$.][*情形：*$t = x$。直接可得：$|italic("FV")(t)| = |{x}| = 1 = "size"(t)$。]

#bi[*Case:* $t = lambda x . t_1$. By the induction hypothesis, $|italic("FV")(t_1)| <= "size"(t_1)$. We now calculate as follows:][*情形：*$t = lambda x . t_1$。由归纳假设，$|italic("FV")(t_1)| <= "size"(t_1)$。现在计算如下：]

#block(above: 0.3em, below: 0.3em, width: 100%)[
  #align(center)[$|italic("FV")(t)| = |italic("FV")(t_1) without {x}| <= |italic("FV")(t_1)| <= "size"(t_1) < "size"(t)$]
]

#bi[*Case:* $t = t_1 space t_2$. By the induction hypothesis, $|italic("FV")(t_1)| <= "size"(t_1)$ and $|italic("FV")(t_2)| <= "size"(t_2)$. We now calculate as follows:][*情形：*$t = t_1 space t_2$。由归纳假设，$|italic("FV")(t_1)| <= "size"(t_1)$ 且 $|italic("FV")(t_2)| <= "size"(t_2)$。现在计算如下：]

#block(above: 0.3em, below: 0.3em, width: 100%)[
  #align(center)[$|italic("FV")(t)| = |italic("FV")(t_1) union italic("FV")(t_2)| <= |italic("FV")(t_1)| + |italic("FV")(t_2)| <= "size"(t_1) + "size"(t_2) < "size"(t)$]
]

#thm("Solution", "解答", "5.3.6", "", "")

#bi[For full (non-deterministic) beta-reduction, the rules are:][对于完全（非确定）的 beta 归约，规则为：]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-App1",
    premises: ([$t_1 -> t'_1$],),
    conclusion: ([$t_1 space t_2 -> t'_1 space t_2$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-App2",
    premises: ([$t_2 -> t'_2$],),
    conclusion: ([$t_1 space t_2 -> t_1 space t'_2$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-AppAbs",
    premises: (),
    conclusion: ([$(lambda x . t_(12)) space t_2 -> [x |-> t_2] t_(12)$],),
  )
]

#bi[(Note that the syntactic category of values is not used.)][（注意，这里没有用到值的语法范畴。）]

#bi[For the normal-order strategy, one way of writing the rules is][对于正规序策略，一种写法是]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-App1",
    premises: ([$"na"_1 -> "na"'_1$],),
    conclusion: ([$"na"_1 space t_2 -> "na"'_1 space t_2$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-App2",
    premises: ([$t_2 -> t'_2$],),
    conclusion: ([$"nanf" space t_2 -> "nanf" space t'_2$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-Abs",
    premises: ([$t_1 -> t'_1$],),
    conclusion: ([$lambda x . t_1 -> lambda x . t'_1$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-AppAbs",
    premises: (),
    conclusion: ([$(lambda x . t_(12)) space t_2 -> [x |-> t_2] t_(12)$],),
  )
]

#bi[where the syntactic categories of normal forms, non-abstraction normal forms, and non-abstractions are defined as follows:][其中范式、非抽象范式与非抽象的语法范畴定义如下：]

#grammar((
  ([$"nf"$], [$lambda x . "nf" | "nanf"$]),
  ([$"nanf"$], [$x | "nanf" space "nf"$]),
  ([$"na"$], [$x | t_1 space t_2$]),
))

#bi[(This definition is a bit awkward compared to the others. Normal-order reduction is usually defined by just saying “it’s like full beta-reduction, except that the left-most, outermost redex is always chosen first.”)][（与其余定义相比，这个定义有点笨拙。正规序归约通常只这样说明：「它与完全 beta 归约一样，只是总优先选择最左、最外的 redex。」）]

#bi[The lazy strategy defines values as arbitrary abstractions—the same as call by value. The evaluation rules are:][惰性策略把值定义为任意抽象——与按值调用相同。求值规则为：]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-App1",
    premises: ([$t_1 -> t'_1$],),
    conclusion: ([$t_1 space t_2 -> t'_1 space t_2$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-AppAbs",
    premises: (),
    conclusion: ([$(lambda x . t_(12)) space t_2 -> [x |-> t_2] t_(12)$],),
  )
]

#thm("Solution", "解答", "5.3.8", "", "")

#bi[The big-step evaluation rules for abstraction and application are:][抽象与应用的大步求值规则为：]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "B-Abs",
    premises: (),
    conclusion: ([$lambda x . t arrow.double.b lambda x . t$],),
  )
]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "B-App",
    premises: (
      ([$t_1 arrow.double.b lambda x . t_(12)$],),
      ([$t_2 arrow.double.b v_2$],),
      ([$[x |-> v_2] t_(12) arrow.double.b t'$],),
    ),
    conclusion: ([$t_1 space t_2 arrow.double.b t'$],),
  )
]

#thm("Solution", "解答", "6.1.1", "", "")

#bi[The terms are:][各项为：]

#code("c0 = λ. λ. 0;\nc2 = λ. λ. 1 (1 0);\nplus = λ. λ. λ. λ. 3 1 (2 0 1);\nfix = λ. (λ. 1 (λ. (1 1) 0)) (λ. 1 (λ. (1 1) 0));\nfoo = (λ. (λ. 0)) (λ. 0);")

#thm("Solution", "解答", "6.1.5", "", "")

#bi[The two functions can be defined as follows:][两个函数可定义如下：]

#block(above: 0.4em, below: 0.2em, width: 100%)[
  #align(center)[$
    "removenames"_Gamma (x) &= "the index of the rightmost" x "in" Gamma \
    "removenames"_Gamma (lambda x . t_1) &= lambda . "removenames"_(Gamma, x) (t_1) \
    "removenames"_Gamma (t_1 space t_2) &= "removenames"_Gamma (t_1) space "removenames"_Gamma (t_2)
  $]
]

#block(above: 0.4em, below: 0.2em, width: 100%)[
  #align(center)[$"restorenames"_Gamma (k) = "the" k^"th" " name in" Gamma$]
]

#block(above: 0.2em, below: 0.2em, width: 100%)[
  #align(center)[$"restorenames"_Gamma (lambda . t_1) = lambda x . "restorenames"_(Gamma, x) (t_1)$]
]

#block(above: 0.1em, below: 0.1em, width: 100%)[
  #align(center)[$"where" x "is the first name not in" "dom"(Gamma)$]
]

#block(above: 0.2em, below: 0.4em, width: 100%)[
  #align(center)[$"restorenames"_Gamma (t_1 space t_2) = "restorenames"_Gamma (t_1) space "restorenames"_Gamma (t_2)$]
]

#bi[The required properties of $"removenames"$ and $"restorenames"$ are proved by straightforward structural induction on terms.][$"removenames"$ 与 $"restorenames"$ 所需满足的性质，通过对项作直接的结构归纳即可证明。]

#thm("Solution", "解答", "6.2.2", "", "")

#bi[The answers are:][答案如下：]

#code("1. λ. λ. 1 (0 4)\n2. λ. 0 3 (λ. 0 1 4)")

#thm("Solution", "解答", "6.2.5", "", "")

#bi[Carrying out the substitutions gives:][进行替换得到：]

#block(above: 0.35em, below: 0.6em, width: 100%)[
  #align(center)[$
    [0 |-> 1] (0 space (lambda . lambda . 2)) = 1 space (lambda . lambda . 3) \
    "i.e.," quad a space (lambda x . lambda y . a)
  $]
]

#block(above: 0.35em, below: 0.6em, width: 100%)[
  #align(center)[$
    [0 |-> 1 space (lambda . 2)] (0 space (lambda . 1)) = (1 space (lambda . 2)) space (lambda . (2 space (lambda . 3))) \
    "i.e.," quad (a space (lambda z . a)) space (lambda x . (a space (lambda z . a)))
  $]
]

#block(above: 0.35em, below: 0.6em, width: 100%)[
  #align(center)[$
    [0 |-> 1] (lambda . 0 space 2) = lambda . 0 space 2 \
    "i.e.," quad lambda b . b space a
  $]
]

#block(above: 0.35em, below: 0.6em, width: 100%)[
  #align(center)[$
    [0 |-> 1] (lambda . 1 space 0) = lambda . 2 space 0 \
    "i.e.," quad lambda a' . a space a'
  $]
]

#thm("Solution", "解答", "6.2.8", "", "")

#bi[If $Gamma$ is a naming context, write $Gamma (x)$ for the index of $x$ in $Gamma$, counting from the right. Now, the property that we want is that][若 $Gamma$ 是命名上下文，用 $Gamma (x)$ 表示 $x$ 在 $Gamma$ 中的索引（从右往左数）。我们要的性质是]

#block(above: 0.35em, below: 0.35em, width: 100%)[
  #align(center)[$"removenames"_Gamma ([x |-> s] t) = [Gamma (x) |-> "removenames"_Gamma (s)] ("removenames"_Gamma (t))$]
]

#bi[The proof proceeds by induction on $t$, using Definitions 5.3.5 and 6.2.4, some simple calculations, and some easy lemmas about $"removenames"$ and the other basic operations on terms. Convention 5.3.4 plays a crucial role in the abstraction case.][证明通过对 $t$ 作归纳进行，用到定义 5.3.5 与 6.2.4、一些简单计算，以及若干关于 $"removenames"$ 与项的其他基本操作的容易引理。约定 5.3.4 在抽象情形中起关键作用。]

#thm("Solution", "解答", "6.3.1", "", "")

#bi[The only way an index could become negative would be if the variable numbered $0$ actually occurred anywhere in the term we shift. But this cannot happen, since we’ve just performed a substitution for variable $0$ (and since the term that we substituted for variable $0$ was already shifted up, so it obviously cannot contain any instances of variable number $0$).][索引唯一可能变成负数的情形，是编号为 $0$ 的变量真的出现在我们所要移位的项中。但这不可能发生，因为我们刚刚对变量 $0$ 做了替换（而且我们用来替换变量 $0$ 的项已经向上移位过，所以它显然不含任何编号为 $0$ 的变量实例）。]

#thm("Solution", "解答", "6.3.2", "", "")

#bi[The proof of equivalence of the presentations using indices and levels can be found in Lescanne and Rouyer-Degli (1995). De Bruijn levels are also discussed by de Bruijn (1972) and Filinski (1999, Section 5.2).][用索引与用层级的两种表述等价性的证明，可在 Lescanne 与 Rouyer-Degli（1995）中找到。de Bruijn 层级还在 de Bruijn（1972）与 Filinski（1999，第 5.2 节）中有所讨论。]

#thm("Solution", "解答", "8.3.5", "", "")

#bi[No: removing this rule breaks the progress property. If we really object to defining the predecessor of $0$, we need to handle it in another way—e.g., by raising an exception (Chapter 14) if a program attempts it, or refining the type of $"pred"$ to make clear that it can legally be applied only to strictly positive numbers, perhaps using intersection types (§15.7) or dependent types (§30.5).][不行：删去这条规则会破坏可进性。如果我们真的不愿定义 $0$ 的前驱，就需要用别的办法处理——例如，当程序试图这么做时抛出异常（第 14 章），或者精化 $"pred"$ 的类型，以明确它只能合法地应用于严格正数，或许可以借助交类型（§15.7）或依赖类型（§30.5）。]

#thm("Solution", "解答", "8.3.6", "", "")

#bi[Here’s a counterexample: the term $"if false then true else 0"$ is ill-typed, but evaluates to the well-typed term $0$.][反例如下：项 $"if false then true else 0"$ 是非良类型的，但它求值为良类型的项 $0$。]

#thm("Solution", "解答", "8.3.7", "", "")

#bi[The type preservation property for the big-step semantics is similar to the one we gave for the small-step semantics: if a well-typed term evaluates to some final value, then this value has the same type as the original term. The proof is similar to the one we gave. The progress property, on the other hand, now makes a much stronger claim: it says that every well-typed term can be evaluated to some final value—that is, that evaluation always terminates on well-typed terms. For arithmetic expressions, this happens to be the case, but for more interesting languages (languages involving general recursion, for example—cf. §11.11) it will often not be true. For such languages, we simply have no progress property: in effect, there is no way to tell the difference between reaching an error state and failing to terminate. This is one reason that language theorists generally prefer the small-step style.][大步语义的维型性（类型保持）性质与小步语义的类似：若良类型的项求值到某个最终值，则该值与原来的项具有相同的类型。证明与我们给出的类似。另一方面，可进性现在成为一个强得多的断言：它说每个良类型的项都能求值到某个最终值——也就是说，良类型项上的求值总能终止。对算术表达式而言，这恰好成立；但对更有意思的语言（例如涉及一般递归的语言——参见 §11.11），它往往不成立。对这类语言，我们干脆没有可进性：实际上，无法区分到达错误状态与不终止。这也是语言理论家通常更喜欢小步风格的原因之一。]

#bi[A different alternative is to give a big-step semantics with explicit wrong transitions, in the style of Exercise 8.3.8. This style is used, for example, by Abadi and Cardelli for the operational semantics of their object calculus (Abadi and Cardelli, 1996, p. 87).][另一种不同的选择是给出带显式 wrong 迁移的大步语义，风格如练习 8.3.8。例如，Abadi 与 Cardelli 在其对象演算的操作语义中就采用了这种风格（Abadi and Cardelli, 1996, p. 87）。]

#thm("Solution", "解答", "8.3.8", "", "")

#bi[In the augmented semantics there are no stuck states at all—every non-value term either evaluates to another term in the ordinary way or else goes explicitly to wrong (this must be proved, of course)—so the progress property is trivial. The subject-reduction theorem, on the other hand, now tells us a little more. Since wrong has no type, saying that a well-typed term can evaluate only to another well-typed term tells us, in particular, that a well-typed term cannot take a step to wrong. In effect, the proof of the old progress theorem becomes part of the new proof of preservation.][在增广语义中根本不存在停滞状态——每个非值项要么按通常方式求值到另一个项，要么显式地走到 wrong（当然，这必须证明）——所以可进性变得平凡。另一方面，主语归约定理现在告诉我们的东西略多一点。由于 wrong 没有类型，「良类型的项只能求值到另一个良类型的项」这一说法特别告诉我们：良类型的项不可能走到 wrong。实际上，旧可进性定理的证明变成了新的维型性证明的一部分。]

#thm("Solution", "解答", "9.2.1", "", "")

#bi[Because the set of type expressions is empty (there is no base case in the syntax of types).][因为类型表达式的集合是空的（类型的语法中没有基础情形）。]

#thm("Solution", "解答", "9.2.3", "", "")

#bi[One such context is][一个这样的类型上下文是]

#block(above: 0.25em, below: 0.35em, width: 100%)[
  #align(center)[$Gamma = f : "Bool" -> "Bool" -> "Bool", x : "Bool", y : "Bool"$]
]

#bi[In general, any context of the form][一般来说，任何形如]

#block(above: 0.25em, below: 0.35em, width: 100%)[
  #align(center)[$Gamma = f : S -> T -> "Bool", x : S, y : T$]
]

#bi[where $S$ and $T$ are arbitrary types, will do the job. This sort of reasoning is central to the type reconstruction algorithm developed in Chapter 22.][的类型上下文（其中 $S$ 与 $T$ 是任意类型）都可以。这类推理是第 22 章所发展的类型重构算法的核心。]

#thm("Solution", "解答", "9.3.2", "", "")

#bi[Suppose, for a contradiction, that the term $x space x$ does have a type $T$. Then, by the inversion lemma, the left-hand subterm ($x$) must have a type $T_1 -> T_2$ and the right-hand subterm (also $x$) must have type $T_1$. Using the variable case of the inversion lemma, we find that $x : T_1 -> T_2$ and $x : T_1$ must both come from assumptions in $Gamma$. Since there can only be one binding for $x$ in $Gamma$, this means that $T_1 -> T_2 = T_1$. But this means that $"size"(T_1 -> T_2)$ is strictly greater than $"size"(T_1)$, an impossibility, and we have our contradiction.][反设项 $x space x$ 确实具有类型 $T$。则由反演引理，左侧子项（$x$）必具有类型 $T_1 -> T_2$，右侧子项（同样是 $x$）必具有类型 $T_1$。利用反演引理的变量情形可知，$x : T_1 -> T_2$ 与 $x : T_1$ 都必来自 $Gamma$ 中的假设。由于 $Gamma$ 中 $x$ 只能有一个绑定，这意味着 $T_1 -> T_2 = T_1$。但这意味着 $"size"(T_1 -> T_2)$ 严格大于 $"size"(T_1)$，不可能，于是得到矛盾。]

#bi[Notice that if types were allowed to be infinitely large, then we could construct a solution to the equation $T_1 -> T_2 = T_1$. We will return to this point in detail in Chapter 20.][注意，若允许类型无限大，就可以构造出方程 $T_1 -> T_2 = T_1$ 的解。我们将在第 20 章详细回到这一点。]

#thm("Solution", "解答", "9.3.3", "", "")

#bi[Suppose that $Gamma tack t : S$ and $Gamma tack t : T$. We show, by induction on a derivation of $Gamma tack t : T$, that $S = T$.][设 $Gamma tack t : S$ 且 $Gamma tack t : T$。我们对 $Gamma tack t : T$ 的推导作归纳，证明 $S = T$。]

#bi[*Case T-Var:* $t = x$, with $x : T in Gamma$. By case (1) of the inversion lemma (9.3.1), the final rule in any derivation of $Gamma tack t : S$ must also be $"T-Var"$, and $S = T$.][*情形 T-Var：*$t = x$，且 $x : T in Gamma$。由反演引理（9.3.1）的第 (1) 条，任何 $Gamma tack t : S$ 的推导中最后一条规则也必是 $"T-Var"$，且 $S = T$。]

#bi[*Case T-Abs:* $t = lambda y : T_2 . t_1$, with][*情形 T-Abs：*$t = lambda y : T_2 . t_1$，且]

#block(above: 0.2em, below: 0.3em, width: 100%)[
  #align(center)[$T = T_2 -> T_1$ #linebreak() $Gamma, y : T_2 tack t_1 : T_1$]
]

#bi[By case (2) of the inversion lemma, the final rule in any derivation of $Gamma tack t : S$ must also be $"T-Abs"$, and this derivation must have a subderivation with conclusion $Gamma, y : T_2 tack t_1 : S_1$, with $S = T_2 -> S_1$. By the induction hypothesis (on the subderivation with conclusion ($Gamma, y : T_2 tack t_1 : T_1$)), we obtain $S_1 = T_1$, from which $S = T$ is immediate.][由反演引理的第 (2) 条，任何 $Gamma tack t : S$ 的推导中最后一条规则也必是 $"T-Abs"$，且该推导必有一个子推导，其结论为 $Gamma, y : T_2 tack t_1 : S_1$，并满足 $S = T_2 -> S_1$。由归纳假设（作用于结论为 ($Gamma, y : T_2 tack t_1 : T_1$) 的子推导），得到 $S_1 = T_1$，由此立即有 $S = T$。]

#bi[*Case T-App, T-True, T-False, T-If:* Similar.][*情形 T-App、T-True、T-False、T-If：*类似。]

#thm("Solution", "解答", "9.3.9", "", "")

#bi[By induction on a derivation of $Gamma tack t : T$. At each step of the induction, we assume that the desired property holds for all subderivations (i.e., that if $Gamma tack s : S$ and $s -> s'$, then $Gamma tack s' : S$, whenever $Gamma tack s : S$ is proved by a subderivation of the present one) and proceed by case analysis on the last rule used in the derivation.][对 $Gamma tack t : T$ 的推导作归纳。在归纳的每一步，我们假定所需性质对所有子推导成立（即：若 $Gamma tack s : S$ 且 $s -> s'$，则 $Gamma tack s' : S$，只要 $Gamma tack s : S$ 是由当前推导的子推导证明的），然后对推导中最后使用的规则作情形分析。]

#bi[*Case T-Var:* $t = x$, $x : T in Gamma$. Can’t happen (there are no evaluation rules with a variable as the left-hand side).][*情形 T-Var：*$t = x$，$x : T in Gamma$。不可能发生（没有任何求值规则的左侧是变量）。]

#bi[*Case T-Abs:* $t = lambda x : T_1 . t_2$. Can’t happen.][*情形 T-Abs：*$t = lambda x : T_1 . t_2$。不可能发生。]

#bi[*Case T-App:*][*情形 T-App：*]

#block(above: 0.2em, below: 0.3em, width: 100%)[
  #align(center)[
    $t = t_1 space t_2$ #linebreak()
    $Gamma tack t_1 : T_(11) -> T_(12)$ #linebreak()
    $Gamma tack t_2 : T_(11)$ #linebreak()
    $T = T_(12)$
  ]
]

#bi[Looking at the evaluation rules in Figure 9-1 with applications on the left-hand side, we find that there are three rules by which $t -> t'$ can be derived: $"E-App1"$, $"E-App2"$, and $"E-AppAbs"$. We consider each case separately.][查看图 9-1 中左侧为应用的求值规则可知，$t -> t'$ 可由三条规则导出：$"E-App1"$、$"E-App2"$ 与 $"E-AppAbs"$。我们分别讨论每种情形。]

#bi[*Subcase E-App1:*][*子情形 E-App1：*]

#block(above: 0.2em, below: 0.3em, width: 100%)[
  #align(center)[
    $t_1 -> t'_1$ #linebreak()
    $t' = t'_1 space t_2$
  ]
]

#bi[From the assumptions of the $"T-App"$ case, we have a subderivation of the original typing derivation whose conclusion is $Gamma tack t_1 : T_(11) -> T_(12)$. We can apply the induction hypothesis to this subderivation, obtaining $Gamma tack t'_1 : T_(11) -> T_(12)$. Combining this with the fact (also from the assumptions of the $"T-App"$ case) that $Gamma tack t_2 : T_(11)$, we can apply rule $"T-App"$ to conclude that $Gamma tack t' : T$.][由 $"T-App"$ 情形的假设，我们有一个原始定型推导的子推导，其结论为 $Gamma tack t_1 : T_(11) -> T_(12)$。对该子推导应用归纳假设，得到 $Gamma tack t'_1 : T_(11) -> T_(12)$。把它与（同样来自 $"T-App"$ 情形假设的）$Gamma tack t_2 : T_(11)$ 结合起来，应用规则 $"T-App"$ 即可断定 $Gamma tack t' : T$。]

#bi[*Subcase E-App2:*][*子情形 E-App2：*]

#block(above: 0.2em, below: 0.3em, width: 100%)[
  #align(center)[
    $t_1 = v_1$ ("i.e.," $t_1$ "is a value") #linebreak()
    $t_2 -> t'_2$ #linebreak()
    $t' = v_1 space t'_2$
  ]
]

#bi[Similar.][类似。]

#bi[*Subcase E-AppAbs:*][*子情形 E-AppAbs：*]

#block(above: 0.2em, below: 0.3em, width: 100%)[
  #align(center)[
    $t_1 = lambda x : T_(11) . t_(12)$ #linebreak()
    $t_2 = v_2$ #linebreak()
    $t' = [x |-> v_2] t_(12)$
  ]
]

#bi[Using the inversion lemma, we can deconstruct the typing derivation for $lambda x : T_(11) . t_(12)$, yielding $Gamma, x : T_(11) tack t_(12) : T_(12)$. From this and the substitution lemma (9.3.8), we obtain $Gamma tack t' : T_(12)$.][利用反演引理，我们可以分解 $lambda x : T_(11) . t_(12)$ 的定型推导，得到 $Gamma, x : T_(11) tack t_(12) : T_(12)$。由此与替换引理（9.3.8）即得 $Gamma tack t' : T_(12)$。]

#bi[The cases for boolean constants and conditional expressions are the same as in 8.3.3.][布尔常量与条件表达式的情形与 8.3.3 相同。]

#thm("Solution", "解答", "9.3.10", "", "")

#bi[The term $(lambda x : "Bool" . lambda y : "Bool" . y) space ("true" space "true")$ is ill typed, but reduces to $(lambda y : "Bool" . y)$, which is well typed.][项 $(lambda x : "Bool" . lambda y : "Bool" . y) space ("true" space "true")$ 是非良类型的，但它归约到 $(lambda y : "Bool" . y)$，后者是良类型的。]

#thm("Solution", "解答", "9.4.1", "", "")

#bi[$"T-True"$ and $"T-False"$ are introduction rules. $"T-If"$ is an elimination rule. $"T-Zero"$ and $"T-Succ"$ are introduction rules. $"T-Pred"$ and $"T-IsZero"$ are elimination rules.][$"T-True"$ 与 $"T-False"$ 是引入规则。$"T-If"$ 是消去规则。$"T-Zero"$ 与 $"T-Succ"$ 是引入规则。$"T-Pred"$ 与 $"T-IsZero"$ 是消去规则。]

#bi[Deciding whether $"succ"$ and $"pred"$ are introduction or elimination forms requires a little thought, since they can be viewed as both creating and using numbers. The key observation is that, when $"pred"$ and $"succ"$ meet, they make a redex. Similarly for $"iszero"$.][判定 $"succ"$ 与 $"pred"$ 是引入形式还是消去形式需要稍加思考，因为它们既可看作在构造数值，也可看作在使用数值。关键观察是：当 $"pred"$ 与 $"succ"$ 相遇时会形成一个 redex。$"iszero"$ 同理。]

#thm("Solution", "解答", "11.2.1", "", "")

#bi[The terms are:][各项为：]

#block(above: 0.35em, below: 0.35em, width: 100%)[
  #align(center)[
    $t_1 = (lambda x : "Unit" . x) space "unit"$ #linebreak()
    $t_(i+1) = (lambda f : "Unit" -> "Unit" . f (f ("unit"))) space (lambda x : "Unit" . t_i)$
  ]
]

#thm("Solution", "解答", "11.3.2", "", "")

#bi[The evaluation rule is:][求值规则为：]

#block(breakable: false, above: 0pt, below: 0pt, width: 100%)[
  #rule-box(
    label: "E-Wildcard",
    premises: (),
    conclusion: ([$(lambda "_" : T_(11) . t_(12)) space v_2 -> t_(12)$],),
  )
]

#bi[The proof that these rules are derived from the abbreviation goes exactly like Theorem 11.3.1.][证明这些规则可由该缩写导出，其过程与定理 11.3.1 完全类似。]

#thm("Solution", "解答", "11.4.1", "", "")

#bi[The first part is easy: if we desugar ascription using the rule][第一部分很容易：若用下述规则把类型归属（ascription）脱糖]

#block(above: 0.3em, below: 0.3em, width: 100%)[
  #align(center)[$t "as" T = (lambda x : T . x) space t, quad x "fresh"$]
]

#bi[then it is straightforward to check that both the typing and the evaluation rules for ascription can be derived directly from the rules for abstraction and application.][那么很容易验证，类型归属的定型规则与求值规则都可以直接由抽象与应用的规则导出。]

#bi[If we change the evaluation rule for ascription to an eager version, then we need a more refined desugaring that delays evaluation of $t$ until after the ascription has been thrown away. For example, we can use this one:][若把类型归属的求值规则改成急切版本，就需要一个更精细的脱糖，把 $t$ 的求值推迟到类型归属被丢弃之后。例如，可以用下面这个：]

#block(above: 0.3em, below: 0.3em, width: 100%)[
  #align(center)[$t "as" T = (lambda x : "Unit" -> T . x space "unit") space (lambda y : "Unit" . t), quad "where" y "is fresh"$]
]

#bi[Of course, the choice of $"Unit"$ here is inessential: any type would do.][当然，这里选用 $"Unit"$ 无关紧要：任何类型都可以。]

#bi[The subtlety here is that this desugaring, though intuitively correct, does not give us exactly the properties of Theorem 11.3.1. The reason is that a desugared ascription takes two steps of evaluation to disappear, while the high-level rule $"E-Ascribe"$ works in a single step. However, this should not surprise us: we can think of this desugaring as a simple form of compilation, and observe that the compiled forms of nearly every high-level construct require multiple steps of evaluation in the target language for each atomic reduction in the source language. What we should do, then, is weaken the requirements of 11.3.1 to demand only that each high-level evaluation step should be matched by some sequence of low-level steps:][微妙之处在于：这个脱糖虽然在直觉上正确，却并不恰好给出定理 11.3.1 的那些性质。原因是脱糖后的类型归属需要两步求值才能消失，而高层规则 $"E-Ascribe"$ 只需一步。不过这不应令我们惊讶：可以把这种脱糖看作一种简单的编译，并注意到，几乎所有高层构造的编译形式，对于源语言中的每一次原子归约，都需要目标语言中的多步求值。因此我们应当做的是放宽 11.3.1 的要求，只要求每一个高层求值步都对应某一串低层步：]

#block(above: 0.3em, below: 0.3em, width: 100%)[
  #align(center)[$"if" t ->_E t' ", then" e(t) ->_I^* e(t')$]
]

#bi[A final subtlety is that the other direction—i.e., the fact that reductions of a desugared term can always be “mapped back” to reductions of the original term—requires a little care to state precisely, since the elimination of a desugared ascription takes two steps, and after the first step the low-level term does not correspond to the desugaring of either the original term with a high-level ascription or the term in which it has been eliminated. What is true, though, is that the first reduction of a desugared term can always be “completed” by taking it one more step to reach the desugaring of another high-level term. Formally, if $e(t) ->_I s$, then $s ->^* e(t')$, with $t ->_E t'$.][最后一个微妙之处是另一个方向——即脱糖后的项的归约总能「映射回」原项的归约——要精确陈述需要一点小心，因为脱糖后的类型归属的消除需要两步，而在第一步之后，低层项既不对应于带高层类型归属的原项的脱糖，也不对应于已将其消除后的项的脱糖。但确实成立的是：脱糖后项的第一步归约总可以「补全」，再走一步即到达另一个高层项的脱糖。形式地，若 $e(t) ->_I s$，则 $s ->^* e(t')$，其中 $t ->_E t'$。]

#thm("Solution", "解答", "11.5.1", "", "")

#bi[Here is what you need to add:][你需要添加的内容如下：]
