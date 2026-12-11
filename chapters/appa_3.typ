#import "../template.typ": *

// 附录 A（第 3/4 部分）：部分习题解答（承 appa2，接 appa4）

// 模板中的 #code 在 Typst 0.13 下只接受字符串（raw 不收数组）；按 ch04.typ 的做法本地重定义，样式一致。
#let code(lines) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em),
  breakable: false,
  {
    set par(leading: 0.5em)
    text(font: mono-font, size: 8.2pt,
      lines.map(l => l).join(linebreak()))
  }
)

#code((
  "S ∧ T =  {m_l : M_l   l ∈ 1..q}",
  "           if S = {k_j : S_j   j ∈ 1..m},  T = {l_i : T_i   i ∈ 1..n},",
  "           where {m_l} = {k_j} ∪ {l_i},",
  "                 M_l = S_j ∧ T_i    for each m_l = k_j = l_i,",
  "                 M_l = S_j          if m_l = k_j occurs only in S,",
  "                 M_l = T_i          if m_l = l_i occurs only in T,",
  "                 fail               otherwise",
))

#bi[In the arrow case of the first algorithm, the call to the second algorithm may result in failure; in this case the first algorithm falls through to the last case and the result is $"Top"$.][
  在第一个算法（$or$）的箭头情形中，对第二个算法（$and$）的调用可能失败；此时第一个算法落到最后一个情形，结果为 $"Top"$。
]

#bi[For example $"Bool" -> "Top" or {} -> "Top" = "Top"$.][例如 $"Bool" -> "Top" or {} -> "Top" = "Top"$。]

#p2[It is easy to check that $or$ and $and$ are total functions (i.e., never diverge): just note that the total size of $S$ and $T$ is always reduced in recursive calls.][
  很容易验证 $or$ 与 $and$ 都是全函数（即永不发散）：只需注意在递归调用中 $S$ 与 $T$ 的总规模总是在减小。
]

#bi[Also, the $and$ algorithm never fails when its inputs are bounded below:][此外，当输入有下界时，$and$ 算法绝不会失败：]

#thm("Lemma", "引理", "A.10", "", "")

#bi[If $L <: S$ and $L <: T$, then $S and T = M$ for some $M$. #h(1fr) □][若 $L <: S$ 且 $L <: T$，则对某个 $M$ 有 $S and T = M$。#h(1fr) □]

#bi[*Proof:* By induction on the size of $S$ (or, equivalently, $T$), with a case analysis on the shapes of $S$ and $T$.][
  *证明：*对 $S$ 的规模（等价地，对 $T$ 的规模）作归纳，并对 $S$ 与 $T$ 的形状作情形分析。
]

#bi[If either $S$ or $T$ is $"Top"$, then one of the first two cases in the definition applies, and the result is either $T$ or $S$, respectively.][
  若 $S$ 或 $T$ 之一为 $"Top"$，则定义中的前两种情形之一适用，结果分别为 $T$ 或 $S$。
]

#bi[The cases where $S$ and $T$ have different shapes cannot occur, since the inversion lemma for the subtype relation (15.3.2) would make inconsistent demands on the shape of $L$; for example, if $S$ is an arrow, then so must $L$ be, but if $T$ is a record, then so is $L$. So we have three cases left.][
  $S$ 与 $T$ 形状不同的情形不可能出现，因为子类型关系的反演引理（15.3.2）会对 $L$ 的形状提出互相矛盾的要求；例如，若 $S$ 是箭头，则 $L$ 也必须是箭头，但若 $T$ 是记录，则 $L$ 也是记录。于是只剩下三种情形。
]

#bi[If both $S$ and $T$ are $"Bool"$, then the third case in the definition applies and we are finished.][若 $S$ 与 $T$ 都是 $"Bool"$，则定义中的第三种情形适用，证毕。]

#bi[Suppose instead that $S = S_1 -> S_2$ and $T = T_1 -> T_2$. The totality of the $or$ algorithm tells us that the first recursive call returns some type $J_1$.][
  反之，设 $S = S_1 -> S_2$、$T = T_1 -> T_2$。$or$ 算法的全性告诉我们，第一次递归调用会返回某个类型 $J_1$。
]

#bi[Also, by the inversion lemma, $L$ must have the form $L_1 -> L_2$ with $L_2 <: S_2$ and $L_2 <: T_2$. That is, $L_2$ is a common lower bound of $S_2$ and $T_2$, so the induction hypothesis applies and tells us that $S_2 and L_2$ does not fail, but rather returns a type $M_2$. So $S and T = J_1 -> M_2$.][
  又由反演引理，$L$ 必形如 $L_1 -> L_2$，且 $L_2 <: S_2$、$L_2 <: T_2$。也就是说，$L_2$ 是 $S_2$ 与 $T_2$ 的公共下界，故归纳假设适用，并告诉我们 $S_2 and L_2$ 不会失败，而是返回某个类型 $M_2$。于是 $S and T = J_1 -> M_2$。
]

#bi[Finally, suppose that $S = {k_j : S_j | j in 1..m}$ and $T = {l_i : T_i | i in 1..n}$. By the inversion lemma, $L$ must be a record type whose labels include all the labels that occur in either of $S$ and $T$.][
  最后，设 $S = {k_j : S_j | j in 1..m}$、$T = {l_i : T_i | i in 1..n}$。由反演引理，$L$ 必是一个记录类型，其标签包含 $S$ 与 $T$ 中出现过的所有标签。
]

#bi[Moreover, for each label in both $S$ and $T$, the inversion lemma tells us that the corresponding field in $L$ is a common subtype of the fields in $S$ and $T$. This assures us that the recursive calls to the $and$ algorithm for the common labels all succeed. #h(1fr) □][
  此外，对 $S$ 与 $T$ 共有的每个标签，反演引理告诉我们 $L$ 中相应的字段是 $S$ 与 $T$ 中字段的公共子类型。这就保证了针对公共标签对 $and$ 算法的递归调用全部成功。#h(1fr) □
]

#p2[Now let us verify that these definitions calculate joins and meets. The argument is divided into two parts: Proposition A.11 shows that the calculated meet is a lower bound of $S$ and $T$ and the join is an upper bound; Proposition A.12 shows that the calculated meet is greater than every common lower bound of $S$ and $T$ and the join less than every common upper bound.][
  现在我们来验证这些定义确实算出了并与交。论证分两部分：命题 A.11 表明算出的交是 $S$ 与 $T$ 的下界、算出的并是上界；命题 A.12 表明算出的交大于 $S$ 与 $T$ 的每个公共下界，而算出的并小于每个公共上界。
]

#thm("Proposition", "命题", "A.11", "", "")

#bi[1. If $S or T = J$, then $S <: J$ and $T <: J$. 2. If $S and T = M$, then $M <: S$ and $M <: T$. #h(1fr) □][
  1. 若 $S or T = J$，则 $S <: J$ 且 $T <: J$。2. 若 $S and T = M$，则 $M <: S$ 且 $M <: T$。#h(1fr) □
]

#bi[*Proof:* By a straightforward induction on the size of a “derivation” of $S and T = M$ or $S or T = J$ (i.e., the number of recursive calls to the definitions of $and$ and $or$ needed to calculate $M$ or $J$). #h(1fr) □][
  *证明：*对 $S and T = M$（或 $S or T = J$）的「推导」规模作直接归纳（即计算 $M$ 或 $J$ 时对 $and$ 与 $or$ 定义所需的递归调用次数）。#h(1fr) □
]

#thm("Proposition", "命题", "A.12", "", "")

#bi[1. Suppose that $S or T = J$ and, for some $U$, that $S <: U$ and $T <: U$. Then $J <: U$. 2. Suppose that $S and T = M$ and, for some $L$, that $L <: S$ and $L <: T$. Then $L <: M$. #h(1fr) □][
  1. 设 $S or T = J$，且对某个 $U$ 有 $S <: U$ 与 $T <: U$。则 $J <: U$。2. 设 $S and T = M$，且对某个 $L$ 有 $L <: S$ 与 $L <: T$。则 $L <: M$。#h(1fr) □
]

#bi[*Proof:* The two parts are proved together, by induction on the sizes of $S$ and $T$ (actually, induction on almost anything will do). Given $S$ and $T$, we consider the two parts in turn.][
  *证明：*两部分一起证明，对 $S$ 与 $T$ 的规模作归纳（其实对几乎任何东西作归纳都行）。给定 $S$ 与 $T$，我们依次考虑这两部分。
]

#bi[For part (1), proceed by cases on the form of $U$. If $U$ is $"Top"$, then we are done, since $J <: "Top"$ no matter what $J$ is. If $U = "Bool"$, then the inversion lemma (15.3.2) tells us that $S$ and $T$ must also be $"Bool"$, so $J = "Bool"$ and we are finished. The other cases are more interesting.][
  对第（1）部分，按 $U$ 的形式作情形分析。若 $U$ 为 $"Top"$，则证毕，因为无论 $J$ 是什么都有 $J <: "Top"$。若 $U = "Bool"$，则反演引理（15.3.2）告诉我们 $S$ 与 $T$ 也必为 $"Bool"$，故 $J = "Bool"$，证毕。其余情形更有意思。
]

#bi[If $U = U_1 -> U_2$, then, by the inversion lemma, $S = S_1 -> S_2$ and $T = T_1 -> T_2$, with $U_1 <: S_1$, $U_1 <: T_1$, $S_2 <: U_2$, and $T_2 <: U_2$.][
  若 $U = U_1 -> U_2$，则由反演引理，$S = S_1 -> S_2$、$T = T_1 -> T_2$，且 $U_1 <: S_1$、$U_1 <: T_1$、$S_2 <: U_2$、$T_2 <: U_2$。
]

#bi[By the induction hypothesis, the meet $M_1$ of $S_1$ and $T_1$ lies above $U_1$, while the join $J_2$ of $S_2$ and $T_2$ lies below $U_2$. By $"S-Arrow"$, $M_1 -> J_2 <: U_1 -> U_2$.][
  由归纳假设，$S_1$ 与 $T_1$ 的交 $M_1$ 位于 $U_1$ 之上，而 $S_2$ 与 $T_2$ 的并 $J_2$ 位于 $U_2$ 之下。由 $"S-Arrow"$ 得 $M_1 -> J_2 <: U_1 -> U_2$。
]

#bi[If $U$ is a record type, then, by the inversion lemma, so are $S$ and $T$. Moreover, the labels of $S$ and $T$ are supersets of the labels of $U$, and the type of every field in $U$ is a supertype of the corresponding fields in $S$ and $T$.][
  若 $U$ 是记录类型，则由反演引理，$S$ 与 $T$ 也是记录类型。此外，$S$ 与 $T$ 的标签集是 $U$ 的标签集的超集，且 $U$ 中每个字段的类型都是 $S$ 与 $T$ 中对应字段的超类型。
]

#bi[Thus, the join of $S$ and $T$ will contain at least the labels of $U$, and (by the induction hypothesis) the fields of the join will be subtypes of the corresponding fields of $U$. By $"S-Rcd"$, $J <: U$.][
  因此，$S$ 与 $T$ 的并至少包含 $U$ 的标签，且（由归纳假设）并的各个字段是对应于 $U$ 中字段的子类型。由 $"S-Rcd"$ 得 $J <: U$。
]

#bi[For part (2), we again proceed by cases on the forms of $S$ and $T$. If either is $"Top"$, then the meet is the other, and the result is immediate. The cases where $S$ and $T$ have different (non-$"Top"$) shapes cannot occur, as we saw in the proof of A.10. If both are $"Bool"$, then the result is again immediate. The remaining cases ($S$ and $T$ both arrows or both records) are more interesting.][
  对第（2）部分，我们同样按 $S$ 与 $T$ 的形式作情形分析。若其中之一为 $"Top"$，则交就是另一个，结论直接可得。$S$ 与 $T$ 形状不同（且均非 $"Top"$）的情形不可能出现，正如在 A.10 的证明中所见。若两者都是 $"Bool"$，结论同样直接可得。剩下的情形（$S$ 与 $T$ 都是箭头，或都是记录）更有意思。
]

#bi[If $S = S_1 -> S_2$ and $T = T_1 -> T_2$, then by the inversion lemma we must have $L = L_1 -> L_2$, with $S_1 <: L_1$, $T_1 <: L_1$, $L_2 <: S_2$, and $L_2 <: T_2$.][
  若 $S = S_1 -> S_2$ 且 $T = T_1 -> T_2$，则由反演引理必有 $L = L_1 -> L_2$，且 $S_1 <: L_1$、$T_1 <: L_1$、$L_2 <: S_2$、$L_2 <: T_2$。
]

#bi[By the induction hypothesis, the join $J_1$ of $S_1$ and $T_1$ lies below $L_1$, while the meet $M_2$ of $S_2$ and $T_2$ lies above $L_2$. By $"S-Arrow"$, $L_1 -> L_2 <: J_1 -> M_2$.][
  由归纳假设，$S_1$ 与 $T_1$ 的并 $J_1$ 位于 $L_1$ 之下，而 $S_2$ 与 $T_2$ 的交 $M_2$ 位于 $L_2$ 之上。由 $"S-Arrow"$ 得 $L_1 -> L_2 <: J_1 -> M_2$。
]

#bi[If $S$ and $T$ are record types, then, by the inversion lemma, so is $L$. Furthermore, $L$ must have all the labels of $S$ and $T$ (and perhaps more), and the corresponding fields must be in the subtype relation.][
  若 $S$ 与 $T$ 是记录类型，则由反演引理，$L$ 也是。此外，$L$ 必须具有 $S$ 与 $T$ 的全部标签（可能还更多），且对应字段之间必须满足子类型关系。
]

#bi[Now, for each label $m_l$ in the meet $M$ of $S$ and $T$, there are three possibilities. If $m_l$ occurs in both $S$ and $T$, then its type in $M$ is the meet of its types in $S$ and $T$, and the corresponding type in $L$ is a subtype of the one in $M$ by the induction hypothesis.][
  现在，对 $S$ 与 $T$ 的交 $M$ 中的每个标签 $m_l$，有三种可能。若 $m_l$ 在 $S$ 与 $T$ 中都出现，则它在 $M$ 中的类型是它在 $S$ 与 $T$ 中类型的交，而由归纳假设，$L$ 中相应的类型是 $M$ 中该类型的子类型。
]

#bi[On the other hand, if $m_l$ occurs only in $S$, then the corresponding type in $M$ is the same as in $S$, and we already know that the type in $L$ is smaller. The case where $m_l$ occurs only in $T$ is similar. #h(1fr) □][
  另一方面，若 $m_l$ 只在 $S$ 中出现，则它在 $M$ 中的类型与在 $S$ 中相同，而我们已经知道 $L$ 中的类型更小。$m_l$ 只在 $T$ 中出现的情形类似。#h(1fr) □
]

#thm("Solution", "解答", "16.3.3", "", "")

#bi[The minimal type of this term is $"Top"$—the join of $"Bool"$ and ${}$.][这个项的最小类型是 $"Top"$——即 $"Bool"$ 与 ${}$ 的并。]

#bi[However, the fact that this term is typable should probably be viewed as a weakness in our language, since it is hard to imagine that the programmer really intended to write this expression—after all, no operations can be performed on a value of type $"Top"$, so there is little point in computing it in the first place!][
  不过，这个项竟然可定型，大概应被视为我们语言的一处弱点，因为很难想象程序员真的有意写这种表达式——毕竟，对类型为 $"Top"$ 的值无法进行任何操作，那么计算它本身也就没什么意义！
]

#bi[There are two possible responses to this weakness. One is simply to remove $"Top"$ from the system and make $or$ a partial operation. The other is to keep $"Top"$, but make the typechecker generate a warning whenever it encounters a term whose minimal type is $"Top"$.][
  对这一弱点有两种可能的应对。一种是干脆从系统中去掉 $"Top"$，令 $or$ 成为部分运算。另一种是保留 $"Top"$，但让类型检查器在遇到最小类型为 $"Top"$ 的项时发出警告。
]

#thm("Solution", "解答", "16.3.4", "", "")

#bi[Handling $"Ref"$ types is straightforward. We simply add one clause to the meet and join algorithms:][处理 $"Ref"$ 类型是直接的。我们只需给交与并的算法各加一个子句：]

#code((
  "S ∨ T  =  Ref(T_1)   if S = Ref(S_1), T = Ref(T_1), S_1 <: T_1, and T_1 <: S_1",
  "       |  . . .",
  "       |  . . .",
  "",
  "S ∧ T  =  Ref(T_1)   if S = Ref(S_1), T = Ref(T_1), S_1 <: T_1, and T_1 <: S_1",
  "       |  . . .",
  "       |  . . .",
))

#bi[When we refine $"Ref"$ with $"Source"$ and $"Sink"$ constructors, however, we encounter a major difficulty: the subtype relation no longer has joins (or meets)!][
  然而，当我们用 $"Source"$ 与 $"Sink"$ 构造子细化 $"Ref"$ 时，会遇到一个重大困难：子类型关系不再具有并（也不再具有交）！
]

#bi[For example, the types $"Ref" {a:"Nat",b:"Bool"}$ and $"Ref" {a:"Nat"}$ are subtypes of both $"Source" {a:"Nat"}$ and $"Sink" {a:"Nat",b:"Bool"}$, but these types have no common lower bound.][
  例如，类型 $"Ref" {a:"Nat",b:"Bool"}$ 与 $"Ref" {a:"Nat"}$ 都是 $"Source" {a:"Nat"}$ 和 $"Sink" {a:"Nat",b:"Bool"}$ 的子类型，但后两个类型没有公共下界。
]

#bi[There are various ways to address this difficulty. Perhaps the simplest is to add either $"Source"$ or $"Sink"$, but not both, to the system. For many application domains, this will suffice.][
  应对这一困难有多种办法。也许最简单的做法是只把 $"Source"$ 或 $"Sink"$ 之一（而非两者）加入系统。对许多应用领域来说，这就够了。
]

#bi[For example, for the refined implementation of classes in §18.12, we need just $"Source"$. In a concurrent language with channel types (§15.5), on the other hand, we might prefer to have just $"Sink"$, since this will give us the ability to define a server process and pass around just the “send capability” on its access channel (the receive capability is needed only by the server process itself).][
  例如，§18.12 中精细化的类实现只需要 $"Source"$。另一方面，在带通道类型（§15.5）的并发语言中，我们也许更希望只有 $"Sink"$，因为这样我们就能定义一个服务器进程，并且只在其访问通道上传递「发送能力」（接收能力只有服务器进程自己才需要）。
]

#bi[With just $"Source"$ types, the join algorithm remains complete when refined as follows (we also need the $"Ref"$ clause from above; analogous clauses are added to the meet algorithm):][
  若只有 $"Source"$ 类型，按下述方式细化后并算法仍是完备的（我们还需要上面那条 $"Ref"$ 子句；交算法中也加入类似的子句）：
]

#code((
  "S ∨ T  =  Source(J_1)   if S = Ref(S_1),    T = Ref(T_1),    S_1 ∨ T_1 = J_1",
  "       |  Source(J_1)   if S = Source(S_1), T = Source(T_1), S_1 ∨ T_1 = J_1",
  "       |  Source(J_1)   if S = Ref(S_1),    T = Source(T_1), S_1 ∨ T_1 = J_1",
  "       |  Source(J_1)   if S = Source(S_1), T = Ref(T_1),    S_1 ∨ T_1 = J_1",
  "       |  . . .",
))

#bi[A different solution (suggested by Hennessy and Riely, 1998) is to refine the $"Ref"$ type constructor so that, instead of one argument, it takes two: the elements of $"Ref" S T$ are reference cells that can be used to store elements of type $S$ and retrieve elements of type $T$.][
  另一种不同的解法（由 Hennessy 与 Riely 于 1998 年提出）是细化 $"Ref"$ 类型构造子，使它接受两个参数而不是一个：$"Ref" S T$ 的元素是引用单元，可用来存放类型为 $S$ 的元素、取出类型为 $T$ 的元素。
]

#bi[The new $"Ref"$ is contravariant in its first parameter and covariant in its second. Now $"Sink" S$ can be defined as an abbreviation for $"Ref" S "Top"$, and $"Source" T$ can be defined as $"Ref" "Bot" T$.][
  新的 $"Ref"$ 在其第一个参数上逆变、在第二个参数上协变。现在 $"Sink" S$ 可定义为 $"Ref" S "Top"$ 的缩写，而 $"Source" T$ 可定义为 $"Ref" "Bot" T$。
]

#thm("Solution", "解答", "16.4.1", "", "")

#bi[Yes:][是：]

#rule-box(
  label: "TA-If",
  premises: (
    ([$Gamma tack t_1 : T_1$], [$T_1 = "Bot"$]),
    ([$Gamma tack t_2 : T_2$],),
    ([$Gamma tack t_3 : T_3$],),
    ([$T_2 or T_3 = T$],),
  ),
  conclusion: (([$Gamma tack "if" t_1 "then" t_2 "else" t_3 : T$],),),
)

#bi[The alternative rule][另一种规则]

#rule-box(
  label: "TA-If",
  premises: (
    ([$Gamma tack t_1 : T_1$], [$T_1 = "Bot"$]),
    ([$Gamma tack t_2 : T_2$],),
    ([$Gamma tack t_3 : T_3$],),
  ),
  conclusion: (([$Gamma tack "if" t_1 "then" t_2 "else" t_3 : T$],),),
)

#bi[is appealing, and would be safe (since $"Bot"$ is empty, the evaluation of $t_1$ can never yield a regular result), but this rule would assign some types to terms that cannot be assigned by the declarative typing rules; choosing it would break Theorem 16.2.4.][
  很有吸引力，而且会是安全的（因为 $"Bot"$ 是空的，$t_1$ 的求值永远不会得到正常结果），但这条规则会给某些项赋予声明式定型规则无法赋予的类型；采用它就会破坏定理 16.2.4。
]

#thm("Solution", "解答", "17.3.1", "", "")

#bi[The solution just requires transcribing the algorithms from Exercise 16.3.2.][解答只需把练习 16.3.2 中的算法转写出来。]

#code((
  "let rec join tyS tyT =",
  "  match (tyS,tyT) with",
  "    (TyArr(tyS1,tyS2),TyArr(tyT1,tyT2)) →",
  "      (try TyArr(meet tyS1 tyT1, join tyS2 tyT2)",
  "       with Not_found → TyTop)",
  "  | (TyBool,TyBool) →",
  "      TyBool",
  "  | (TyRecord(fS), TyRecord(fT)) →",
  "      let labelsS = List.map (fun (li,_) → li) fS in",
  "      let labelsT = List.map (fun (li,_) → li) fT in",
  "      let commonLabels =",
  "        List.find_all (fun l → List.mem l labelsT) labelsS in",
  "      let commonFields =",
  "        List.map (fun li →",
  "          let tySi = List.assoc li fS in",
  "          let tyTi = List.assoc li fT in",
  "          (li, join tySi tyTi))",
  "        commonLabels in",
  "      TyRecord(commonFields)",
  "  | _ →",
  "      TyTop",
  "and meet tyS tyT =",
  "  match (tyS,tyT) with",
  "    (TyArr(tyS1,tyS2),TyArr(tyT1,tyT2)) →",
  "      TyArr(join tyS1 tyT1, meet tyS2 tyT2)",
  "  | (TyBool,TyBool) →",
  "      TyBool",
  "  | (TyRecord(fS), TyRecord(fT)) →",
  "      let labelsS = List.map (fun (li,_) → li) fS in",
  "      let labelsT = List.map (fun (li,_) → li) fT in",
  "      let allLabels =",
  "        List.append",
  "          labelsS",
  "          (List.find_all",
  "             (fun l → not (List.mem l labelsS)) labelsT) in",
  "      let allFields =",
  "        List.map (fun li →",
  "          if List.mem li allLabels then",
  "            let tySi = List.assoc li fS in",
  "            let tyTi = List.assoc li fT in",
  "            (li, meet tySi tyTi)",
  "          else if List.mem li labelsS then",
  "            (li, List.assoc li fS)",
  "          else",
  "            (li, List.assoc li fT))",
  "        allLabels in",
  "      TyRecord(allFields)",
  "  | _ →",
  "      raise Not_found",
  "let rec typeof ctx t =",
  "  match t with",
  "    ...",
  "  | TmTrue(fi) →",
  "      TyBool",
  "  | TmFalse(fi) →",
  "      TyBool",
  "  | TmIf(fi,t1,t2,t3) →",
  "      if subtype (typeof ctx t1) TyBool then",
  "        join (typeof ctx t2) (typeof ctx t3)",
  "      else error fi \u{22}guard of conditional not a boolean\u{22}",
))

#thm("Solution", "解答", "17.3.2", "", "")

#bi[See the $"rcsubbot"$ implementation.][参见 $"rcsubbot"$ 实现。]

#thm("Solution", "解答", "18.6.1", "", "")

#code((
  "DecCounter = {get:Unit→Nat, inc:Unit→Unit, reset:Unit→Unit,",
  "              dec:Unit→Unit};",
  "decCounterClass =",
  "  λr:CounterRep.",
  "  let super = resetCounterClass r in",
  "  {get   = super.get,",
  "   inc   = super.inc,",
  "   reset = super.reset,",
  "   dec   = λ_:Unit. r.x:=pred(!(r.x))};",
))

#thm("Solution", "解答", "18.7.1", "", "")

#code((
  "BackupCounter2 = {get:Unit→Nat, inc:Unit→Unit,",
  "                  reset:Unit→Unit, backup: Unit→Unit,",
  "                  reset2:Unit→Unit, backup2: Unit→Unit};",
  "BackupCounterRep2 = {x: Ref Nat, b: Ref Nat, b2: Ref Nat};",
  "backupCounterClass2 =",
  "  λr:BackupCounterRep2.",
  "  let super = backupCounterClass r in",
  "  {get = super.get, inc = super.inc,",
  "   reset = super.reset, backup = super.backup,",
  "   reset2 = λ_:Unit. r.x:=!(r.b2),",
  "   backup2 = λ_:Unit. r.b2:=!(r.x)};",
))

#thm("Solution", "解答", "18.11.1", "", "")

#code((
  "instrCounterClass =",
  "  λr:InstrCounterRep.",
  "  λself: Unit→InstrCounter.",
  "  λ_:Unit.",
  "  let super = setCounterClass r self unit in",
  "  {get      = λ_:Unit. (r.a:=succ(!(r.a)); super.get unit),",
  "   set      = λi:Nat. (r.a:=succ(!(r.a)); super.set i),",
  "   inc      = super.inc,",
  "   accesses = λ_:Unit. !(r.a)};",
  "",
  "ResetInstrCounter = {get:Unit→Nat, set:Nat→Unit,",
  "                     inc:Unit→Unit, accesses:Unit→Nat,",
  "                     reset:Unit→Unit};",
  "",
  "resetInstrCounterClass =",
  "  λr:InstrCounterRep.",
  "  λself: Unit→ResetInstrCounter.",
  "  λ_:Unit.",
  "  let super = instrCounterClass r self unit in",
  "  {get      = super.get,",
  "   set      = super.set,",
  "   inc      = super.inc,",
  "   accesses = super.accesses,",
  "   reset    = λ_:Unit. r.x:=0};",
  "",
  "BackupInstrCounter = {get:Unit→Nat, set:Nat→Unit,",
  "                      inc:Unit→Unit, accesses:Unit→Nat,",
  "                      backup:Unit→Unit, reset:Unit→Unit};",
  "BackupInstrCounterRep = {x: Ref Nat, a: Ref Nat, b: Ref Nat};",
  "",
  "backupInstrCounterClass =",
  "  λr:BackupInstrCounterRep.",
  "  λself: Unit→BackupInstrCounter.",
  "  λ_:Unit.",
  "  let super = resetInstrCounterClass r self unit in",
  "  {get      = super.get,",
  "   set      = super.set,",
  "   inc      = super.inc,",
  "   accesses = super.accesses,",
  "   reset    = λ_:Unit. r.x:=!(r.b),",
  "   backup   = λ_:Unit. r.b:=!(r.x)};",
  "",
  "newBackupInstrCounter =",
  "  λ_:Unit. let r = {x=ref 1, a=ref 0, b=ref 0} in",
  "           fix (backupInstrCounterClass r) unit;",
))

#thm("Solution", "解答", "18.13.1", "", "")

#bi[One way to test for identity is using reference cells. We extend the internal representation of our objects with an instance variable $"id"$ of type $"Ref" "Nat"$][
  检验同一性的一种办法是利用引用单元。我们给对象的内部表示增加一个类型为 $"Ref" "Nat"$ 的实例变量 $"id"$，
]

#code((
  "IdCounterRep = {x: Ref Nat, id: Ref (Ref Nat)};",
))

#bi[and an $"id"$ method that just returns the $"id"$ field:][以及一个只返回 $"id"$ 字段的 $"id"$ 方法：]

#code((
  "IdCounter = {get:Unit→Nat, inc:Unit→Unit, id:Unit→(Ref Nat)};",
  "idCounterClass =",
  "  λr:IdCounterRep.",
  "  {get = λ_:Unit. !(r.x),",
  "   inc = λ_:Unit. r.x:=succ(!(r.x)),",
  "   id  = λ_:Unit. !(r.id)};",
))

#bi[Now, the $"sameObject"$ function takes two objects with $"id"$ methods and checks whether the references returned by the $"id"$ methods are the same.][
  现在，函数 $"sameObject"$ 接受两个带 $"id"$ 方法的对象，并检查这两个 $"id"$ 方法返回的引用是否相同。
]

#code((
  "sameObject =",
  "  λa:{id:Unit→(Ref Nat)}. λb:{id:Unit→(Ref Nat)}.",
  "  ((b.id unit) := 1;",
  "   (a.id unit) := 0;",
  "   iszero (!(b.id unit)));",
))

#bi[The trick here is using aliasing to test whether two reference cells are the same: we make sure the second is non-zero, assign zero to the first, and test the second to see whether it has become zero.][
  这里的诀窍是用别名来判断两个引用单元是否相同：先确保第二个非零，再把零赋给第一个，然后检查第二个是否已变成零。
]

#thm("Solution", "解答", "19.4.1", "", "")

#bi[Since every class declaration must include an $"extends"$ clause, and since these clauses are not allowed to be cyclic, the chain of $"extends"$ clauses from every class must eventually end with $"Object"$.][
  由于每个类声明都必须包含 $"extends"$ 子句，而这些子句不允许成环，所以从任何类出发的 $"extends"$ 子句链最终必然终止于 $"Object"$。
]

#thm("Solution", "解答", "19.4.2", "", "")

#bi[One obvious improvements would be to combine the three typing rules for casting into one][一个明显的改进是把三条造型的定型规则合并为一条]

#rule-box(
  label: "T-Cast",
  premises: (([$Gamma tack t_0 : D$],),),
  conclusion: (([$Gamma tack (C) t_0 : C$],),),
)

#bi[and drop the concept of stupid casts. Another would be to omit constructors, since they do nothing anyway.][
  并去掉愚蠢造型的概念。另一个改进是省去构造子，因为它们本来就无所事事。
]

#thm("Solution", "解答", "19.4.6", "", "")

#bi[1. The formulation of interfaces for FJ is routine.][1. 为 FJ 表述接口是例行公事。]

#bi[2. Suppose we declare the following interfaces:][2. 假设我们声明如下接口：]

#code((
  "interface A {}",
  "interface B {}",
  "interface C extends A,B {}",
  "interface D extends A,B {}",
))

#bi[Then $C$ and $D$ have both $A$ and $B$ as common upper bounds, but no least upper bound.][
  那么 $C$ 与 $D$ 都以 $A$ 与 $B$ 为公共上界，却没有最小上界。
]

#bi[3. Instead of the standard algorithmic rule for conditional expressions,][3. 条件表达式不用标准的算法化规则，]

#rule-box(
  premises: (
    ([$Gamma tack t_1 : "boolean"$],),
    ([$Gamma tack t_2 : E_2$],),
    ([$Gamma tack t_3 : E_3$],),
    ([$E_2 or E_3 = E$],),
  ),
  conclusion: (([$Gamma tack t_1 ? t_2 : t_3 : E$],),),
)

#bi[Java uses the following restricted rules:][Java 使用下面这两条受限的规则：]

#rule-box(
  premises: (
    ([$Gamma tack t_1 : "boolean"$], [$Gamma tack t_2 : E_2$]),
    ([$Gamma tack t_3 : E_3$], [$E_2 <: E_3$]),
  ),
  conclusion: (([$Gamma tack t_1 ? t_2 : t_3 : E_3$],),),
)

#rule-box(
  premises: (
    ([$Gamma tack t_1 : "boolean"$], [$Gamma tack t_2 : E_2$]),
    ([$Gamma tack t_3 : E_3$], [$E_3 <: E_2$]),
  ),
  conclusion: (([$Gamma tack t_1 ? t_2 : t_3 : E_2$],),),
)

#bi[These are intuitively sound, but they interact poorly with the small-step style of operational semantics used for FJ—the type preservation property is actually false! (It is easy to construct an example that shows this.)][
  这两条规则直观上是可靠的，但它们与 FJ 所采用的小步风格操作语义配合得很糟——类型维型性实际上并不成立！（很容易构造一个反例来说明这一点。）
]

#thm("Solution", "解答", "19.4.7", "", "")

#bi[Surprisingly, handling $"super"$ is harder than handling $"self"$, since we need some way of remembering what class the “currently executing method body” came from. There are at least two ways to accomplish this:][
  令人意外的是，处理 $"super"$ 比处理 $"self"$ 更难，因为我们需要某种办法记住「当前正在执行的方法体」来自哪个类。至少有两条途径可以做到这一点：
]

#bi[1. Annotate terms with some indication of where $"super"$ references should be looked up. 2. Add a preprocessing step in which the whole class table is rewritten, transforming references to $"super"$ into references to $"this"$ with “mangled” names indicating which class they come from.][
  1. 给项加上某种标注，指明 $"super"$ 引用应在何处查找。2. 增加一个预处理步骤，重写整个类表，把对 $"super"$ 的引用改写为对 $"this"$ 的引用，并配上「改写过的」名字以指明它们来自哪个类。
]

#thm("Solution", "解答", "19.5.1", "", "")

#bi[Before giving the main proof, we develop some required lemmas. As always, the critical one (A.14) relates typing and substitution.][
  在给出主证明之前，我们先建立一些所需的引理。与往常一样，关键的一条（A.14）把定型与替换联系起来。
]

#thm("Lemma", "引理", "A.13", "", "")

#bi[If $"mtype"(m, D) = C -> C_0$, then $"mtype"(m, C) = C -> C_0$ for all $C <: D$. #h(1fr) □][
  若 $"mtype"(m, D) = C -> C_0$，则对所有 $C <: D$ 都有 $"mtype"(m, C) = C -> C_0$。#h(1fr) □
]

#bi[*Proof:* Straightforward induction on the derivation of $C <: D$.][*证明：*对 $C <: D$ 的推导作直接归纳。]

#bi[Note that, whether $m$ is defined in $"CT"(C)$ or not, $"mtype"(m, C)$ should be the same as $"mtype"(m, E)$ where $"CT"(C) = "class" C "extends" E { ... }$. #h(1fr) □][
  注意，无论 $m$ 是否定义在 $"CT"(C)$ 中，$"mtype"(m, C)$ 都应与 $"mtype"(m, E)$ 相同，其中 $"CT"(C) = "class" C "extends" E { ... }$。#h(1fr) □
]

#thm("Lemma", "引理", "A.14", [Term substitution preserves typing], [项替换保持定型])

#bi[If $Gamma, x : B tack t : D$ and $Gamma tack s : A$, where $A <: B$, then $Gamma tack [x |-> s]t : C$ for some $C <: D$. #h(1fr) □][
  若 $Gamma, x : B tack t : D$ 且 $Gamma tack s : A$，其中 $A <: B$，则对某个 $C <: D$ 有 $Gamma tack [x |-> s]t : C$。#h(1fr) □
]

#bi[*Proof:* By induction on the derivation of $Gamma, x : B tack t : D$. The intuitions are exactly the same as for the lambda-calculus with subtyping; details vary a little, of course. The most interesting cases are the last two.][
  *证明：*对 $Gamma, x : B tack t : D$ 的推导作归纳。直观与带子类型化的 lambda 演算完全相同；细节当然略有出入。最有意思的是最后两种情形。
]

#bi[*Case* $"T-Var"$: $t = x$, $x : D in Gamma$. If $x in.not x$, then the result is trivial since $[x |-> s]x = x$.][
  *情形* $"T-Var"$：$t = x$，$x : D in Gamma$。若 $x in.not x$，则结论平凡，因为 $[x |-> s]x = x$。
]

#bi[On the other hand, if $x = x_i$ and $D = B_i$, then, since $[x |-> s]x = s_i$, letting $C = A_i$ finishes the case.][
  另一方面，若 $x = x_i$ 且 $D = B_i$，则由 $[x |-> s]x = s_i$，取 $C = A_i$ 即完成本情形。
]

#bi[*Case* $"T-Field"$: $t = t_0 . f_i$, $Gamma, x : B tack t_0 : D_0$, $"fields"(D_0) = C f$, $D = C_i$.][
  *情形* $"T-Field"$：$t = t_0 . f_i$，$Gamma, x : B tack t_0 : D_0$，$"fields"(D_0) = C f$，$D = C_i$。
]

#bi[By the induction hypothesis, there is some $C_0$ such that $Gamma tack [x |-> s]t_0 : C_0$ and $C_0 <: D_0$. It is easy to check that $"fields"(C_0) = ("fields"(D_0), D g)$ for some $D g$. Therefore, by $"T-Field"$, $Gamma tack ([x |-> s]t_0) . f_i : C_i$.][
  由归纳假设，存在某个 $C_0$ 使得 $Gamma tack [x |-> s]t_0 : C_0$ 且 $C_0 <: D_0$。容易验证，对某个 $D g$ 有 $"fields"(C_0) = ("fields"(D_0), D g)$。因此由 $"T-Field"$ 得 $Gamma tack ([x |-> s]t_0) . f_i : C_i$。
]

#bi[*Case* $"T-Invk"$: $t = t_0 . m(t)$, $Gamma, x : B tack t_0 : D_0$, $"mtype"(m, D_0) = E -> D$, $Gamma, x : B tack t : C$, and $C <: E$.][
  *情形* $"T-Invk"$：$t = t_0 . m(t)$，$Gamma, x : B tack t_0 : D_0$，$"mtype"(m, D_0) = E -> D$，$Gamma, x : B tack t : C$，且 $C <: E$。
]

#bi[By the induction hypothesis, there are some $C_0$ and $C'$ such that $Gamma tack [x |-> s]t_0 : C_0$, $C_0 <: D_0$, $Gamma tack [x |-> s]t : C'$, and $C' <: C$.][
  由归纳假设，存在某些 $C_0$ 与 $C'$ 使得 $Gamma tack [x |-> s]t_0 : C_0$、$C_0 <: D_0$、$Gamma tack [x |-> s]t : C'$，且 $C' <: C$。
]

#bi[By Lemma A.13, $"mtype"(m, C_0) = E -> D$. Moreover, $C' <: E$ by the transitivity of $<:$. Therefore, by $"T-Invk"$, $Gamma tack [x |-> s]t_0 . m([x |-> s]t) : D$.][
  由引理 A.13，$"mtype"(m, C_0) = E -> D$。此外，由 $<:$ 的传递性得 $C' <: E$。因此由 $"T-Invk"$ 得 $Gamma tack [x |-> s]t_0 . m([x |-> s]t) : D$。
]

#bi[*Case* $"T-New"$: $t = "new" D(t)$, $"fields"(D) = D f$, $Gamma, x : B tack t : C$, $C <: D$.][
  *情形* $"T-New"$：$t = "new" D(t)$，$"fields"(D) = D f$，$Gamma, x : B tack t : C$，$C <: D$。
]

#bi[By the induction hypothesis, $Gamma tack [x |-> s]t : E$ for some $E$ with $E <: C$. We have $E <: D$ by the transitivity of $<:$. Therefore, by $"T-New"$, $Gamma tack "new" D([x |-> s]t) : D$.][
  由归纳假设，对某个满足 $E <: C$ 的 $E$ 有 $Gamma tack [x |-> s]t : E$。由 $<:$ 的传递性得 $E <: D$。因此由 $"T-New"$ 得 $Gamma tack "new" D([x |-> s]t) : D$。
]

#bi[*Case* $"T-UCast"$: $t = (D)t_0$, $Gamma, x : B tack t_0 : C$, $C <: D$.][
  *情形* $"T-UCast"$：$t = (D)t_0$，$Gamma, x : B tack t_0 : C$，$C <: D$。
]

#bi[By the induction hypothesis, there is some $E$ such that $Gamma tack [x |-> s]t_0 : E$ and $E <: C$. We have $E <: D$ by the transitivity of $<:$, which yields $Gamma tack (D)([x |-> s]t_0) : D$ by $"T-UCast"$.][
  由归纳假设，存在某个 $E$ 使得 $Gamma tack [x |-> s]t_0 : E$ 且 $E <: C$。由 $<:$ 的传递性得 $E <: D$，再由 $"T-UCast"$ 得到 $Gamma tack (D)([x |-> s]t_0) : D$。
]

#bi[*Case* $"T-DCast"$: $t = (D)t_0$, $Gamma, x : B tack t_0 : C$, $D <: C$, $D != C$.][
  *情形* $"T-DCast"$：$t = (D)t_0$，$Gamma, x : B tack t_0 : C$，$D <: C$，$D != C$。
]

#bi[By the induction hypothesis, there is some $E$ such that $Gamma tack [x |-> s]t_0 : E$ and $E <: C$. If $E <: D$ or $D <: E$, then $Gamma tack (D)([x |-> s]t_0) : D$ by $"T-UCast"$ or $"T-DCast"$, respectively.][
  由归纳假设，存在某个 $E$ 使得 $Gamma tack [x |-> s]t_0 : E$ 且 $E <: C$。若 $E <: D$ 或 $D <: E$，则分别由 $"T-UCast"$ 或 $"T-DCast"$ 得 $Gamma tack (D)([x |-> s]t_0) : D$。
]

#bi[On the other hand, if both $D !<: E$ and $E !<: D$, then $Gamma tack (D)([x |-> s]t_0) : D$ (with a stupid warning) by $"T-SCast"$.][
  另一方面，若 $D !<: E$ 与 $E !<: D$ 同时成立，则由 $"T-SCast"$ 得 $Gamma tack (D)([x |-> s]t_0) : D$（带一个愚蠢警告）。
]

#bi[*Case* $"T-SCast"$: $t = (D)t_0$, $Gamma, x : B tack t_0 : C$, $D !<: C$, $C !<: D$.][
  *情形* $"T-SCast"$：$t = (D)t_0$，$Gamma, x : B tack t_0 : C$，$D !<: C$，$C !<: D$。
]

#bi[By the induction hypothesis, there is some $E$ such that $Gamma tack [x |-> s]t_0 : E$ and $E <: C$. This means that $E !<: D$. (To see this, note that each class in FJ has just one super class. It follows that, if both $E <: C$ and $E <: D$, then either $C <: D$ or $D <: C$.) So $Gamma tack (D)([x |-> s]t_0) : D$ (with a stupid warning), by $"T-SCast"$. #h(1fr) □][
  由归纳假设，存在某个 $E$ 使得 $Gamma tack [x |-> s]t_0 : E$ 且 $E <: C$。这意味着 $E !<: D$。（要看出这一点，注意 FJ 中每个类只有一个超类。于是，若 $E <: C$ 且 $E <: D$，则必有 $C <: D$ 或 $D <: C$。）所以由 $"T-SCast"$ 得 $Gamma tack (D)([x |-> s]t_0) : D$（带一个愚蠢警告）。#h(1fr) □
]

#thm("Lemma", "引理", "A.15", [Weakening], [弱化])

#bi[If $Gamma tack t : C$, then $Gamma, x : D tack t : C$. #h(1fr) □][若 $Gamma tack t : C$，则 $Gamma, x : D tack t : C$。#h(1fr) □]

#bi[*Proof:* Straightforward induction. #h(1fr) □][*证明：*直接归纳。#h(1fr) □]

#thm("Lemma", "引理", "A.16", "", "")

#bi[If $"mtype"(m, C_0) = D -> C$, and $"mbody"(m, C_0) = (x, t)$, then for some $D_0$ we have $C_0 <: D_0$ and $x : D, "this" : D_0 tack t : C$. #h(1fr) □][
  若 $"mtype"(m, C_0) = D -> C$ 且 $"mbody"(m, C_0) = (x, t)$，则对某个 $D_0$ 有 $C_0 <: D_0$ 且 $x : D, "this" : D_0 tack t : C$。#h(1fr) □
]

#bi[*Proof:* By induction on the derivation of $"mbody"(m, C_0)$. The base case (where $m$ is defined in $C_0$) is easy since $m$ is defined in $"CT"(C_0)$ and the well-formedness of the class table implies that we must have derived $x : D, "this" : C_0 tack t : C$ by $"T-Method"$. The induction step is also straightforward. #h(1fr) □][
  *证明：*对 $"mbody"(m, C_0)$ 的推导作归纳。基础情形（$m$ 定义在 $C_0$ 中）很容易，因为 $m$ 定义在 $"CT"(C_0)$ 中，而类表的良构性蕴涵我们必须由 $"T-Method"$ 导出 $x : D, "this" : C_0 tack t : C$。归纳步也很直接。#h(1fr) □
]

#bi[We are now ready to give the proof of the type safety theorem.][现在我们可以给出类型安全定理的证明了。]

#bi[*Proof of Theorem 19.5.1:* By induction on a derivation of $t -> t'$, with a case analysis on the final rule. Note how stupid warnings are generated in the $"T-DCast"$ subcase, second from the end.][
  *定理 19.5.1 的证明：*对 $t -> t'$ 的推导作归纳，并对最后使用的规则作情形分析。注意倒数第二个 $"T-DCast"$ 子情形中愚蠢警告是如何产生的。
]

#bi[*Case* $"E-ProjNew"$: $t = "new" C_0(v) . f_i$, $t' = v_i$, $"fields"(C_0) = D f$.][
  *情形* $"E-ProjNew"$：$t = "new" C_0(v) . f_i$，$t' = v_i$，$"fields"(C_0) = D f$。
]

#bi[From the shape of $t$, we see that the final rule in the derivation of $Gamma tack t : C$ must be $"T-Field"$, with premise $Gamma tack "new" C_0(v) : D_0$, for some $D_0$, and that $C = D_i$.][
  由 $t$ 的形状可见，$Gamma tack t : C$ 的推导中最后一条规则必为 $"T-Field"$，其前提为 $Gamma tack "new" C_0(v) : D_0$（对某个 $D_0$），且 $C = D_i$。
]

#bi[Similarly, the last rule in the derivation of $Gamma tack "new" C_0(v) : D_0$ must be $"T-New"$, with premises $Gamma tack v : C$ and $C <: D$, and with $D_0 = C_0$. In particular, $Gamma tack v_i : C_i$, which finishes the case, since $C_i <: D_i$.][
  类似地，$Gamma tack "new" C_0(v) : D_0$ 的推导中最后一条规则必为 $"T-New"$，其前提为 $Gamma tack v : C$ 与 $C <: D$，且 $D_0 = C_0$。特别地，$Gamma tack v_i : C_i$，而 $C_i <: D_i$，本情形完成。
]

#bi[*Case* $"E-InvkNew"$: $t = ("new" C_0(v)) . m(u)$, $t' = [u/x, "new" C_0(v)/"this"]t_0$, $"mbody"(m, C_0) = (x, t_0)$.][
  *情形* $"E-InvkNew"$：$t = ("new" C_0(v)) . m(u)$，$t' = [u/x, "new" C_0(v)/"this"]t_0$，$"mbody"(m, C_0) = (x, t_0)$。
]

#bi[The final rules in the derivation of $Gamma tack t : C$ must be $"T-Invk"$ and $"T-New"$, with premises $Gamma tack "new" C_0(v) : C_0$, $Gamma tack u : C$, $C <: D$, and $"mtype"(m, C_0) = D -> C$.][
  $Gamma tack t : C$ 的推导中最后两条规则必为 $"T-Invk"$ 与 $"T-New"$，其前提为 $Gamma tack "new" C_0(v) : C_0$、$Gamma tack u : C$、$C <: D$ 以及 $"mtype"(m, C_0) = D -> C$。
]

#bi[By Lemma A.16, we have $x : D, "this" : D_0 tack t_0 : B$ for some $D_0$ and $B$, with $C_0 <: D_0$ and $B <: C$. By Lemma A.15, $Gamma, x : D, "this" : D_0 tack t_0 : B$.][
  由引理 A.16，对某些 $D_0$ 与 $B$ 有 $x : D, "this" : D_0 tack t_0 : B$，且 $C_0 <: D_0$、$B <: C$。由引理 A.15 得 $Gamma, x : D, "this" : D_0 tack t_0 : B$。
]

#bi[Then, by Lemma A.14, $Gamma tack [x |-> u, "this" |-> "new" C_0(v)]t_0 : E$ for some $E <: B$. By transitivity of $<:$, we obtain $E <: C$. Letting $C' = E$ completes the case.][
  然后由引理 A.14，对某个 $E <: B$ 有 $Gamma tack [x |-> u, "this" |-> "new" C_0(v)]t_0 : E$。由 $<:$ 的传递性得 $E <: C$。取 $C' = E$ 即完成本情形。
]

#bi[*Case* $"E-CastNew"$: $t = (D)("new" C_0(v))$, $C_0 <: D$, $t' = "new" C_0(v)$.][
  *情形* $"E-CastNew"$：$t = (D)("new" C_0(v))$，$C_0 <: D$，$t' = "new" C_0(v)$。
]

#bi[The proof of $Gamma tack (D)("new" C_0(v)) : C$ must end with $"T-UCast"$ since ending with $"T-SCast"$ or $"T-DCast"$ would contradict the assumption $C_0 <: D$. The premises of $"T-UCast"$ give us $Gamma tack "new" C_0(v) : C_0$ and $D = C$, finishing the case.][
  $Gamma tack (D)("new" C_0(v)) : C$ 的证明必以 $"T-UCast"$ 结束，因为以 $"T-SCast"$ 或 $"T-DCast"$ 结束会与假设 $C_0 <: D$ 矛盾。$"T-UCast"$ 的前提给出 $Gamma tack "new" C_0(v) : C_0$ 与 $D = C$，本情形完成。
]

#bi[The cases for the congruence rules are easy. We show just one:][同余规则的情形很容易。我们只展示一个：]

#bi[*Case* $"RC-Cast"$: $t = (D)t_0$, $t' = (D)t'_0$, $t_0 -> t'_0$. There are three subcases according to the last typing rule used.][
  *情形* $"RC-Cast"$：$t = (D)t_0$，$t' = (D)t'_0$，$t_0 -> t'_0$。按所用的最后一条定型规则，有三个子情形。
]

#bi[*Subcase* $"T-UCast"$: $Gamma tack t_0 : C_0$, $C_0 <: D$, $D = C$.][
  *子情形* $"T-UCast"$：$Gamma tack t_0 : C_0$，$C_0 <: D$，$D = C$。
]

#bi[By the induction hypothesis, $Gamma tack t'_0 : C'_0$ for some $C'_0 <: C_0$. By transitivity of $<:$, $C'_0 <: C$. Therefore, by $"T-UCast"$, $Gamma tack (C)t'_0 : C$ (with no additional stupid warning).][
  由归纳假设，对某个 $C'_0 <: C_0$ 有 $Gamma tack t'_0 : C'_0$。由 $<:$ 的传递性得 $C'_0 <: C$。因此由 $"T-UCast"$ 得 $Gamma tack (C)t'_0 : C$（没有额外的愚蠢警告）。
]

#bi[*Subcase* $"T-DCast"$: $Gamma tack t_0 : C_0$, $D <: C_0$, $D = C$.][
  *子情形* $"T-DCast"$：$Gamma tack t_0 : C_0$，$D <: C_0$，$D = C$。
]

#bi[By the induction hypothesis, $Gamma tack t'_0 : C'_0$ for some $C'_0 <: C_0$. If $C'_0 <: C$ or $C <: C'_0$, then $Gamma tack (C)t'_0 : C$ by $"T-UCast"$ or $"T-DCast"$ (without any additional stupid warning).][
  由归纳假设，对某个 $C'_0 <: C_0$ 有 $Gamma tack t'_0 : C'_0$。若 $C'_0 <: C$ 或 $C <: C'_0$，则分别由 $"T-UCast"$ 或 $"T-DCast"$ 得 $Gamma tack (C)t'_0 : C$（没有额外的愚蠢警告）。
]

#bi[On the other hand, if both $C'_0 !<: C$ and $C !<: C'_0$, then $Gamma tack (C)t'_0 : C$ with a stupid warning by $"T-SCast"$.][
  另一方面，若 $C'_0 !<: C$ 与 $C !<: C'_0$ 同时成立，则由 $"T-SCast"$ 得 $Gamma tack (C)t'_0 : C$，带一个愚蠢警告。
]

#bi[*Subcase* $"T-SCast"$: $Gamma tack t_0 : C_0$, $D !<: C_0$, $C_0 !<: D$, $D = C$. By the induction hypothesis, $Gamma tack t'_0 : C'_0$ for some $C'_0 <: C_0$. Then, both $C'_0 !<: C$ and $C !<: C'_0$ also hold. Therefore $Gamma tack (C)t'_0 : C$ with a stupid warning. #h(1fr) □][
  *子情形* $"T-SCast"$：$Gamma tack t_0 : C_0$，$D !<: C_0$，$C_0 !<: D$，$D = C$。由归纳假设，对某个 $C'_0 <: C_0$ 有 $Gamma tack t'_0 : C'_0$。于是 $C'_0 !<: C$ 与 $C !<: C'_0$ 也都成立。因此 $Gamma tack (C)t'_0 : C$，带一个愚蠢警告。#h(1fr) □
]

#thm("Solution", "解答", "20.1.1", "", "")

#code((
  "Tree = µX. <leaf:Unit, node:{Nat,X,X}>;",
  "leaf = <leaf=unit> as Tree;",
  "▶ leaf : Tree",
  "node = λn:Nat. λt1:Tree. λt2:Tree. <node={n,t1,t2}> as Tree;",
  "▶ node : Nat → Tree → Tree → Tree",
  "isleaf = λl:Tree. case l of <leaf=u> ⇒ true | <node=p> ⇒ false;",
  "▶ isleaf : Tree → Bool",
  "label = λl:Tree. case l of <leaf=u> ⇒ 0 | <node=p> ⇒ p.1;",
  "▶ label : Tree → Nat",
  "left = λl:Tree. case l of <leaf=u> ⇒ leaf | <node=p> ⇒ p.2;",
  "▶ left : Tree → Tree",
  "right = λl:Tree. case l of <leaf=u> ⇒ leaf | <node=p> ⇒ p.3;",
  "▶ right : Tree → Tree",
  "append = fix (λf:NatList→NatList→NatList.",
  "  λl1:NatList. λl2:NatList.",
  "  if isnil l1 then l2 else",
  "  cons (hd l1) (f (tl l1) l2));",
  "▶ append : NatList → NatList → NatList",
  "preorder = fix (λf:Tree→NatList. λt:Tree.",
  "  if isleaf t then nil else",
  "  cons (label t)",
  "  (append (f (left t)) (f (right t))));",
  "▶ preorder : Tree → NatList",
  "t1 = node 1 leaf leaf;",
  "t2 = node 2 leaf leaf;",
  "t3 = node 3 t1 t2;",
  "t4 = node 4 t3 t3;",
  "l = preorder t4;",
  "hd l;",
  "▶ 4 : Nat",
  "hd (tl l);",
  "▶ 3 : Nat",
  "hd (tl (tl l));",
  "▶ 1 : Nat",
))

#thm("Solution", "解答", "20.1.2", "", "")

#code((
  "fib = fix (λf: Nat→Nat→Stream. λm:Nat. λn:Nat. λ_:Unit.",
  "  {n, f n (plus m n)}) 0 1;",
  "▶ fib : Stream",
))

#thm("Solution", "解答", "20.1.3", "", "")

#code((
  "Counter = µC. {get:Nat, inc:Unit→C, dec:Unit→C,",
  "               reset:Unit→C, backup:Unit→C};",
  "c = let create =",
  "  fix (λcr: {x:Nat,b:Nat}→Counter. λs: {x:Nat,b:Nat}.",
  "    {get    = s.x,",
  "     inc    = λ_:Unit. cr {x=succ(s.x),b=s.b},",
  "     dec    = λ_:Unit. cr {x=pred(s.x),b=s.b},",
  "     backup = λ_:Unit. cr {x=s.x,b=s.x},",
  "     reset  = λ_:Unit. cr {x=s.b,b=s.b}  })",
  "  in create {x=0,b=0};",
  "▶ c : Counter",
))

#thm("Solution", "解答", "20.1.4", "", "")

#code((
  "D = µX. <nat:Nat, bool:Bool, fn:X→X>;",
  "lam = λf:D→D. <fn=f> as D;",
  "ap = λf:D. λa:D.",
  "  case f of",
  "    <nat=n> ⇒ divergeD unit",
  "  | <bool=b> ⇒ divergeD unit",
  "  | <fn=f> ⇒ f a;",
  "ifd = λb:D. λt:D. λe:D.",
  "  case b of",
  "    <nat=n> ⇒ divergeD unit",
  "  | <bool=b> ⇒ (if b then t else e)",
  "  | <fn=f> ⇒ divergeD unit;",
  "tru = <bool=true> as D;",
  "fls = <bool=false> as D;",
  "ifd fls one zro;",
  "▶ <nat=0> as D : D",
  "ifd fls one fls;",
  "▶ <bool=false> as D : D",
))

#bi[Readers who feel concerned about the fact that we can code ill-typed terms in this system should note that what we’ve done is to construct a data structure for representing the object language of untyped terms in the metalanguage of the simply typed lambda-calculus with recursive types.][
  对本系统中竟然能编码非良类型项这一事实感到不安的读者应当注意：我们所做的，是在带递归类型的简单类型 lambda 演算这一元语言中，构造一种用于表示无类型项这一对象语言的数据结构。
]

#bi[The fact that we can do this is no more surprising than the fact (which we’ve been using in the implementation chapters throughout the book) that we can represent terms of various typed and untyped lambda-calculi as data structures in ML.][
  能做到这一点，与另一件我们并不感到意外的事（全书各实现章节中一直在用）属于同一性质：我们可以把各种带类型与无类型 lambda 演算的项表示为 ML 中的数据结构。
]

#thm("Solution", "解答", "20.1.5", "", "")

#code((
  "lam = λf:D→D. <fn=f> as D;",
  "ap = λf:D. λa:D. case f of",
  "  <nat=n> ⇒ divergeD unit",
  "| <fn=f> ⇒ f a",
  "| <rcd=r> ⇒ divergeD unit;",
  "rcd = λfields:Nat→D. <rcd=fields> as D;",
  "prj = λf:D. λn:Nat. case f of",
  "  <nat=n> ⇒ divergeD unit",
  "| <fn=f> ⇒ divergeD unit",
  "| <rcd=r> ⇒ r n;",
  "myrcd = rcd (λn:Nat. if iszero 0 then zro",
  "  else if iszero (pred n) then one",
  "  else divergeD unit);",
))

#thm("Solution", "解答", "20.2.1", "", "")

#bi[Here are some of the more interesting examples in iso-recursive form:][下面是一些比较有意思的例子，以同构递归的形式给出：]

#code((
  "Hungry = µA. Nat → A;",
  "f = fix (λf: Nat→Hungry. λn:Nat. fold [Hungry] f);",
  "ff = fold [Hungry] f;",
  "ff1 = (unfold [Hungry] ff) 0;",
  "ff2 = (unfold [Hungry] ff1) 2;",
  "fixT =",
  "  λf:T→T.",
  "  (λx:(µA.A→T). f ((unfold [µA.A→T] x) x))",
  "  (fold [µA.A→T] (λx:(µA.A→T). f ((unfold [µA.A→T] x) x)));",
  "D = µX. X→X;",
  "lam = λf:D→D. fold [D] f;",
  "ap = λf:D. λa:D. (unfold [D] f) a;",
  "Counter = µC. {get:Nat, inc:Unit→C};",
  "c = let create = fix (λcr: {x:Nat}→Counter. λs: {x:Nat}.",
  "  fold [Counter]",
  "    {get = s.x,",
  "     inc = λ_:Unit. cr {x=succ(s.x)}})",
  "  in create {x=0};",
  "c1 = (unfold [Counter] c).inc unit;",
  "(unfold [Counter] c1).get;",
))

#thm("Solution", "解答", "21.1.7", "", "")

#code((
  "E2(∅)         = {a}          E2({a, b})    = {a, c}",
  "E2({a})       = {a}          E2({a, c})    = {a, b}",
  "E2({b})       = {a}          E2({b, c})    = {a, b}",
  "E2({c})       = {a, b}       E2({a, b, c}) = {a, b, c}",
))

#bi[The $E_2$-closed sets are ${a}$ and ${a, b, c}$. The $E_2$-consistent sets are $emptyset$, ${a}$, and ${a, b, c}$. The least fixed point of $E_2$ is ${a}$. The greatest fixed point is ${a, b, c}$.][
  $E_2$-闭集是 ${a}$ 与 ${a, b, c}$。$E_2$-一致集是 $emptyset$、${a}$ 与 ${a, b, c}$。$E_2$ 的最小不动点是 ${a}$，最大不动点是 ${a, b, c}$。
]

#thm("Solution", "解答", "21.1.9", "", "")

#bi[To prove the principle of ordinary induction on natural numbers, we proceed as follows. Define the generating function $F in P(N) -> P(N)$ by][
  为证明自然数上的普通归纳原则，我们如下进行。定义生成函数 $F in P(N) -> P(N)$ 为
]

#align(center)[$ F(X) = {0} union {i + 1 | i in X}. $]

#bi[Now, suppose we have a predicate (i.e., a set of numbers) $P$ such that $P(0)$ and such that $P(i)$ implies $P(i+1)$. Then, from the definition of $F$, it is easy to see that $X subset.eq P$ implies $F(X) subset.eq P$, i.e., $P$ is $F$-closed.][
  现在，设有一个谓词（即一个数集）$P$，满足 $P(0)$，且 $P(i)$ 蕴涵 $P(i+1)$。那么由 $F$ 的定义容易看出，$X subset.eq P$ 蕴涵 $F(X) subset.eq P$，即 $P$ 是 $F$-闭的。
]

#bi[By the induction principle, $mu F subset.eq P$. But $mu F$ is the whole set of natural numbers (indeed, this can be taken as the definition of the set of natural numbers), so $P(n)$ holds for all $n in N$.][
  由归纳原则得 $mu F subset.eq P$。但 $mu F$ 就是全体自然数之集（其实这可以取作自然数集的定义），故对所有 $n in N$ 都有 $P(n)$ 成立。
]

#bi[For lexicographic induction, define $F in P(N times N) -> P(N times N)$ to be][对于字典序归纳，定义 $F in P(N times N) -> P(N times N)$ 为]

#align(center)[$ F(X) = {(m, n) | forall (m', n') < (m, n), (m', n') in X}. $]

#bi[Now, suppose we have a predicate (i.e., a set of pairs of numbers) $P$ such that, whenever $P(m', n')$ for all $(m', n') < (m, n)$, we also have $P(m, n)$.][
  现在，设有一个谓词（即一个数对之集）$P$，使得只要对所有 $(m', n') < (m, n)$ 都有 $P(m', n')$，也就有 $P(m, n)$。
]

#bi[As before, from the definition of $F$, it is easy to see that $X subset.eq P$ implies $F(X) subset.eq P$, i.e., $P$ is $F$-closed. By the induction principle, $mu F subset.eq P$.][
  如前，由 $F$ 的定义容易看出 $X subset.eq P$ 蕴涵 $F(X) subset.eq P$，即 $P$ 是 $F$-闭的。由归纳原则得 $mu F subset.eq P$。
]

#bi[To finish, we must check that $mu F$ is indeed the set of all pairs of numbers (this is the only subtle bit of the argument). This can be argued in two steps. First, we remark that $N times N$ is $F$-closed (this is immediate from the definition of $F$).][
  要完成证明，我们还须验证 $mu F$ 确实是全体数对之集（这是论证中唯一微妙之处）。可分两步论证。首先指出 $N times N$ 是 $F$-闭的（这由 $F$ 的定义立得）。
]

#bi[Second, we show that no proper subset of $N times N$ is $F$-closed—i.e., $N times N$ is the smallest $F$-closed set. To see this, suppose there were a smaller $F$-closed set $Y$, and let $(m, n)$ be the smallest pair that does not belong to $Y$; by the definition of $F$, we see that $F(Y) subset.eq.not Y$, i.e., $Y$ is not closed—a contradiction.][
  其次，我们证明 $N times N$ 的任何真子集都不是 $F$-闭的——即 $N times N$ 是最小的 $F$-闭集。为此，假设存在更小的 $F$-闭集 $Y$，令 $(m, n)$ 为不属于 $Y$ 的最小对；由 $F$ 的定义可见 $F(Y) subset.eq.not Y$，即 $Y$ 不是闭的——矛盾。
]

#thm("Solution", "解答", "21.2.2", "", "")

#bi[Define a tree to be a partial function $T in {1, 2}^* ⇀ {->, times, "Top"}$ satisfying the following constraints:][
  把树定义为一个部分函数 $T in {1, 2}^* ⇀ {->, times, "Top"}$，满足以下约束：
]

#bi[• $T(bullet)$ is defined;][• $T(bullet)$ 有定义；]

#bi[• if $T(pi, sigma)$ is defined then $T(pi)$ is defined.][• 若 $T(pi, sigma)$ 有定义，则 $T(pi)$ 有定义。]

#bi[Note that occurrences of the symbols $->$, $times$, $"Top"$ in the nodes of a tree are completely unconstrained, e.g. a node with $"Top"$ can have non-trivial children, etc. As in §21.2, we overload the symbols $->$, $times$, and $"Top"$ to be also operators on trees.][
  注意，树结点中符号 $->$、$times$、$"Top"$ 的出现完全不受约束，例如一个标有 $"Top"$ 的结点可以有非平凡的子树，等等。与 §21.2 一样，我们把符号 $->$、$times$ 与 $"Top"$ 重载为树上的算子。
]

#bi[The set of all trees is taken as the universe $U$. The generating function $F$ is based on the familiar grammar for types:][
  全体树之集取作论域 $U$。生成函数 $F$ 基于熟悉的类型文法：
]

#align(center)[$ F(X) = {"Top"} union {T_1 times T_2 | T_1, T_2 in X} union {T_1 -> T_2 | T_1, T_2 in X}. $]

#bi[It can be seen from the definitions of $T$ and $U$ that $T subset.eq U$, so it makes sense to compare the sets in the equations of interest, $T = nu F$ and $T_f = mu F$. It remains to check that the equations are true.][
  由 $T$ 与 $U$ 的定义可见 $T subset.eq U$，因此在所关心的等式 $T = nu F$ 与 $T_f = mu F$ 中比较这些集合是有意义的。剩下要检验这些等式成立。
]

#bi[$T subset.eq nu F$ follows by the principle of coinduction from the fact that $T$ is $F$-consistent. To obtain $nu F subset.eq T$, we need to check, for any $T in nu F$, the two last conditions from Definition 21.2.1. This can be done by induction on the length of $pi$.][
  由 $T$ 是 $F$-一致的，依共归纳原则得 $T subset.eq nu F$。为得到 $nu F subset.eq T$，需对任意 $T in nu F$ 检验定义 21.2.1 中最后两个条件。这可通过对 $pi$ 的长度作归纳完成。
]

#bi[$mu F subset.eq T_f$ follows by the principle of induction from the fact that $T_f$ is $F$-closed. To obtain $T_f subset.eq mu F$, we argue, by induction on the size of $T$, that $T in T_f$ implies $T in mu F$. (The size of $T in T_f$ can be defined as the length of the longest sequence $pi in {1, 2}^*$ such that $T(pi)$ is defined.)][
  由 $T_f$ 是 $F$-闭的，依归纳原则得 $mu F subset.eq T_f$。为得到 $T_f subset.eq mu F$，我们对 $T$ 的规模作归纳，证明 $T in T_f$ 蕴涵 $T in mu F$。（$T in T_f$ 的规模可定义为使 $T(pi)$ 有定义的最长序列 $pi in {1, 2}^*$ 的长度。）
]

#thm("Solution", "解答", "21.3.3", "", "")

#bi[The pair $("Top", "Top" times "Top")$ is not in $nu S$. To see this, just observe from the definition of $S$ that this pair is not in $S(X)$ for any $X$.][
  $("Top", "Top" times "Top")$ 这一对不在 $nu S$ 中。要看出这一点，只需注意由 $S$ 的定义，此对不属于任何 $X$ 的 $S(X)$。
]

#bi[So there is no $S$-consistent set containing this pair, and in particular $nu S$ (which is $S$-consistent) does not contain it.][
  因此不存在包含此对的 $S$-一致集，特别地 $nu S$（它是 $S$-一致的）不包含它。
]

#thm("Solution", "解答", "21.3.4", "", "")

#bi[For an example of a pair of tree types that are related by $nu S$ but not by $mu S$, we can take the pair $(T, T)$ for any infinite type $T$. Consider the set pairs $R = {(T(pi), T(pi)) | pi in {1, 2}^*}$.][
  要找一对被 $nu S$ 关联而不被 $mu S$ 关联的树类型，可以取任意无限类型 $T$ 所给出的对 $(T, T)$。考虑数对之集 $R = {(T(pi), T(pi)) | pi in {1, 2}^*}$。
]

#bi[An examination of the definition of $S$ easily gives $R subset.eq S(R)$, and applying the principle of coinduction gives $R subset.eq nu S$. Then $(T, T) in nu S$ because $(T, T) in R$.][
  考察 $S$ 的定义容易得到 $R subset.eq S(R)$，再用共归纳原则得 $R subset.eq nu S$。于是 $(T, T) in nu S$，因为 $(T, T) in R$。
]

#bi[On the other hand, $(T, T) in.not mu S$ because $mu S$ relates only finite types—this can be established by taking $R'$ to be the set of all pairs of finite types and obtaining $mu S subset.eq R'$ by the principle of induction.][
  另一方面，$(T, T) in.not mu S$，因为 $mu S$ 只关联有限类型——这可以通过取 $R'$ 为全体有限类型对之集，并用归纳原则得到 $mu S subset.eq R'$ 来确立。
]

#bi[There are no pairs $(S, T)$ of finite types that are related by $nu S_f$, but not by $mu S_f$, because the two fixed points coincide. This follows from the fact that, for any $S, T in T_f$, $(S, T) in nu S_f$ implies $(S, T) in mu S_f$.][
  不存在被 $nu S_f$ 关联而不被 $mu S_f$ 关联的有限类型对 $(S, T)$，因为这两个不动点重合。这可由下述事实得出：对任意 $S, T in T_f$，$(S, T) in nu S_f$ 蕴涵 $(S, T) in mu S_f$。
]

#bi[(Since $T$ is a finite tree, the latter statement follows, in turn, be obtained by induction on $T$. One needs to consider the cases of $T$ being $"Top"$, $T_1 times T_2$, $T_1 -> T_2$, inspect the definition of $S_f$, and use the equalities $S_f(nu S_f) = nu S_f$ and $S_f(mu S_f) = mu S_f$.)][
  （由于 $T$ 是有限树，后一陈述又可通过对 $T$ 作归纳得到。需要考虑 $T$ 为 $"Top"$、$T_1 times T_2$、$T_1 -> T_2$ 的情形，考察 $S_f$ 的定义，并利用等式 $S_f(nu S_f) = nu S_f$ 与 $S_f(mu S_f) = mu S_f$。）
]

#thm("Solution", "解答", "21.3.8", "", "")

#bi[Begin by defining the identity relation on tree types: $I = {(T, T) | T in T}$. If we can show that $I$ is $S$-consistent, then the coinduction principle will tell us that $I subset.eq nu S$—that is, $nu S$ is reflexive.][
  先定义树类型上的恒等关系：$I = {(T, T) | T in T}$。若能证明 $I$ 是 $S$-一致的，则共归纳原则告诉我们 $I subset.eq nu S$——也就是说，$nu S$ 是自反的。
]

#bi[To show the $S$-consistency of $I$, consider an element $(T, T) in I$, and proceed by cases on the form of $T$. First, suppose $T = "Top"$. Then $(T, T) = ("Top", "Top")$, which is in $S(I)$ by definition.][
  为证明 $I$ 的 $S$-一致性，考虑元素 $(T, T) in I$，并对 $T$ 的形式作情形分析。首先设 $T = "Top"$。则 $(T, T) = ("Top", "Top")$，按定义属于 $S(I)$。
]

#bi[Suppose, next, that $T = T_1 times T_2$. Then, since $(T_1, T_1), (T_2, T_2) in I$, the definition of $S$ gives $(T_1 times T_2, T_1 times T_2) in S(I)$. Similarly for $T = T_1 -> T_2$.][
  其次设 $T = T_1 times T_2$。此时由于 $(T_1, T_1), (T_2, T_2) in I$，由 $S$ 的定义得 $(T_1 times T_2, T_1 times T_2) in S(I)$。$T = T_1 -> T_2$ 的情形类似。
]

#thm("Solution", "解答", "21.4.2", "", "")

#bi[By the coinduction principle, it is enough to show that $U times U$ is $F_("TR")$-consistent, i.e., $U times U subset.eq F_("TR")(U times U)$.][
  由共归纳原则，只需证明 $U times U$ 是 $F_("TR")$-一致的，即 $U times U subset.eq F_("TR")(U times U)$。
]

#bi[Suppose $(x, y) in U times U$. Pick any $z in U$. Then $(x, z), (z, y) in U times U$, and so, by the definition of $F_("TR")$, also $(x, y) in F_("TR")(U times U)$.][
  设 $(x, y) in U times U$。任取 $z in U$。则 $(x, z), (z, y) in U times U$，于是由 $F_("TR")$ 的定义也有 $(x, y) in F_("TR")(U times U)$。
]

#thm("Solution", "解答", "21.5.2", "", "")

#bi[To check invertability, we just inspect the definitions of $S_f$ and $S$ and make sure that each set $G(S,T)$ contains at most one element.][
  要检验可逆性，只需考察 $S_f$ 与 $S$ 的定义，确认每个集合 $G(S,T)$ 至多含一个元素。
]

#bi[In the definitions of $S_f$ and $S$ each clause explicitly specifies the form of a supportable element and the contents of its support set, so writing down $"support"_(S_f)$ and $"support"_S$ is easy. (Compare with the support function for $S_m$ in Definition 21.8.4.)][
  在 $S_f$ 与 $S$ 的定义中，每个子句都明确指定了可支撑元素的形式及其支撑集的内容，因此写出 $"support"_(S_f)$ 与 $"support"_S$ 很容易。（可与定义 21.8.4 中 $S_m$ 的支撑函数作比较。）
]

#thm("Solution", "解答", "21.5.4", "", "")

#rule-box(
  premises: (
    ([$i$], [$a$], [$b$], [$c$], [$b$]),
    ([$d$], [$e$], [$f$], [$g$], [$g$]),
  ),
  conclusion: (([$h$], [$a$], [$d$], [$e$], [$b$], [$c$], [$f$], [$g$]),),
)

#thm("Solution", "解答", "21.5.6", "", "")

#bi[No, an $x in nu F without mu F$ does not have to lead to a cycle in the support graph: it can also lead to an infinite chain.][
  不，$x in nu F without mu F$ 未必在支撑图中导致环：它也可能导致一条无限链。
]

#bi[For example, consider $F in P(N) -> P(N)$ defined by $F(X) = {0} union {n | n + 1 in X}$. Then $mu F = {0}$ and $nu F = N$.][
  例如，考虑由 $F(X) = {0} union {n | n + 1 in X}$ 定义的 $F in P(N) -> P(N)$。则 $mu F = {0}$、$nu F = N$。
]

#bi[Also, for any $x in nu F without mu F$, that is for any $n > 0$, $"support"(n) = {n + 1}$, generating an infinite chain.][
  此外，对任意 $x in nu F without mu F$，即对任意 $n > 0$，$"support"(n) = {n + 1}$，产生一条无限链。
]

#thm("Solution", "解答", "21.5.13", "", "")

#bi[First, consider partial correctness. The proof for each part proceeds by induction on the recursive structure of a run of the algorithm:][
  先考虑部分正确性。各部分的证明都对算法一次运行的递归结构作归纳：
]

#bi[1. From the definition of $"lfp"$, it is easy to see that there are two cases where $"lfp"(X)$ can return $"true"$. If $"lfp"(X) = "true"$ because $X = emptyset$, we have $X subset.eq mu F$ trivially.][
  1. 由 $"lfp"$ 的定义容易看出，$"lfp"(X)$ 返回 $"true"$ 有两种情形。若因 $X = emptyset$ 而 $"lfp"(X) = "true"$，则平凡地有 $X subset.eq mu F$。
]

#bi[On the other hand, if $"lfp"(X) = "true"$ because $"lfp"("support"(X)) = "true"$, then, by the induction hypothesis, $"support"(X) subset.eq mu F$, from which Lemma 21.5.8 yields $X subset.eq mu F$.][
  另一方面，若因 $"lfp"("support"(X)) = "true"$ 而 $"lfp"(X) = "true"$，则由归纳假设 $"support"(X) subset.eq mu F$，再由引理 21.5.8 得 $X subset.eq mu F$。
]

#bi[2. If $"lfp"(X) = "false"$ because $"support"(X) arrow.t$, then $X subset.eq.not mu F$ by Lemma 21.5.8. Otherwise, $"lfp"(X) = "false"$ because $"lfp"("support"(X)) = "false"$, and, by the induction hypothesis, $"support"(X) subset.eq.not mu F$. By Lemma 21.5.8, $X subset.eq.not mu F$.][
  2. 若因 $"support"(X) arrow.t$ 而 $"lfp"(X) = "false"$，则由引理 21.5.8 得 $X subset.eq.not mu F$。否则，因 $"lfp"("support"(X)) = "false"$ 而 $"lfp"(X) = "false"$，由归纳假设 $"support"(X) subset.eq.not mu F$。再由引理 21.5.8 得 $X subset.eq.not mu F$。
]

#bi[Next, we want to characterize the generating functions $F$ for which $"lfp"$ is guaranteed to terminate on all finite inputs. For this, some new terminology is helpful.][
  接下来，我们要刻画那些保证 $"lfp"$ 在所有有限输入上终止的生成函数 $F$。为此，引入一些新术语会有帮助。
]

#bi[Given a finite-state generating function $F in P(U) -> P(U)$, the partial function $"height"_F in U ⇀ N$ (or just $"height"$) is the least partial function satisfying the following condition:][
  给定有限状态的生成函数 $F in P(U) -> P(U)$，部分函数 $"height"_F in U ⇀ N$（或简称 $"height"$）是满足下述条件的最小部分函数：
]

#code((
  "height(x) =  0                                   if support(x) = ∅",
  "          |  0                                   if support(x) ↑",
  "          |  1 + max{height(y) | y ∈ support(x)}  if support(x) ≠ ∅",
))

#bi[(Note that $"height"(x)$ is undefined if $x$ either participates in a reachability cycle itself or depends on an element from a cycle.) A generating function $F$ is said to be finite height if $"height"_F$ is a total function.][
  （注意，若 $x$ 本身参与某个可达性环，或依赖于某个环中的元素，则 $"height"(x)$ 无定义。）若 $"height"_F$ 是全函数，则称生成函数 $F$ 是有限高度的。
]

#bi[It is easy to check that, if $y in "support"(x)$ and both $"height"(x)$ and $"height"(y)$ are defined, then $"height"(y) < "height"(x)$.][
  容易验证，若 $y in "support"(x)$ 且 $"height"(x)$ 与 $"height"(y)$ 都有定义，则 $"height"(y) < "height"(x)$。
]

#bi[Now, if $F$ is finite state and finite height, then $"lfp"(X)$ terminates for any finite input set $X subset.eq U$.][
  现在，若 $F$ 是有限状态且有限高度的，则对任何有限输入集 $X subset.eq U$，$"lfp"(X)$ 都会终止。
]

#bi[To see this, observe that, since $F$ is finite state, for every recursive call $"lfp"(Y)$ descended from the original call $"lfp"(X)$, the set $Y$ is finite. Since $F$ is finite height, $h(Y) = max{"height"(y) | y in Y}$ is well defined.][
  要看出这一点，注意：由于 $F$ 是有限状态的，从最初调用 $"lfp"(X)$ 派生出的每次递归调用 $"lfp"(Y)$ 中，集合 $Y$ 都是有限的。又因 $F$ 是有限高度的，$h(Y) = max{"height"(y) | y in Y}$ 有良好定义。
]

#bi[Since $h(Y)$ decreases with each recursive call and is always non-negative, it serves as a termination measure for $"lfp"$.][
  由于 $h(Y)$ 在每次递归调用中减小且始终非负，它可以作为 $"lfp"$ 的终止测度。
]

#thm("Solution", "解答", "21.8.5", "", "")

#bi[The definition of $S_d$ is the same as that of $S_m$, except that the last clause does not contain the conditions $T != mu X . T_1$ and $T != "Top"$.][
  $S_d$ 的定义与 $S_m$ 相同，只是最后一个子句不含条件 $T != mu X . T_1$ 与 $T != "Top"$。
]

#bi[To see that $S_d$ is not invertible, observe that the set $G(mu X . "Top", mu Y . "Top")$ contains two generating sets, ${("Top", mu Y . "Top")}$ and ${(mu X . "Top", "Top")}$ (compare the contents of this set for the function $S_m$).][
  要看出 $S_d$ 不可逆，注意集合 $G(mu X . "Top", mu Y . "Top")$ 含两个生成集：${("Top", mu Y . "Top")}$ 与 ${(mu X . "Top", "Top")}$（可与函数 $S_m$ 下该集合的内容作比较）。
]

#bi[Because all the clauses of $S_d$ and $S_m$ are the same, except the last, and the last clause of $S_m$ is a restriction of the last clause of $S_d$, the inclusion $nu S_m subset.eq nu S_d$ is obvious.][
  由于 $S_d$ 与 $S_m$ 除最后一个子句外所有子句都相同，且 $S_m$ 的最后一个子句是 $S_d$ 最后一个子句的限制，包含关系 $nu S_m subset.eq nu S_d$ 是显然的。
]

#bi[The other inclusion, $nu S_d subset.eq nu S_m$, can be proved using the principle of coinduction together with the following lemma, which establishes that $nu S_d$ is $S_m$-consistent.][
  另一方向的包含关系 $nu S_d subset.eq nu S_m$ 可用共归纳原则连同下述引理证明，该引理确立 $nu S_d$ 是 $S_m$-一致的。
]

#thm("Lemma", "引理", "A.17", "", "")

#bi[For any two $mu$-types $S$, $T$, if $(S, T) in nu S_d$, then $(S, T) in S_m(nu S_d)$. #h(1fr) □][
  对任意两个 $mu$-类型 $S$、$T$，若 $(S, T) in nu S_d$，则 $(S, T) in S_m(nu S_d)$。#h(1fr) □
]

#bi[*Proof sketch:* By lexicographic induction on $(n, k)$, where $k = mu$-$"height"(S)$ and $n = mu$-$"height"(T)$.][
  *证明概要：*对 $(n, k)$ 作字典序归纳，其中 $k = mu$-$"height"(S)$、$n = mu$-$"height"(T)$。
]

#bi[This induction verifies the informal idea that any derivation of $(S, T) in nu S_d$ can be transformed into another derivation of the same fact, that also happens to be a derivation of $(S, T) in nu S_m$.][
  这一归纳验证了如下直观想法：$(S, T) in nu S_d$ 的任何推导都可变换为同一事实的另一个推导，而它恰好也是 $(S, T) in nu S_m$ 的推导。
]

#bi[The restrictions in the rule of left $mu$-folding dictate that the transformed derivation has the property that every sequence of applications of $mu$-folding rules starts with a sequence of left $mu$-foldings, which are then followed by a sequence of right $mu$-foldings. #h(1fr) □][
  左 $mu$-折叠规则中的限制要求：变换后的推导具有这样的性质——每一段 $mu$-折叠规则的应用序列都以一串左 $mu$-折叠开始，随后跟一串右 $mu$-折叠。#h(1fr) □
]

#thm("Solution", "解答", "21.9.2", "", "")

#rule-box(
  premises: (),
  conclusion: (([$T subset.eq.sq T$],),),
)

#rule-box(
  premises: (([$S subset.eq.sq T_1$], [$S subset.eq.sq T_2$]),),
  conclusion: (([$S subset.eq.sq T_1 times T_2$],),),
)

#rule-box(
  premises: (([$S subset.eq.sq T_1$], [$S subset.eq.sq T_2$]),),
  conclusion: (([$S subset.eq.sq T_1 -> T_2$],),),
)

#rule-box(
  premises: (([$S subset.eq.sq [X |-> mu X . T]T$],),),
  conclusion: (([$S subset.eq.sq mu X . T$],),),
)

#bi[(Note, as a point of interest, that the generating function $"TD"$ differs from the generating functions we have considered throughout this chapter: it is not invertible.][
  （顺带指出一个有趣之处：生成函数 $"TD"$ 与本章通篇考虑的生成函数不同：它不可逆。
]

#bi[For example, $B subset.eq.sq A times B -> B times C$ is supported by the two sets ${B subset.eq.sq A times B}$ and ${B subset.eq.sq B times C}$, neither of which is a subset of the other.)][
  例如，$B subset.eq.sq A times B -> B times C$ 由两个集合 ${B subset.eq.sq A times B}$ 与 ${B subset.eq.sq B times C}$ 支撑，而它们互不包含。）
]

#thm("Solution", "解答", "21.9.7", "", "")

#bi[All the rules for $"BU"$ are the same as the rules for $"TD"$ given in the solution of Exercise 21.9.2, except the rule for types starting with a $mu$ binder:][
  $"BU"$ 的所有规则都与练习 21.9.2 解答中给出的 $"TD"$ 规则相同，只是以 $mu$ 绑定子开头的类型的规则不同：
]

#rule-box(
  premises: (([$S prec.eq T$],),),
  conclusion: (([$[X |-> mu X . T]S prec.eq mu X . T$],),),
)

#thm("Solution", "解答", "21.11.1", "", "")

#bi[There are lots. A trivial example is $mu X . T$ and $[X |-> mu X . T]T$ for just about any $T$. A more interesting one is $mu X . "Nat" times ("Nat" times X)$ and $mu X . "Nat" times X$.][
  例子很多。一个平凡的例子是：对几乎任何 $T$，$mu X . T$ 与 $[X |-> mu X . T]T$。更有意思的一个是 $mu X . "Nat" times ("Nat" times X)$ 与 $mu X . "Nat" times X$。
]

#thm("Solution", "解答", "22.3.9", "", "")

#bi[Here are the main algorithmic constraint generation rules:][下面是主要的算法化约束生成规则：]

#rule-box(
  label: "CT-Var",
  premises: (([$Gamma(x) = T$],),),
  conclusion: (([$Gamma tack_F x : T |_F emptyset$],),),
)

#rule-box(
  label: "CT-Abs",
  premises: (([$Gamma, x : T_1 tack_F t_2 : T_2 |_(F') C$], [$x in.not "dom"(Gamma)$]),),
  conclusion: (([$Gamma tack_F lambda x : T_1 . t_2 : T_1 -> T_2 |_(F') C$],),),
)

#block(breakable: false)[
#rule-box(
  label: "CT-App",
  premises: (
    ([$Gamma tack_(F_1) t_1 : T_1 |_(F_2) C_1$],),
    ([$Gamma tack_(F_2) t_2 : T_2 |_(F_3) C_2$],),
    ([$F_3 = X, F_4$],),
  ),
  conclusion: (([$Gamma tack_(F_1) t_1 space t_2 : X |_(F_4) (C_1 union C_2 union {T_1 = T_2 -> X})$],),),
)
]

#bi[The remaining rules are similar. The equivalence of the original rules and the algorithmic presentation can be stated as follows:][
  其余规则类似。原规则与算法化表述的等价性可陈述如下：
]

#bi[1. (Soundness) If $Gamma tack_F t : T |_(F') C$ and the variables mentioned in $Gamma$ and $t$ do not appear in $F$, then $Gamma tack_(F without F') t : T |_emptyset C$.][
  1.（可靠性）若 $Gamma tack_F t : T |_(F') C$，且 $Gamma$ 与 $t$ 中提到的变量不出现在 $F$ 中，则 $Gamma tack_(F without F') t : T |_emptyset C$。
]

#bi[2. (Completeness) If $Gamma tack t : T |_X C$, then there is some permutation $F$ of the names in $X$ such that $Gamma tack_F t : T |_emptyset C$.][
  2.（完备性）若 $Gamma tack t : T |_X C$，则存在 $X$ 中名字的某个排列 $F$，使得 $Gamma tack_F t : T |_emptyset C$。
]

#bi[Both parts are proved by straightforward induction on derivations. For the application case in part 1, the following lemma is useful:][
  两部分都对推导作直接归纳来证明。对第 1 部分的施用情形，下述引理有用：
]

#bi[If the type variables mentioned in $Gamma$ and $t$ do not appear in $F$ and if $Gamma tack_F t : T |_(F') C$, then the type variables mentioned in $T$ and $C$ do not appear in $F without F'$.][
  若 $Gamma$ 与 $t$ 中提到的类型变量不出现在 $F$ 中，且 $Gamma tack_F t : T |_(F') C$，则 $T$ 与 $C$ 中提到的类型变量不出现在 $F without F'$ 中。
]

#bi[For the corresponding case in part 2, the following lemma is used:][对第 2 部分中相应的情形，使用下述引理：]

#bi[If $Gamma tack_F t : T |_(F') C$, then $Gamma tack_(F,G) t : T |_(F',G) C$, where $G$ is any sequence of fresh variable names.][
  若 $Gamma tack_F t : T |_(F') C$，则 $Gamma tack_(F,G) t : T |_(F',G) C$，其中 $G$ 是任意一串新鲜变量名。
]

#thm("Solution", "解答", "22.3.10", "", "")

#bi[Representing constraint sets as lists of pairs of types, the constraint generation algorithm is a direct transcription of the inference rules given in the solution to 22.3.9.][
  把约束集表示为类型对的列表后，约束生成算法就是练习 22.3.9 解答中所给推理规则的直接转写。
]

#code((
  "let rec recon ctx nextuvar t =",
  "  match t with",
  "    TmVar(fi,i,_) →",
  "      let tyT = getTypeFromContext fi ctx i in",
  "      (tyT, nextuvar, [])",
  "  | TmAbs(fi, x, tyT1, t2) →",
  "      let ctx' = addbinding ctx x (VarBind(tyT1)) in",
  "      let (tyT2,nextuvar2,constr2) = recon ctx' nextuvar t2 in",
  "      (TyArr(tyT1, tyT2), nextuvar2, constr2)",
  "  | TmApp(fi,t1,t2) →",
  "      let (tyT1,nextuvar1,constr1) = recon ctx nextuvar t1 in",
  "      let (tyT2,nextuvar2,constr2) = recon ctx nextuvar1 t2 in",
  "      let NextUVar(tyX,nextuvar') = nextuvar2() in",
  "      let newconstr = [(tyT1,TyArr(tyT2,TyId(tyX)))] in",
  "      ((TyId(tyX)), nextuvar',",
  "       List.concat [newconstr; constr1; constr2])",
  "  | TmZero(fi) →",
  "      (TyNat, nextuvar, [])",
  "  | TmSucc(fi,t1) →",
  "      let (tyT1,nextuvar1,constr1) = recon ctx nextuvar t1 in",
  "      (TyNat, nextuvar1, (tyT1,TyNat)::constr1)",
  "  | TmPred(fi,t1) →",
  "      let (tyT1,nextuvar1,constr1) = recon ctx nextuvar t1 in",
  "      (TyNat, nextuvar1, (tyT1,TyNat)::constr1)",
  "  | TmIsZero(fi,t1) →",
  "      let (tyT1,nextuvar1,constr1) = recon ctx nextuvar t1 in",
  "      (TyBool, nextuvar1, (tyT1,TyNat)::constr1)",
  "  | TmTrue(fi) →",
  "      (TyBool, nextuvar, [])",
  "  | TmFalse(fi) →",
  "      (TyBool, nextuvar, [])",
  "  | TmIf(fi,t1,t2,t3) →",
  "      let (tyT1,nextuvar1,constr1) = recon ctx nextuvar t1 in",
  "      let (tyT2,nextuvar2,constr2) = recon ctx nextuvar1 t2 in",
  "      let (tyT3,nextuvar3,constr3) = recon ctx nextuvar2 t3 in",
  "      let newconstr = [(tyT1,TyBool); (tyT2,tyT3)] in",
  "      (tyT3, nextuvar3,",
  "       List.concat [newconstr; constr1; constr2; constr3])",
))

#thm("Solution", "解答", "22.3.11", "", "")

#bi[A constraint generation rule for $"fix"$ expressions can be derived straightforwardly from the typing rule $"T-Fix"$ in Figure 11-12.][
  $"fix"$ 表达式的约束生成规则可直接由「图 11-12」中的定型规则 $"T-Fix"$ 导出。
]

#rule-box(
  label: "CT-Fix",
  premises: (
    ([$Gamma tack t_1 : T_1 |_(X_1) C_1$],),
    ([$X "not mentioned in" X_1, Gamma, "or" t_1$],),
  ),
  conclusion: (([$Gamma tack "fix" t_1 : X |_(X_1) (C_1 union {T_1 = X -> X})$],),),
)

#bi[This rule reconstructs $t_1$’s type (calling it $T_1$), makes sure that $T_1$ has the form $X -> X$ for some fresh $X$, and yields $X$ as the type of $"fix"$ $t_1$.][
  该规则重构 $t_1$ 的类型（记为 $T_1$），确认 $T_1$ 对某个新鲜 $X$ 具有形式 $X -> X$，并以 $X$ 作为 $"fix"$ $t_1$ 的类型。
]

#bi[A constraint generation rule for $"letrec"$ expressions can in turn be derived from this one, together with the definition of $"letrec"$ as a derived form.][
  $"letrec"$ 表达式的约束生成规则又可以由此规则连同 $"letrec"$ 作为派生形式的定义导出。
]

#thm("Solution", "解答", "22.4.3", "", "")

#code((
  "{X = Nat, Y = X→X}           [X ↦ Nat, Y ↦ Nat→Nat]",
  "{Nat→Nat = X→Y}              [X ↦ Nat, Y ↦ Nat]",
  "{X→Y = Y→Z, Z = U→W}         [X ↦ U→W, Y ↦ U→W, Z ↦ U→W]",
  "{Nat = Nat→Y}                Not unifiable",
  "{Y = Nat→Y}                  Not unifiable",
  "{ }                          [ ]",
))

#thm("Solution", "解答", "22.4.6", "", "")

#bi[The main data structure needed for this exercise is a representation of substitutions. There are many alternatives; a simple one is to reuse the $"constr"$ datatype from Exercise 22.3.10: a substitution is just a constraint set, all of whose left-hand sides are unification variables.][
  本练习所需的主要数据结构是替换的一种表示。可以有很多选择；一种简单的做法是复用练习 22.3.10 中的 $"constr"$ 数据类型：替换就是一个约束集，其所有左端都是合一变量。
]

#bi[If we define a function $"substinty"$ that performs substitution of a type for a single type variable][如果我们定义一个函数 $"substinty"$，它把一个类型替换到单个类型变量上]

#code((
  "let substinty tyX tyT tyS =",
  "  let rec f tyS = match tyS with",
  "    TyArr(tyS1,tyS2) → TyArr(f tyS1, f tyS2)",
  "  | TyNat → TyNat",
  "  | TyBool → TyBool",
  "  | TyId(s) → if s=tyX then tyT else TyId(s)",
  "  in f tyS",
))

#bi[then application of a whole substitution to a type can be defined as follows:][那么把整个替换应用到某个类型上可如下定义：]
