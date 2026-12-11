#import "../template.typ": *

// ---------- 11.5.1（续）：let 的求值与类型检查 ----------

#code("let rec eval1 ctx t = match t with
    ...
  | TmLet(fi,x,v1,t2) when isval ctx v1 ->
      termSubstTop v1 t2
  | TmLet(fi,x,t1,t2) ->
      let t1' = eval1 ctx t1 in
      TmLet(fi, x, t1', t2)
    ...")

#code("let rec typeof ctx t = match t with
    ...
  | TmLet(fi,x,t1,t2) ->
      let tyT1 = typeof ctx t1 in
      let ctx' = addbinding ctx x (VarBind(tyT1)) in
      (typeof ctx' t2)")

#block(width: 100%, above: 0.2em, below: 0.7em)[
  #align(center)[#text(size: 8pt)[$lambda_("let")$ (typed) — extends Figure 11-8 ／ 带类型的 $lambda_("let")$——扩充图 11-8]]
]

#thm("Solution", "解答", "11.5.2", "", "")

#bi[This definition doesn’t work very well. For one thing, it changes the order of evaluation: the rules $"E-LetV"$ and $"E-Let"$ specify a call-by-value order, where $t_1$ in $"let" x = t_1 "in" t_2$ must be reduced to a value before we are allowed to substitute it for $x$ and begin working on $t_2$.][这个定义并不太好用。一方面，它改变了求值顺序：规则 $"E-LetV"$ 与 $"E-Let"$ 规定的是按值调用顺序，即 $"let" x = t_1 "in" t_2$ 中的 $t_1$ 必须先归约成一个值，然后我们才允许把它替换到 $x$ 上并开始处理 $t_2$。]

#bi[For another thing, although the validity of the typing rule $"T-Let"$ is preserved by this translation—this follows directly from the substitution lemma (9.3.8)—the property of ill-typedness of terms is not preserved.][另一方面，虽然这个翻译保持定型规则 $"T-Let"$ 的有效性——这直接由替换引理（9.3.8）可得——但它并不保持项的不可定型性。]

#bi[For example, the ill-typed term][例如，不可定型的项]

#code("let x = unit(unit) in unit")

#bi[is translated to the well-typed term $"unit"$: since $x$ does not appear in the body $"unit"$, the ill-typed subterm $"unit(unit)"$ simply disappears.][被翻译成良类型的项 $"unit"$：由于 $x$ 不出现在体 $"unit"$ 中，那个不可定型的子项 $"unit(unit)"$ 干脆消失不见了。]

// ---------- 11.8.2 ----------

#thm("Solution", "解答", "11.8.2", "", "")

#bi[One proposal for adding types to record patterns is summarized in Figure A-1.][图 A-1 汇总了给记录模式加类型的一种方案。]

#bi[The typing rule for the generalized let construct, $"T-Let"$, refers to a separate “pattern typing” relation that (viewed algorithmically) takes a pattern and a type as input and, if it succeeds, returns a context giving appropriate bindings for the variables in the pattern.][广义 let 构造的定型规则 $"T-Let"$ 引用了一个单独的「模式定型」关系；从算法角度看，它以模式与类型为输入，若成功，则返回一个为模式中各变量给出适当绑定的类型上下文。]

#bi[$"T-Let"$ adds this context to the current context $Gamma$ during the typechecking of the body $t_2$.][在类型检查体 $t_2$ 的过程中，$"T-Let"$ 把这个上下文加入当前上下文 $Gamma$。]

#bi[(We assume throughout that the sets of variables bound by different fields of a record pattern are disjoint.)][（我们始终假定：记录模式的不同字段所绑定的变量集合彼此不相交。）]

#fig("assets/fig/fig_p531_0.png", [Figure A-1: Typed record patterns], [图 A-1：带类型的记录模式], 100)

#p2[Note that we can, if we like, refine the record pattern typing rule a little, allowing the pattern to mention fewer fields than will actually be provided by the value it will match:][注意，如果愿意，我们可以把记录模式的定型规则稍作细化，允许模式提到的字段少于它将要匹配的值实际提供的字段：]

#rule-box(
  label: "P-Rcd’",
  premises: (
    ([${l_i | i in 1..n} subset.eq {k_j | j in 1..m}$],),
    ([$tack p_i : T_j ==> Delta_i quad "for each" i in 1..n "with" l_i = k_j$],),
  ),
  conclusion: ([$tack {l_i = p_i^(i in 1..n)} : {k_j : T_j^(j in 1..m)} ==> Delta_1, ..., Delta_n$],),
)

#p2[If we adopt this rule, we can eliminate the record projection form as a primitive construct, since it can now be treated as syntactic sugar:][若采用这条规则，我们就可以把记录投影形式作为一种原始构造取消掉，因为它现在可以当作语法糖来处理：]

#block(width: 100%, above: 0.55em, below: 0.55em)[
  #align(center)[$ t.l = "let" {l = x} = t "in" x $]
]

#p2[Proving preservation for the extended system is almost the same as for the simply typed lambda-calculus.][为扩展后的系统证明维型性，与简单类型 lambda 演算几乎相同。]

#bi[The only extension that we need is a lemma connecting the pattern typing relation with the run-time matching operation.][我们唯一需要的扩展，是一条把模式定型关系与运行时匹配操作联系起来的引理。]

#bi[If $sigma$ is a substitution and $Delta$ is a context with the same domain as $sigma$, then $Gamma tack sigma models Delta$ means that, for each $x in "dom"(Delta)$, we have $Gamma tack sigma(x) : Delta(x)$.][若 $sigma$ 是替换，$Delta$ 是与 $sigma$ 有相同定义域的类型上下文，则 $Gamma tack sigma models Delta$ 表示：对每个 $x in "dom"(Delta)$，都有 $Gamma tack sigma(x) : Delta(x)$。]

#bi[*Lemma:* If $Gamma tack t : T$ and $tack p : T ==> Delta$, then $"match"(p, t) = sigma$, with $Gamma tack sigma models Delta$.][*引理：*若 $Gamma tack t : T$ 且 $tack p : T ==> Delta$，则 $"match"(p, t) = sigma$，且 $Gamma tack sigma models Delta$。]

#p2[The extra notations we’ve introduced require a slight generalization of the standard substitution lemma (9.3.8):][我们引入的这些额外记号，需要对标准替换引理（9.3.8）稍作推广：]

#bi[*Lemma:* $Gamma, Delta tack t : T$ and $Gamma tack sigma models Delta$, then $Gamma tack sigma t : T$.][*引理：*若 $Gamma, Delta tack t : T$ 且 $Gamma tack sigma models Delta$，则 $Gamma tack sigma t : T$。]

#bi[The preservation argument for the $"C-Let"$ rule now follows the same pattern as before, using these lemmas for the $"C-Let"$ case.][$"C-Let"$ 规则的维型性论证现在沿用与前面相同的模式，只需在 $"C-Let"$ 情形中使用这些引理。]

// ---------- 11.9.1 ----------

#thm("Solution", "解答", "11.9.1", "", "")

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #align(center)[$ "Bool" &= "Unit" + "Unit" \
    "true" &= "inl" space "unit" \
    "false" &= "inr" space "unit" \
    "if" t_0 "then" t_1 "else" t_2 &= "case" t_0 "of" "inl" x_1 => t_1 | "inr" x_2 => t_2 $]
]

#bi[where $x_1$ and $x_2$ are fresh.][其中 $x_1$ 与 $x_2$ 是新鲜的。]

// ---------- 11.11.1 ----------

#thm("Solution", "解答", "11.11.1", "", "")

#code("equal = fix
          (λeq:Nat→Nat→Bool.
             λm:Nat. λn:Nat.
               if iszero m then iszero n
               else if iszero n then false
               else eq (pred m) (pred n));
▸ equal : Nat → Nat → Bool

plus = fix (λp:Nat→Nat→Nat.
              λm:Nat. λn:Nat.
                if iszero m then n else succ (p (pred m) n));
▸ plus : Nat → Nat → Nat

times = fix (λt:Nat→Nat→Nat.
               λm:Nat. λn:Nat.
                 if iszero m then 0 else plus n (t (pred m) n));
▸ times : Nat → Nat → Nat

factorial = fix (λf:Nat→Nat.
                   λm:Nat.
                     if iszero m then 1 else times m (f (pred m)));
▸ factorial : Nat → Nat

factorial 5;
▸ 120 : Nat")

// ---------- 11.11.2 ----------

#thm("Solution", "解答", "11.11.2", "", "")

#code("letrec plus : Nat→Nat→Nat =
  λm:Nat. λn:Nat.
    if iszero m then n else succ (plus (pred m) n) in
letrec times : Nat→Nat→Nat =
  λm:Nat. λn:Nat.
    if iszero m then 0 else plus n (times (pred m) n) in
letrec factorial : Nat→Nat =
  λm:Nat.
    if iszero m then 1 else times m (factorial (pred m)) in
factorial 5;
▸ 120 : Nat")

// ---------- 11.12.1 ----------

#thm("Solution", "解答", "11.12.1", "", "")

#bi[Surprise! Actually, the progress theorem does not hold.][意外吧！实际上，可进性定理并不成立。]

#bi[For example, the expression $"head"[T] space "nil"[T]$ is stuck—no evaluation rule applies to it, but it is not a value.][例如，表达式 $"head"[T] space "nil"[T]$ 是停滞的——没有任何求值规则适用于它，但它又不是一个值。]

#bi[In a full-blown programming language, this situation would be handled by making $"head"[T] space "nil"[T]$ raise an exception rather than getting stuck: we consider exceptions in Chapter 14.][在一个完整的程序设计语言里，这种情形会通过让 $"head"[T] space "nil"[T]$ 抛出异常而不是停滞来处理：我们在第 14 章讨论异常。]

// ---------- 11.12.2 ----------

#thm("Solution", "解答", "11.12.2", "", "")

#bi[Not quite all: if we erase the annotation on $"nil"$, then we lose the Uniqueness of Types theorem.][并非全部如此：若抹去 $"nil"$ 上的标注，我们就会失去类型唯一性定理。]

#bi[Operationally, when the typechecker sees a $"nil"$ it knows it has to assign it the type $"List" T$ for some $T$, but it does not know how to choose $T$ without some form of guessing.][从操作层面看，当类型检查器看到一个 $"nil"$ 时，它知道自己必须给它赋予某个 $T$ 上的类型 $"List" T$，但若不借助某种猜测，它就不知道该如何选取 $T$。]

#bi[Of course, more sophisticated typing algorithms such as the one used by the OCaml compiler do precisely this sort of guessing. We will return to this point in Chapter 22.][当然，更精细的定型算法——例如 OCaml 编译器所使用的那种——做的正是这类猜测。我们将在第 22 章回到这一点。]

// ---------- 12.1.1 ----------

#thm("Solution", "解答", "12.1.1", "", "")

#bi[In the case for applications.][问题出在应用这一情形。]

#bi[Suppose we are trying to show that $t_1 space t_2$ is normalizing. We know by the induction hypothesis that both $t_1$ and $t_2$ are normalizing; let $v_1$ and $v_2$ be their normal forms.][假设我们要证明 $t_1 space t_2$ 是规范化的。由归纳假设已知 $t_1$ 与 $t_2$ 都是规范化的；设 $v_1$ 与 $v_2$ 分别是它们的范式。]

#bi[By the inversion lemma for the typing relation (9.3.1), we know that $v_1$ has type $T_(11) -> T_(12)$ for some $T_(11)$ and $T_(12)$.][由定型关系的反演引理（9.3.1）可知，$v_1$ 对某些 $T_(11)$ 与 $T_(12)$ 具有类型 $T_(11) -> T_(12)$。]

#bi[So, by the canonical forms lemma (9.3.4), $v_1$ must have the form $lambda x : T_(11) . t_(12)$.][于是由典范形式引理（9.3.4），$v_1$ 必形如 $lambda x : T_(11) . t_(12)$。]

#bi[But reducing $t_1 space t_2$ to $(lambda x : T_(11) . t_(12)) space v_2$ does not give us a normal form, since the $"E-AppAbs"$ rule now applies, yielding $[x |-> v_2] t_(12)$, so to finish the proof we must argue that this term is normalizable.][但把 $t_1 space t_2$ 归约到 $(lambda x : T_(11) . t_(12)) space v_2$ 并没有得到范式，因为此时 $"E-AppAbs"$ 规则又适用了，得到 $[x |-> v_2] t_(12)$；所以要完成证明，我们还必须论证这个项可规范化。]

#bi[But here we get stuck, since this term may, in general, be bigger than the original term $t_1 space t_2$ (because the substitution can make as many copies of $v_2$ as there are occurrences of $x$ in $t_(12)$).][但这里我们就卡住了，因为这个项一般可能比原来的项 $t_1 space t_2$ 更大（因为替换会按照 $x$ 在 $t_(12)$ 中出现的次数复制那么多份 $v_2$）。]

// ---------- 12.1.7 ----------

#thm("Solution", "解答", "12.1.7", "", "")

#bi[Definition 12.1.2 is extended with two additional clauses:][定义 12.1.2 增加两个子句：]

#bi[• $"RBool"(t)$ iff $t$ halts.][• $"RBool"(t)$ 当且仅当 $t$ 停机。]

#bi[• $R_(T_1 times T_2)(t)$ iff $t$ halts, $R_(T_1)(t.1)$, and $R_(T_2)(t.2)$.][• $R_(T_1 times T_2)(t)$ 当且仅当 $t$ 停机、$R_(T_1)(t.1)$ 且 $R_(T_2)(t.2)$。]

#bi[The proof of Lemma 12.1.4 is extended with one additional case:][引理 12.1.4 的证明增加一个情形：]

#bi[• Suppose that $T = T_1 times T_2$ for some $T_1$ and $T_2$.][• 设对某些 $T_1$ 与 $T_2$ 有 $T = T_1 times T_2$。]

#bi[For the “only if” direction $(==>)$ we suppose that $R_T(t)$ and we must show $R_T(t')$, where $t -> t'$.][对于「仅当」方向（$==>$），设 $R_T(t)$，并须证明 $R_T(t')$，其中 $t -> t'$。]

#bi[We know that $R_(T_1)(t.1)$ and $R_(T_2)(t.2)$ from the definition of $R_(T_1 times T_2)$.][由 $R_(T_1 times T_2)$ 的定义可知 $R_(T_1)(t.1)$ 与 $R_(T_2)(t.2)$。]

#bi[But the evaluation rules $"E-Proj1"$ and $"E-Proj2"$ tell us that $t.1 -> t'.1$ and $t.2 -> t'.2$, so, by the induction hypothesis, $R_(T_1)(t'.1)$ and $R_(T_2)(t'.2)$.][但求值规则 $"E-Proj1"$ 与 $"E-Proj2"$ 告诉我们 $t.1 -> t'.1$ 且 $t.2 -> t'.2$，于是由归纳假设得 $R_(T_1)(t'.1)$ 与 $R_(T_2)(t'.2)$。]

#bi[From these, the definition of $R_(T_1 times T_2)$ yields $R_(T_1 times T_2)(t')$. The “if” direction is similar.][由此，$R_(T_1 times T_2)$ 的定义给出 $R_(T_1 times T_2)(t')$。「若」方向类似。]

#bi[Finally, we need to add some cases (one for each new typing rule) to the proof of Lemma 12.1.5:][最后，我们需要给引理 12.1.5 的证明补上若干情形（每条新定型规则一个）：]

#bi[*Case* $"T-If"$: $t = "if" t_1 "then" t_2 "else" t_3$, $Gamma tack t_1 : "Bool"$, $Gamma tack t_2 : T$, $Gamma tack t_3 : T$, where $Gamma = x_1 : T_1, ..., x_n : T_n$.][*情形* $"T-If"$：$t = "if" t_1 "then" t_2 "else" t_3$，$Gamma tack t_1 : "Bool"$，$Gamma tack t_2 : T$，$Gamma tack t_3 : T$，其中 $Gamma = x_1 : T_1, ..., x_n : T_n$。]

#bi[Let $sigma = [x_1 |-> v_1] dots.c [x_n |-> v_n]$. By the induction hypothesis, we have $"RBool"(sigma t_1)$, $R_T(sigma t_2)$, and $R_T(sigma t_3)$.][令 $sigma = [x_1 |-> v_1] dots.c [x_n |-> v_n]$。由归纳假设有 $"RBool"(sigma t_1)$、$R_T(sigma t_2)$ 与 $R_T(sigma t_3)$。]

#bi[By Lemma 12.1.3, $sigma t_1$, $sigma t_2$, and $sigma t_3$ are all normalizing; let us write $v_1$, $v_2$, and $v_3$ for their values.][由引理 12.1.3，$sigma t_1$、$sigma t_2$ 与 $sigma t_3$ 都是规范化的；我们把它们的值记作 $v_1$、$v_2$ 与 $v_3$。]

#bi[Lemma 12.1.4 gives us $"RBool"(v_1)$, $R_T(v_2)$, and $R_T(v_3)$. Also, $sigma t$ itself is clearly normalizing.][引理 12.1.4 给出 $"RBool"(v_1)$、$R_T(v_2)$ 与 $R_T(v_3)$。此外，$sigma t$ 本身显然也是规范化的。]

#bi[We now continue by induction on $T$.][现在我们继续对 $T$ 作归纳。]

#bi[• If $T = A$ or $T = "Bool"$, then $R_T(sigma t)$ follows immediately from the fact that $sigma t$ is normalizing.][• 若 $T = A$ 或 $T = "Bool"$，则 $R_T(sigma t)$ 直接由 $sigma t$ 是规范化的这一事实得出。]

#bi[• If $T = T_1 -> T_2$, then we must show $R_(T_2)(sigma t space s)$ for an arbitrary $s in R_(T_1)$.][• 若 $T = T_1 -> T_2$，则须对任意的 $s in R_(T_1)$ 证明 $R_(T_2)(sigma t space s)$。]

#bi[So suppose $s in R_(T_1)$. Then, by the evaluation rules for $"if"$ expressions, we see that either $sigma t space s ->^* v_2 space s$ or else $sigma t space s ->^* v_3 space s$, depending on whether $v_1$ is $"true"$ or $"false"$.][于是设 $s in R_(T_1)$。由 $"if"$ 表达式的求值规则可知，依 $v_1$ 是 $"true"$ 还是 $"false"$，要么 $sigma t space s ->^* v_2 space s$，要么 $sigma t space s ->^* v_3 space s$。]

#bi[But we know that $R_(T_2)(v_2 space s)$ and $R_(T_2)(v_3 space s)$ by the definition of $R_(T_1 -> T_2)$ and the fact that both $R_(T_1 -> T_2)(v_2)$ and $R_(T_1 -> T_2)(v_3)$.][但由 $R_(T_1 -> T_2)$ 的定义以及 $R_(T_1 -> T_2)(v_2)$ 与 $R_(T_1 -> T_2)(v_3)$ 都成立这一事实，可知 $R_(T_2)(v_2 space s)$ 与 $R_(T_2)(v_3 space s)$。]

#bi[By Lemma 12.1.4, $R_(T_1 -> T_2)(sigma t space s)$, as required.][由引理 12.1.4 得 $R_(T_1 -> T_2)(sigma t space s)$，这正是所需。]

#bi[*Case* $"T-True"$: $t = "true"$, $T = "Bool"$. Immediate.][*情形* $"T-True"$：$t = "true"$，$T = "Bool"$。直接可得。]

#bi[*Case* $"T-False"$: $t = "false"$, $T = "Bool"$. Immediate.][*情形* $"T-False"$：$t = "false"$，$T = "Bool"$。直接可得。]

#bi[*Case* $"T-Pair"$: $t = {t_1, t_2}$, $Gamma tack t_1 : T_1$, $Gamma tack t_2 : T_2$, $T = T_1 times T_2$.][*情形* $"T-Pair"$：$t = {t_1, t_2}$，$Gamma tack t_1 : T_1$，$Gamma tack t_2 : T_2$，$T = T_1 times T_2$。]

#bi[By the induction hypothesis, $R_(T_i)(sigma t_i)$ for $i = 1, 2$. Let $v_i$ be the normal form of each $sigma t_i$. Note, by Lemma 12.1.4, that $R_(T_i)(v_i)$.][由归纳假设，对 $i = 1, 2$ 有 $R_(T_i)(sigma t_i)$。设 $v_i$ 是各 $sigma t_i$ 的范式。注意由引理 12.1.4 有 $R_(T_i)(v_i)$。]

#bi[The evaluation rules for the first and second projections tell us that ${sigma t_1, sigma t_2}.i ->^* v_i$, from which we obtain, by Lemma 12.1.4, that $R_(T_i)({sigma t_1, sigma t_2}.i)$.][关于第一与第二投影的求值规则告诉我们 ${sigma t_1, sigma t_2}.i ->^* v_i$，由此并由引理 12.1.4 得到 $R_(T_i)({sigma t_1, sigma t_2}.i)$。]

#bi[The definition of $R_(T_1 times T_2)$ yields $R_(T_1 times T_2)({sigma t_1, sigma t_2})$, that is, $R_(T_1 times T_2)(sigma{t_1, t_2})$.][$R_(T_1 times T_2)$ 的定义给出 $R_(T_1 times T_2)({sigma t_1, sigma t_2})$，即 $R_(T_1 times T_2)(sigma{t_1, t_2})$。]

#bi[*Case* $"T-Proj1"$: $t = t_0.1$, $Gamma tack t_0 : T_1 times T_2$, $T = T_1$.][*情形* $"T-Proj1"$：$t = t_0.1$，$Gamma tack t_0 : T_1 times T_2$，$T = T_1$。]

#bi[Immediate from the definition of $R_(T_1 times T_2)$.][由 $R_(T_1 times T_2)$ 的定义直接可得。]

// ---------- 13.1.1 ----------

#thm("Solution", "解答", "13.1.1", "", "")

#bi[The answer is a pair of store diagrams.][答案是一对存储示意图。]

#bi[Evaluating $a = {"ref" 0, "ref" 0}$ allocates two distinct locations, both holding $0$; evaluating $b = (lambda x : "Ref" "Nat" . {x, x}) ("ref" 0)$ allocates just one location, and the two components of the resulting pair are aliases for it:][求值 $a = {"ref" 0, "ref" 0}$ 会分配两个不同的位置，二者都存放 $0$；求值 $b = (lambda x : "Ref" "Nat" . {x, x}) ("ref" 0)$ 只分配一个位置，所得对的这两个分量都是该位置的别名：]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #grid(columns: (1fr, 1fr), column-gutter: 24pt,
    align(center)[$a = {l_1, l_2}$ #linebreak() $mu = (l_1 |-> 0, l_2 |-> 0)$],
    align(center)[$b = {l_1, l_1}$ #linebreak() $mu = (l_1 |-> 0)$],
  )
]

// ---------- 13.1.2 ----------

#thm("Solution", "解答", "13.1.2", "", "")

#bi[No—calls to $"lookup"$ with any index other than the one given to $"update"$ will now diverge.][不行——对除传给 $"update"$ 的那个下标之外的任何下标调用 $"lookup"$，现在都会发散。]

#bi[The point is that we need to make sure we look up the value stored in $a$ before we overwrite it with the new function.][关键在于，我们必须保证在用一个新函数覆盖 $a$ 中存放的值之前，先把该值查出来。]

#bi[Otherwise, when we get around to doing the lookup, we will find the new function, not the original one.][否则，等到我们真正去做查找时，找到的将是新函数，而不是原来的函数。]

// ---------- 13.1.3 ----------

#thm("Solution", "解答", "13.1.3", "", "")

#bi[Suppose the language provides a primitive $"free"$ that takes a reference cell as argument and releases its storage so that (say) the very next allocation of a reference cell will obtain the same piece of memory.][设该语言提供了一个原始操作 $"free"$：它以一个引用单元为参数并释放其存储，使得（比如）下一次分配引用单元时就会拿到同一块内存。]

#bi[Then the program][于是下面这个程序]

#code("let r = ref 0 in
let s = r in
free r;
let t = ref true in
t := false;
succ (!s)")

#bi[will evaluate to the stuck term $"succ false"$.][将求值到停滞项 $"succ false"$。]

#bi[Note that aliasing plays a crucial role here in setting up the problem, since it prevents us from detecting invalid deallocations by simply making $"free" r$ illegal if the variable $r$ appears free in the remainder of the expression.][注意，别名在这里对问题的构造起了关键作用，因为它使我们无法用「若变量 $r$ 在表达式余下部分自由出现则禁止 $"free" r$」这种简单办法来检测非法的释放。]

#bi[This sort of example is easy to mimic in a language like C with manual memory management (our $"ref"$ constructor corresponds to C’s $"malloc"$, our $"free"$ to a simplified version of C’s $"free"$).][这类例子在像 C 这样手工管理内存的语言中很容易仿效（我们的 $"ref"$ 构造子对应于 C 的 $"malloc"$，我们的 $"free"$ 对应于 C 的 $"free"$ 的简化版本）。]

// ---------- 13.3.1 ----------

#thm("Solution", "解答", "13.3.1", "", "")

#bi[A simple account of garbage collection might go like this.][对垃圾回收的一种简单处理可以这样进行。]

#bi[1. Model the finiteness of memory by taking the set $L$ of locations to be finite.][1. 把位置集合 $L$ 取为有限集，以此模拟内存的有限性。]

#bi[2. Define reachability of locations in the store as follows. Write $"locations"(t)$ for the set of locations mentioned in $t$. Say that a location $l'$ is reachable in one step from a location $l$ in a store $mu$ if $l' in "locations"(mu(l))$. Say that $l'$ is reachable from $l$ if there is a finite sequence of locations beginning with $l$ and ending with $l'$, with each reachable in one step from the previous one. Finally, define the set of locations reachable from a term $t$ in a store $mu$, written $"reachable"(t, mu)$, as the locations reachable in $mu$ from $"locations"(t)$.][2. 如下定义存储中位置的可达性。把 $"locations"(t)$ 记作 $t$ 中提到的位置集合。若 $l' in "locations"(mu(l))$，则称在存储 $mu$ 中位置 $l'$ 从位置 $l$ 一步可达。若存在一个以 $l$ 开始、以 $l'$ 结束的有限位置序列，其中每个位置都从紧邻的前一个位置一步可达，则称 $l'$ 从 $l$ 可达。最后，把在存储 $mu$ 中从项 $t$ 可达的位置集合记作 $"reachable"(t, mu)$，它定义为在 $mu$ 中从 $"locations"(t)$ 可达的那些位置。]

#bi[3. Model the action of garbage collection as a relation $t | mu ->_"gc" t | mu'$ defined by the following rule:][3. 用一个关系 $t | mu ->_"gc" t | mu'$ 来模拟垃圾回收的动作，该关系由下面这条规则定义：]

#rule-box(
  label: "E-GC",
  premises: (([$mu' = mu "restricted to" "reachable"(t, mu)$],),),
  conclusion: ([$t | mu ->_"gc" t | mu'$],),
)

#bi[(That is, the domain of $mu'$ is just $"reachable"(t, mu)$, and its value on every location in this domain is the same as that of $mu$.)][（也就是说，$mu'$ 的定义域恰好是 $"reachable"(t, mu)$，且它在这个定义域中每个位置上的取值与 $mu$ 相同。）]

#bi[4. Define evaluation sequences to be sequences of ordinary evaluation steps interleaved with garbage collection:][4. 把求值序列定义为普通求值步与垃圾回收交错而成的序列：]

#block(width: 100%, above: 0.5em, below: 0.5em)[
  #align(center)[$ arrow.r_"gc"^* eq.def (arrow.r union arrow.r_"gc")^* $]
]

#bi[Note that we do not want to just add the rule $"GC"$ to the ordinary single-step evaluation relation: it is important that we perform garbage collection only “at the outermost level,” where we can see the whole term being evaluated.][注意，我们并不想简单地把规则 $"GC"$ 加到普通的单步求值关系上：重要的是只在「最外层」执行垃圾回收，即在我们能看到整个被求值项的地方执行。]

#bi[If we allowed garbage collection “inside” of the evaluation of the left-hand side of an application, for example, we might incorrectly re-use locations that are actually mentioned in the right-hand side of the application, since by looking at the left-hand side we would not be able to see that they were still accessible.][例如，若允许在应用左端的求值「内部」执行垃圾回收，我们就可能错误地复用那些实际上仍被应用右端提到的位置，因为只看左端我们是看不出它们仍然可访问的。]

#bi[5. Justify these refinements to the definition of evaluation by showing that they do not affect final results, except for introducing the possibility of memory exhaustion:][5. 通过证明这些对求值定义的细化除了引入内存耗尽的可能性之外并不影响最终结果，来为它们提供依据：]

#bi[(a) If $t | mu ->_"gc"^* t' | mu''$, then $t | mu ->^* t' | mu'$, for some $mu'$ such that $mu'$ has a larger domain than $mu''$ and the two coincide where both are defined.][（a）若 $t | mu ->_"gc"^* t' | mu''$，则对某个 $mu'$ 有 $t | mu ->^* t' | mu'$，其中 $mu'$ 的定义域比 $mu''$ 大，且二者在都有定义处取值相同。]

#bi[(b) If $t | mu ->_"gc"^* t' | mu'$, then either][（b）若 $t | mu ->_"gc"^* t' | mu'$，则要么]

#bi[i. $t | mu ->^* t' | mu''$, for some $mu''$ such that $mu''$ has a smaller domain than $mu'$ and coincides with $mu'$ where $mu'$ is defined, or else][i. 对某个 $mu''$ 有 $t | mu ->^* t' | mu''$，其中 $mu''$ 的定义域比 $mu'$ 小，且在 $mu'$ 有定义处与 $mu'$ 一致；要么]

#bi[ii. evaluation of $t | mu$ runs out of memory—i.e., reaches a state $t''' | mu'''$, where the next step of evaluating $t'''$ needs to allocate a fresh location, but none is available because $"reachable"(t''', mu''') = L$.][ii. $t | mu$ 的求值耗尽内存——即到达一个状态 $t''' | mu'''$，求值 $t'''$ 的下一步需要分配一个新鲜位置，但却没有可用的位置，因为 $"reachable"(t''', mu''') = L$。]

#p2[This simple treatment of garbage collection ignores several aspects of real stores, such as the fact that storing different kinds of values typically requires different amounts of memory, as well as some more advanced language features, such as finalizers (pieces of code that will be executed when the run-time system is just about to garbage collect a data structure to which they are attached) and weak pointers (pointers that are not counted as “real references” to a data structure, so that the structure may be garbage collected even though weak pointers to it still exist).][这种对垃圾回收的简单处理忽略了真实存储的若干方面，例如存放不同种类的值通常需要不同数量的内存；也忽略了一些更高级的语言特性，例如终结器（一段代码，当运行时系统即将回收它所附着的那个数据结构时便会执行）与弱指针（这类指针不被算作对数据结构的「真实引用」，因此即使仍存在指向该结构的弱指针，该结构也可能被垃圾回收）。]

#bi[A more sophisticated treatment of garbage collection in operational semantics can be found in Morrisett et al. (1995).][操作语义中对垃圾回收更精细的处理可见于 Morrisett et al. (1995)。]

// ---------- 13.4.1 ----------

#thm("Solution", "解答", "13.4.1", "", "")

#code("let r1 = ref (λx:Nat.0) in
let r2 = ref (λx:Nat.(!r1)x) in
(r1 := (λx:Nat.(!r2)x);
 r2);")

// ---------- 13.5.2 ----------

#thm("Solution", "解答", "13.5.2", "", "")

#bi[Let $mu$ be a store with a single location $l$][设 $mu$ 是只有一个位置 $l$ 的存储]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ mu = (l, lambda x : "Unit" . (!l)(x)) $]
]

#bi[and $Gamma$ the empty context.][而 $Gamma$ 是空上下文。]

#bi[Then $mu$ is well typed with respect to both of the following store typings:][那么 $mu$ 相对于下面两种存储定型都是良类型的：]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ Sigma_1 = l : "Unit" -> "Unit" $ #linebreak() $ Sigma_2 = l : "Unit" -> ("Unit" -> "Unit") $]
]

// ---------- 13.5.8 ----------

#thm("Solution", "解答", "13.5.8", "", "")

#bi[There are well-typed terms in this system that are not strongly normalizing. Exercise 13.1.2 gave one. Here is another:][这个系统中存在不强规范化的良类型项。练习 13.1.2 已经给出过一个。这里再给一个：]

#code("t1 = λr:Ref (Unit→Unit).
       (r := (λx:Unit. (!r)x);
        (!r) unit);
t2 = ref (λx:Unit. x);")

#bi[Applying $t_1$ to $t_2$ yields a (well-typed) divergent term.][把 $t_1$ 应用于 $t_2$ 就得到一个（良类型的）发散项。]

#p2[More generally, we can use the following steps to define arbitrary recursive functions using references. (This technique is actually used in some implementations of functional languages.)][更一般地，我们可以用下面的步骤借助引用定义任意递归函数。（这项技术实际上被一些函数式语言的实现所采用。）]

#bi[1. Allocate a $"ref"$ cell and initialize it with a dummy function of the appropriate type:][1. 分配一个 $"ref"$ 单元，并用一个类型适当的哑函数对它初始化：]

#code("factref = ref (λn:Nat.0);
▸ factref : Ref (Nat→Nat)")

#bi[2. Define the body of the function we are interested in, using the contents of the reference cell for making recursive calls:][2. 定义我们想要的函数体，并利用该引用单元的内容来做递归调用：]

#code("factbody =
  λn:Nat.
    if iszero n then 1 else times n ((!factref)(pred n));
▸ factbody : Nat → Nat")

#bi[3. “Backpatch” by storing the real body into the reference cell:][3. 把真正的函数体存进该引用单元，以此「回填」：]

#code("factref := factbody;")

#bi[4. Extract the contents of the reference cell and use it as desired:][4. 取出该引用单元的内容，随意使用：]

#code("fact = !factref;
fact 5;
▸ 120 : Nat")

// ---------- 14.1.1 ----------

#thm("Solution", "解答", "14.1.1", "", "")

#bi[Annotating $"error"$ with its intended type would break the type preservation property.][给 $"error"$ 标注上它预期的类型会破坏维型性。]

#bi[For example, the well-typed term][例如，良类型的项]

#code("(λx:Nat.x) ((λy:Bool.5) (error as Bool));")

#bi[(where $"error"$ $"as"$ $T$ is the type-annotated syntax for exceptions) would evaluate in one step to an ill-typed term:][（其中 $"error"$ $"as"$ $T$ 是异常的类型标注语法）会一步求值成一个不可定型的项：]

#code("(λx:Nat.x) (error as Bool);")

#bi[As the evaluation rules propagate an $"error"$ from the point where it occurs up to the top-level of a program, we may view it as having different types.][由于求值规则会把 $"error"$ 从它出现的位置一路传播到程序的顶层，我们可以把它看作具有不同的类型。]

#bi[The flexibility in the $"T-Error"$ rule permits us to do this.][$"T-Error"$ 规则中的灵活性使我们能够这样做。]

// ---------- 14.3.1 ----------

#thm("Solution", "解答", "14.3.1", "", "")

#bi[The Definition of Standard ML (Milner, Tofte, Harper, and MacQueen, 1997; Milner and Tofte, 1991b) formalizes the $"exn"$ type.][《The Definition of Standard ML》（Milner, Tofte, Harper 与 MacQueen，1997；Milner 与 Tofte，1991b）对 $"exn"$ 类型做了形式化。]

#bi[A related treatment can be found in Harper and Stone (2000).][相关的处理可见于 Harper 与 Stone（2000）。]

// ---------- 14.3.2 ----------

#thm("Solution", "解答", "14.3.2", "", "")

#bi[See Leroy and Pessaux (2000).][参见 Leroy 与 Pessaux（2000）。]

// ---------- 14.3.3 ----------

#thm("Solution", "解答", "14.3.3", "", "")

#bi[See Harper et al. (1993).][参见 Harper et al.（1993）。]

// ---------- 15.2.1 ----------

#thm("Solution", "解答", "15.2.1", "", "")

#rule-box(
  label: "S-Trans",
  premises: (
    ([${x:"Nat", y:"Nat", z:"Nat"} <: {y:"Nat", x:"Nat", z:"Nat"}$ #h(2pt) $"S-RcdPerm"$],),
    ([${y:"Nat", x:"Nat", z:"Nat"} <: {y:"Nat"}$ #h(2pt) $"S-RcdWidth"$],),
  ),
  conclusion: ([${x:"Nat", y:"Nat", z:"Nat"} <: {y:"Nat"}$],),
)

// ---------- 15.2.2 ----------

#thm("Solution", "解答", "15.2.2", "", "")

#bi[There are lots of other derivations with the same conclusion. Here is one:][结论相同的推导还有很多。下面是一种：]

#rule-box(
  label: "S-Arrow",
  premises: (
    ([$R_(x y) <: R_x$ #h(2pt) $"S-RcdWidth"$], [$"Nat" <: "Nat"$ #h(2pt) $"S-Refl"$]),
  ),
  conclusion: ([$R_x -> "Nat" <: R_(x y) -> "Nat"$],),
)

#rule-box(
  label: "T-Sub",
  premises: (
    ([$Gamma tack f : R_x -> "Nat"$], [$R_x -> "Nat" <: R_(x y) -> "Nat"$]),
  ),
  conclusion: ([$Gamma tack f : R_(x y) -> "Nat"$],),
)

#rule-box(
  label: "T-App",
  premises: (
    ([$Gamma tack f : R_(x y) -> "Nat"$], [$Gamma tack x y : R_(x y)$ #h(2pt) $"T-Var"$]),
  ),
  conclusion: ([$Gamma tack f space x y : "Nat"$],),
)

#bi[Here is another:][下面再给出一种：]

#rule-box(
  label: "T-Sub",
  premises: (
    ([$Gamma tack x y : R_(x y)$ #h(2pt) $"T-Var"$], [$R_(x y) <: R_x$ #h(2pt) $"S-RcdWidth"$]),
  ),
  conclusion: ([$Gamma tack x y : R_x$],),
)

#rule-box(
  label: "T-App",
  premises: (
    ([$Gamma tack f : R_x -> "Nat"$ #h(2pt) $"T-Var"$], [$Gamma tack x y : R_x$]),
  ),
  conclusion: ([$Gamma tack f space x y : "Nat"$],),
)

#bi[In fact, as the second example suggests, there are actually infinitely many typing derivations for any derivable statement in this calculus.][事实上，正如第二个例子所暗示的，在这个演算中任何可导出的陈述都有无穷多个定型推导。]

// ---------- 15.2.3 ----------

#thm("Solution", "解答", "15.2.3", "", "")

#bi[1. I count six: ${a:"Top", b:"Top"}$, ${b:"Top", a:"Top"}$, ${a:"Top"}$, ${b:"Top"}$, ${}$, and $"Top"$.][1. 我数出六个：${a:"Top", b:"Top"}$、${b:"Top", a:"Top"}$、${a:"Top"}$、${b:"Top"}$、${}$ 以及 $"Top"$。]

#bi[2. For example, let][2. 例如，令]

#code("S0 = {}
S1 = {a:Top}
S2 = {a:Top,b:Top}
S3 = {a:Top,b:Top,c:Top}
etc.")

#bi[3. For example, let $T_0 = S_0 -> "Top"$, $T_1 = S_1 -> "Top"$, $T_2 = S_2 -> "Top"$, etc.][3. 例如，令 $T_0 = S_0 -> "Top"$、$T_1 = S_1 -> "Top"$、$T_2 = S_2 -> "Top"$，等等。]

// ---------- 15.2.4 ----------

#thm("Solution", "解答", "15.2.4", "", "")

#bi[(1) No. If there were, it would have to be either an arrow or a record (it obviously can’t be $"Top"$). But a record type would not be a subtype of any of the arrow types, and vice versa.][（1）不存在。若存在，它必须是箭头类型或记录类型（显然不可能是 $"Top"$）。但记录类型不会成为任何箭头类型的子类型，反之亦然。]

#bi[(2) No again. If there were such an arrow type $T_1 -> T_2$, its domain type $T_1$ would have to be a subtype of every other type $S_1$; but we have just seen that this is not possible.][（2）仍然不存在。若存在这样的箭头类型 $T_1 -> T_2$，其定义域类型 $T_1$ 就必须是其他每个类型 $S_1$ 的子类型；但我们刚刚看到这是不可能的。]

// ---------- 15.2.5 ----------

#thm("Solution", "解答", "15.2.5", "", "")

#bi[Adding this rule would not be a good idea if we want to keep the existing evaluation semantics.][若想保持现有的求值语义，加入这条规则并不是个好主意。]

#bi[The new rule would allow us to derive, for example, that $"Nat" times "Bool" <: "Nat"$, which would mean that the stuck term][新规则会允许我们导出诸如 $"Nat" times "Bool" <: "Nat"$ 之类的结论，而这将意味着停滞项]

#block(width: 100%, above: 0.5em, below: 0.5em)[
  #align(center)[$ ("succ" space (5, "true")) $]
]

#bi[would be well typed, violating the progress theorem.][会是良类型的，从而违反可进性定理。]

#bi[The rule is safe in a “coercion semantics” (see §15.6), though even there it raises some algorithmic difficulties for subtype checking.][在「强制转换语义」中（见 §15.6）这条规则是安全的，不过即便在那里，它也会给子类型检查带来一些算法上的困难。]

// ---------- 15.3.1 ----------

#thm("Solution", "解答", "15.3.1", "", "")

#bi[By adding bogus pairs to the subtype relation, we can break both preservation and progress.][通过给子类型关系加入虚假的类型对，我们可以同时破坏维型性与可进性。]

#bi[For example, adding the axiom][例如，加入公理]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ {x: {}} <: {x: "Top" -> "Top"} $]
]

#bi[allows us to derive $Gamma tack t : "Top"$, where $t = ({x = {}}.x) {}$. But $t -> {}{}$, which is not typable—a violation of preservation.][就使我们能够导出 $Gamma tack t : "Top"$，其中 $t = ({x = {}}.x) {}$。但 $t -> {}{}$，而该式的不可定型——这违反了维型性。]

#bi[Alternatively, if we add the axiom][或者，若加入公理]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ {} <: "Top" -> "Top" $]
]

#bi[then the term ${}{}$ is typable, but this term is stuck and not a value—a violation of progress.][那么项 ${}{}$ 就是可定型的，但它是停滞的且不是值——这违反了可进性。]

#p2[On the other hand, taking away pairs from the subtype relation is actually harmless.][另一方面，从子类型关系中删去一些类型对其实是无害的。]

#bi[The only place where the typing relation is mentioned in the statement of the progress property is in the premises, so restricting the subtype relation, and hence the typing relation, can only make it easier for progress to hold.][在可进性性质的陈述中，定型关系只出现在前提里，因此限制子类型关系、进而限制定型关系，只会使可进性更容易成立。]

#bi[In the case of the preservation property, we might worry that taking away the transitivity rule, in particular, would cause trouble.][就维型性而言，我们可能会担心，特别是删去传递性规则会带来麻烦。]

#bi[The reason it does not is, intuitively, that its role in the system is actually inessential, in the sense that the subsumption rule $"T-Sub"$ can be used to recover transitivity.][它不会带来麻烦，直观上的原因是这条规则在系统中其实无关紧要：包含规则 $"T-Sub"$ 可以用来找回传递性。]

#bi[For example, instead of][例如，与其写]

#rule-box(
  label: "S-Trans",
  premises: (([$S <: U$], [$U <: T$]),),
  conclusion: ([$S <: T$],),
)

#rule-box(
  label: "T-Sub",
  premises: (([$Gamma tack t : S$], [$S <: T$]),),
  conclusion: ([$Gamma tack t : T$],),
)

#bi[we can always write:][我们总可以写成：]

#rule-box(
  label: "T-Sub",
  premises: (([$Gamma tack t : S$], [$S <: U$]),),
  conclusion: ([$Gamma tack t : U$],),
)

#rule-box(
  label: "T-Sub",
  premises: (([$Gamma tack t : U$], [$U <: T$]),),
  conclusion: ([$Gamma tack t : T$],),
)

// ---------- 15.3.2 ----------

#thm("Solution", "解答", "15.3.2", "", "")

#bi[1. By induction on subtyping derivations.][1. 对子类型化的推导作归纳。]

#bi[By inspection of the subtyping rules in Figures 15-1 and 15-3, it is clear that the final rule in the derivation of $S <: T_1 -> T_2$ must be $"S-Refl"$, $"S-Trans"$, or $"S-Arrow"$.][查看图 15-1 与图 15-3 中的子类型化规则即可清楚看到，$S <: T_1 -> T_2$ 的推导中最后一条规则必然是 $"S-Refl"$、$"S-Trans"$ 或 $"S-Arrow"$。]

#bi[If the final rule is $"S-Refl"$, then the result is immediate (since in this case $S = T_1 -> T_2$, and we can derive both $T_1 <: T_1$ and $T_2 <: T_2$ by reflexivity).][若最后一条规则是 $"S-Refl"$，则结论直接可得（因为此时 $S = T_1 -> T_2$，而由自反性可导出 $T_1 <: T_1$ 与 $T_2 <: T_2$）。]

#bi[If the final rule is $"S-Trans"$, then we have subderivations with conclusions $S <: U$ and $U <: T_1 -> T_2$ for some type $U$.][若最后一条规则是 $"S-Trans"$，则对某个类型 $U$，我们有结论为 $S <: U$ 与 $U <: T_1 -> T_2$ 的子推导。]

#bi[Applying the induction hypothesis to the second subderivation, we see that $U$ has the form $U_1 -> U_2$, with $T_1 <: U_1$ and $U_2 <: T_2$.][对第二个子推导应用归纳假设可知，$U$ 形如 $U_1 -> U_2$，且 $T_1 <: U_1$、$U_2 <: T_2$。]

#bi[Now, since we know that $U$ is an arrow type, we can apply the induction hypothesis to the first subderivation to obtain $S = S_1 -> S_2$ with $U_1 <: S_1$ and $S_2 <: U_2$.][既然已知 $U$ 是箭头类型，我们就可以对第一个子推导应用归纳假设，得到 $S = S_1 -> S_2$，且 $U_1 <: S_1$、$S_2 <: U_2$。]

#bi[Finally, we can use $"S-Trans"$ twice to reassemble the facts we have established, obtaining $T_1 <: S_1$ (from $T_1 <: U_1$ and $U_1 <: S_1$) and $S_2 <: T_2$ (from $S_2 <: U_2$ and $U_2 <: T_2$).][最后，我们可以两次使用 $"S-Trans"$ 把已建立的事实重新拼起来，得到 $T_1 <: S_1$（由 $T_1 <: U_1$ 与 $U_1 <: S_1$）以及 $S_2 <: T_2$（由 $S_2 <: U_2$ 与 $U_2 <: T_2$）。]

#bi[If the final rule is $"S-Arrow"$, then $S$ has the desired form and the immediate subderivations are exactly the facts we need about the parts of $S$.][若最后一条规则是 $"S-Arrow"$，则 $S$ 具有所需的形式，而直接的各子推导正是我们需要的关于 $S$ 各部分的事实。]

#bi[2. By induction on subtyping derivations.][2. 对子类型化的推导作归纳。]

#bi[Again, inspecting the subtyping rules reveals that the final rule in the derivation of $S <: {l_i : T_i^(i in 1..n)}$ must be $"S-Refl"$, $"S-Trans"$, $"S-RcdWidth"$, $"S-RcdDepth"$, or $"S-RcdPerm"$.][再次查看子类型化规则可知，$S <: {l_i : T_i^(i in 1..n)}$ 的推导中最后一条规则必然是 $"S-Refl"$、$"S-Trans"$、$"S-RcdWidth"$、$"S-RcdDepth"$ 或 $"S-RcdPerm"$。]

#bi[The case for $"S-Refl"$ is trivial. The cases for $"S-RcdWidth"$, $"S-RcdDepth"$, and $"S-RcdPerm"$ are all immediate.][$"S-Refl"$ 情形是平凡的。$"S-RcdWidth"$、$"S-RcdDepth"$ 与 $"S-RcdPerm"$ 三种情形都直接可得。]

#bi[If the final rule is $"S-Trans"$, then we have subderivations with conclusions $S <: U$ and $U <: {l_i : T_i^(i in 1..n)}$ for some type $U$.][若最后一条规则是 $"S-Trans"$，则对某个类型 $U$，我们有结论为 $S <: U$ 与 $U <: {l_i : T_i^(i in 1..n)}$ 的子推导。]

#bi[Applying the induction hypothesis to the second subderivation, we see that $U$ has the form ${u_a : U_a^(a in 1..o)}$, with ${l_i^(i in 1..n)} subset.eq {u_a^(a in 1..o)}$ and with $U_a <: T_i$ for each $l_i = u_a$.][对第二个子推导应用归纳假设可知，$U$ 形如 ${u_a : U_a^(a in 1..o)}$，且 ${l_i^(i in 1..n)} subset.eq {u_a^(a in 1..o)}$，并对每个 $l_i = u_a$ 有 $U_a <: T_i$。]

#bi[Now, since we know that $U$ is a record type, we can apply the induction hypothesis to the first subderivation to obtain $S = {k_j : S_j^(j in 1..m)}$, with ${u_a^(a in 1..o)} subset.eq {k_j^(j in 1..m)}$ and with $S_j <: U_a$ for each $u_a = k_j$.][既然已知 $U$ 是记录类型，我们就可以对第一个子推导应用归纳假设，得到 $S = {k_j : S_j^(j in 1..m)}$，且 ${u_a^(a in 1..o)} subset.eq {k_j^(j in 1..m)}$，并对每个 $u_a = k_j$ 有 $S_j <: U_a$。]

#bi[Reassembling these facts, we obtain ${l_i^(i in 1..n)} subset.eq {k_j^(j in 1..m)}$ by the transitivity of set inclusion, and $S_j <: T_i$ by $"S-Trans"$ for each $l_i = k_j$, since each label in $T$ must also be in $U$ (i.e., $l_i$ must be equal to $u_a$ for some $a$), and then we know $S_j <: U_a$ and $U_a <: T_i$.][把这些事实重新拼起来，由集合包含的传递性得到 ${l_i^(i in 1..n)} subset.eq {k_j^(j in 1..m)}$；而对每个 $l_i = k_j$，由 $"S-Trans"$ 得 $S_j <: T_i$，因为 $T$ 中的每个标签也必在 $U$ 中（即 $l_i$ 必等于某个 $a$ 上的 $u_a$），于是我们知道 $S_j <: U_a$ 且 $U_a <: T_i$。]

#bi[(The awkward choice of metavariable names here is unavoidable: there just aren’t enough roman letters to go around.)][（这里元变量名字的别扭选择是不可避免的：罗马字母实在不够用。）]

// ---------- 15.3.6 ----------

#thm("Solution", "解答", "15.3.6", "", "")

#bi[Both parts proceed by induction on typing derivations. We show the argument just for the first part.][两部分都对定型推导作归纳。我们只给出第一部分的论证。]

#bi[By inspection of the typing rules, it is clear that the final rule in a derivation of $tack v : T_1 -> T_2$ must be either $"T-Abs"$ or $"T-Sub"$.][查看定型规则即可清楚看到，$tack v : T_1 -> T_2$ 的推导中最后一条规则必然是 $"T-Abs"$ 或 $"T-Sub"$。]

#bi[If it is $"T-Abs"$, then the desired result is immediate from the premise of the rule. So suppose the last rule is $"T-Sub"$.][若是 $"T-Abs"$，则所需结论直接由该规则的前提可得。于是设最后一条规则是 $"T-Sub"$。]

#bi[From the premises of $"T-Sub"$, we have $tack v : S$ and $S <: T_1 -> T_2$. From the inversion lemma (15.3.2), we know that $S$ has the form $S_1 -> S_2$. The result now follows from the induction hypothesis.][由 $"T-Sub"$ 的前提有 $tack v : S$ 与 $S <: T_1 -> T_2$。由反演引理（15.3.2）可知 $S$ 形如 $S_1 -> S_2$。结论现在由归纳假设得出。]

// ---------- 16.1.2 ----------

#thm("Solution", "解答", "16.1.2", "", "")

#bi[Part (1) is a straightforward induction on the structure of $S$.][第（1）部分是对 $S$ 的结构作直接归纳。]

#bi[For part (2), we first note that, by part (1), if there is any derivation of $S <: T$, then there is a reflexivity-free one.][对于第（2）部分，我们先注意：由第（1）部分，若存在 $S <: T$ 的推导，则存在一个不使用自反性的推导。]

#bi[We now proceed by induction on the size of a reflexivity-free derivation of $S <: T$.][现在我们通过对 $S <: T$ 的一个无自反性推导的大小作归纳来进行。]

#bi[Note that we are arguing by induction on the size of the derivation, rather than on its structure, as we have done in the past.][注意，我们是对推导的大小作归纳，而不是像过去那样对推导的结构作归纳。]

#bi[This is necessary because, in the arrow and record cases, we apply the induction hypothesis to newly constructed derivations that do not appear as subderivations of the original.][这是必要的，因为在箭头与记录情形中，我们对新构造出来的、并不作为原推导子推导出现的推导应用归纳假设。]

#bi[If the final rule in the derivation is anything other than $"S-Trans"$, then the result follows directly by the induction hypothesis (i.e., by the induction hypothesis, all of the subderivations of this final rule can be replaced by derivations not involving transitivity; since the final rule itself is not transitivity either, the whole derivation is now transitivity-free).][若推导中最后一条规则不是 $"S-Trans"$，则结论直接由归纳假设得出（即：由归纳假设，这条最后规则的各子推导都可替换为不涉及传递性的推导；既然最后一条规则本身也不是传递性，那么整个推导现在就不含传递性了）。]

#bi[So suppose the final rule is $"S-Trans"$—i.e., that we are given subderivations with conclusions $S <: U$ and $U <: T$, for some type $U$. We proceed by cases on the pair of final rules in both of these subderivations.][于是设最后一条规则是 $"S-Trans"$——即对某个类型 $U$，给定结论为 $S <: U$ 与 $U <: T$ 的子推导。我们对这两个子推导中最后规则的组合分情形讨论。]

#bi[*Case* $"Any"$/$"S-Top"$: $T = "Top"$. If the right-hand derivation ends with $"S-Top"$, then the result is immediate, since $S <: "Top"$ can be derived from $"S-Top"$ no matter what $S$ is.][*情形* $"Any"$/$"S-Top"$：$T = "Top"$。若右边的推导以 $"S-Top"$ 结束，则结论直接可得，因为无论 $S$ 是什么，都可以由 $"S-Top"$ 导出 $S <: "Top"$。]

#bi[*Case* $"S-Top"$/$"Any"$: $U = "Top"$. If the left-hand subderivation ends with $"S-Top"$, we first note that, by the induction hypothesis, we may suppose that the right-hand subderivation is transitivity-free.][*情形* $"S-Top"$/$"Any"$：$U = "Top"$。若左边的子推导以 $"S-Top"$ 结束，我们先注意：由归纳假设，可以假定右边的子推导不含传递性。]

#bi[Now, inspecting the subtyping rules, we see that the final rule in this subderivation must be $"S-Top"$ (we have already eliminated reflexivity, and all the other rules demand that $U$ be either an arrow or a record). The result then follows by $"S-Top"$.][现在查看子类型化规则可知，这个子推导中最后一条规则必是 $"S-Top"$（我们已经排除了自反性，而其余所有规则都要求 $U$ 是箭头或记录）。结论随即由 $"S-Top"$ 得出。]

#bi[*Case* $"S-Arrow"$/$"S-Arrow"$: $S = S_1 -> S_2$, $U = U_1 -> U_2$, $T = T_1 -> T_2$, with $U_1 <: S_1$, $S_2 <: U_2$, $T_1 <: U_1$, and $U_2 <: T_2$.][*情形* $"S-Arrow"$/$"S-Arrow"$：$S = S_1 -> S_2$，$U = U_1 -> U_2$，$T = T_1 -> T_2$，且 $U_1 <: S_1$、$S_2 <: U_2$、$T_1 <: U_1$、$U_2 <: T_2$。]

#bi[Using $"S-Trans"$, we can construct derivations of $T_1 <: S_1$ and $S_2 <: T_2$ from the given subderivations.][利用 $"S-Trans"$，我们可以由给定的子推导构造出 $T_1 <: S_1$ 与 $S_2 <: T_2$ 的推导。]

#bi[Moreover, these new derivations are strictly smaller than the original derivation, so the induction hypothesis can be applied to obtain transitivity-free derivations of $T_1 <: S_1$ and $S_2 <: T_2$.][此外，这些新推导严格小于原来的推导，因此可以应用归纳假设获得 $T_1 <: S_1$ 与 $S_2 <: T_2$ 的无传递性推导。]

#bi[Combining these with $"S-Arrow"$, we obtain a transitivity-free derivation of $S_1 -> S_2 <: T_1 -> T_2$.][把它们与 $"S-Arrow"$ 结合，就得到 $S_1 -> S_2 <: T_1 -> T_2$ 的一个无传递性推导。]

#bi[*Case* $"S-Rcd"$/$"S-Rcd"$: Similar.][*情形* $"S-Rcd"$/$"S-Rcd"$：类似。]

#bi[*Other cases:* The other combinations ($"S-Arrow"$/$"S-Rcd"$ and $"S-Rcd"$/$"S-Arrow"$) are not possible, since they place incompatible constraints on the form of $U$.][*其他情形：*其余组合（$"S-Arrow"$/$"S-Rcd"$ 与 $"S-Rcd"$/$"S-Arrow"$）不可能出现，因为它们对 $U$ 的形式提出了不相容的约束。]

// ---------- 16.1.3 ----------

#thm("Solution", "解答", "16.1.3", "", "")

#bi[If we add $"Bool"$, then the first part of Lemma 16.1.2 needs to be modified a little.][若加入 $"Bool"$，则引理 16.1.2 的第一部分需要稍作修改。]

#bi[It should now read, “$S <: S$ can be derived for every type $S$ without using $"S-Refl"$ except at type $"Bool"$.”][它现在应读作：「对每个类型 $S$，都可以在不使用 $"S-Refl"$ 的情况下导出 $S <: S$，但在类型 $"Bool"$ 上除外。」]

#bi[Alternatively, we can add a rule][或者，我们也可以加入一条规则]

#block(width: 100%, above: 0.45em, below: 0.45em)[
  #align(center)[$ "Bool" <: "Bool" $]
]

#bi[to the definition of subtyping and then show that $"S-Refl"$ can be dropped from the enriched system.][到子类型化的定义中，然后证明可以从这个增强后的系统中去掉 $"S-Refl"$。]

// ---------- 16.2.5 ----------

#thm("Solution", "解答", "16.2.5", "", "")

#bi[By induction on declarative typing derivations. Proceed by cases on the final rule in the derivation.][对声明式定型推导作归纳，并对推导中最后一条规则分情形讨论。]

#bi[*Case* $"T-Var"$: $t = x$, $Gamma(x) = T$. Immediate, by $"TA-Var"$.][*情形* $"T-Var"$：$t = x$，$Gamma(x) = T$。由 $"TA-Var"$ 直接可得。]

#bi[*Case* $"T-Abs"$: $t = lambda x : T_1 . t_2$, $Gamma, x : T_1 tack t_2 : T_2$, $T = T_1 -> T_2$.][*情形* $"T-Abs"$：$t = lambda x : T_1 . t_2$，$Gamma, x : T_1 tack t_2 : T_2$，$T = T_1 -> T_2$。]

#bi[By the induction hypothesis, $Gamma, x : T_1 tack t_2 : S_2$ for some $S_2 <: T_2$. By $"TA-Abs"$, $Gamma tack lambda x : T_1 . t_2 : T_1 -> S_2$. By $"S-Arrow"$, $T_1 -> S_2 <: T_1 -> T_2$, as required.][由归纳假设，对某个 $S_2 <: T_2$ 有 $Gamma, x : T_1 tack t_2 : S_2$。由 $"TA-Abs"$ 得 $Gamma tack lambda x : T_1 . t_2 : T_1 -> S_2$。由 $"S-Arrow"$ 得 $T_1 -> S_2 <: T_1 -> T_2$，这正是所需。]

#bi[*Case* $"T-App"$: $t = t_1 space t_2$, $Gamma tack t_1 : T_(11) -> T_(12)$, $Gamma tack t_2 : T_(11)$, $T = T_(12)$.][*情形* $"T-App"$：$t = t_1 space t_2$，$Gamma tack t_1 : T_(11) -> T_(12)$，$Gamma tack t_2 : T_(11)$，$T = T_(12)$。]

#bi[By the induction hypothesis, $Gamma tack t_1 : S_1$ for some $S_1 <: T_(11) -> T_(12)$ and $Gamma tack t_2 : S_2$ for some $S_2 <: T_(11)$.][由归纳假设，对某个 $S_1 <: T_(11) -> T_(12)$ 有 $Gamma tack t_1 : S_1$，并对某个 $S_2 <: T_(11)$ 有 $Gamma tack t_2 : S_2$。]

#bi[By the inversion lemma for the subtype relation (15.3.2), $S_1$ must have the form $S_(11) -> S_(12)$, for some $S_(11)$ and $S_(12)$ with $T_(11) <: S_(11)$ and $S_(12) <: T_(12)$.][由子类型关系的反演引理（15.3.2），$S_1$ 必形如 $S_(11) -> S_(12)$，其中 $T_(11) <: S_(11)$、$S_(12) <: T_(12)$。]

#bi[By transitivity, $S_2 <: S_(11)$. By the completeness of algorithmic subtyping, $tack S_2 <: S_(11)$.][由传递性得 $S_2 <: S_(11)$。由算法化子类型化的完全性得 $tack S_2 <: S_(11)$。]

#bi[Now, by $"TA-App"$, $Gamma tack t_1 space t_2 : S_(12)$, which finishes this case (since we already have $S_(12) <: T_(12)$).][现在由 $"TA-App"$ 得 $Gamma tack t_1 space t_2 : S_(12)$，这就完成了本情形（因为已有 $S_(12) <: T_(12)$）。]

#bi[*Case* $"T-Rcd"$: $t = {l_i = t_i^(i in 1..n)}$, $Gamma tack t_i : T_i$ for each $i$, $T = {l_i : T_i^(i in 1..n)}$. Straightforward.][*情形* $"T-Rcd"$：$t = {l_i = t_i^(i in 1..n)}$，对每个 $i$ 有 $Gamma tack t_i : T_i$，$T = {l_i : T_i^(i in 1..n)}$。直接可得。]

#bi[*Case* $"T-Proj"$: $t = t_1 . l_j$, $Gamma tack t_1 : {l_i : T_i^(i in 1..n)}$, $T = T_j$. Similar to the application case.][*情形* $"T-Proj"$：$t = t_1 . l_j$，$Gamma tack t_1 : {l_i : T_i^(i in 1..n)}$，$T = T_j$。与应用情形类似。]

#bi[*Case* $"T-Sub"$: $t : S$, $S <: T$. By the induction hypothesis and transitivity of subtyping.][*情形* $"T-Sub"$：$t : S$，$S <: T$。由归纳假设与子类型化的传递性可得。]

// ---------- 16.2.6 ----------

#thm("Solution", "解答", "16.2.6", "", "")

#bi[The term $lambda x : {a:"Nat"} . x$ has both the types ${a:"Nat"} -> {a:"Nat"}$ and ${a:"Nat"} -> "Top"$ under the declarative rules.][在声明式规则下，项 $lambda x : {a:"Nat"} . x$ 同时具有类型 ${a:"Nat"} -> {a:"Nat"}$ 与 ${a:"Nat"} -> "Top"$。]

#bi[But without $"S-Arrow"$, these types are incomparable (and there is no type that lies beneath both of them).][但若没有 $"S-Arrow"$，这两个类型是不可比较的（而且不存在同时位于二者之下的类型）。]

// ---------- 16.3.2 ----------

#thm("Solution", "解答", "16.3.2", "", "")

#bi[We begin by giving a mutually recursive pair of algorithms that, we claim (and will show, below), calculate the join $J$ and meet $M$, respectively, of a pair of types $S$ and $T$.][我们先给出一对互递归的算法；我们断言（并在下面证明）它们分别计算类型对 $S$ 与 $T$ 的并 $J$ 与交 $M$。]

#bi[The second algorithm may also fail, signaling that $S$ and $T$ have no meet.][第二个算法还可能失败，表示 $S$ 与 $T$ 没有交。]

#block(width: 100%, above: 0.6em, below: 0.6em)[
  #text(size: 8pt)[
    #align(center)[$ S or T = & quad "Bool" && "if" S = T = "Bool" \
      & quad M_1 -> J_2 && "if" S = S_1 -> S_2, T = T_1 -> T_2, S_1 and T_1 = M_1, S_2 or T_2 = J_2 \
      & quad {j_l : J_l | l in 1..q} && "if" S = {k_j : S_j | j in 1..m}, T = {l_i : T_i | i in 1..n}, \
      & && {j_l | l in 1..q} = {k_j | j in 1..m} inter {l_i | i in 1..n}, \
      & && S_j or T_i = J_l "for each" j_l = k_j = l_i, \
      & quad "Top" && "otherwise" $]
  ]
]
