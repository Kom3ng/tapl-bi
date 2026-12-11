#import "../template.typ": *

// 附录 A 第四部分（原文 build/src/appa4.txt）：接续 22.4.6 的解答。
// template.typ 的 #code 在 Typst 0.13 下会把 leading 传给 text() 而报错，这里按同样版式本地定义。
#let code(lines) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.2em),
  breakable: false,
  {
    set par(leading: 0.5em)
    text(font: mono-font, size: 8.2pt, lines.map(l => l).join(linebreak()))
  }
)

// 局部覆盖 #bi：版式与 template 完全一致，只额外禁止一个对照块跨页拆开
//（否则同一句的英文栏与中文栏会被分置两页）。
#let bi(en, zh) = block(
  above: 0.46em, below: 0.46em, width: 100%, breakable: false,
  grid(
    columns: (1fr, 1fr), column-gutter: 20pt,
    align: (left + top, left + top),
    block({
      set text(font: lat-font, size: en-size, lang: "en", hyphenate: true)
      set par(justify: true, leading: 0.58em)
      en
    }),
    block({
      set text(font: cjk-font, size: zh-size, lang: "zh")
      set par(justify: true, leading: 0.66em)
      zh
    }),
  ),
)

// 通栏公式（纯记号，无需翻译）
#let dm(body) = block(width: 100%, above: 0.62em, below: 0.62em)[
  #align(center)[#body]
]

// 通栏陈述式公式（英文 + 中文译文）
#let dsp(en, zh) = block(width: 100%, above: 0.62em, below: 0.62em)[
  #align(center)[#en]
  #v(1.5pt)
  #align(center)[#text(font: cjk-font, size: 9.1pt)[#zh]]
]

#code((
  "let applysubst constr tyT =",
  "  List.fold_left",
  "    (fun tyS (TyId(tyX),tyC2) -> substinty tyX tyC2 tyS)",
  "    tyT (List.rev constr)",
))

#bi[The unification function also needs to be able to apply a substitution to all the types in some constraint set:][合一函数还需要能把一个替换应用到某个约束集中的所有类型上：]

#code((
  "let substinconstr tyX tyT constr =",
  "  List.map",
  "    (fun (tyS1,tyS2) ->",
  "      (substinty tyX tyT tyS1, substinty tyX tyT tyS2))",
  "    constr",
))

#bi[Also crucial is the “occur-check” that detects circular dependencies:][同样关键的是检测循环依赖的「出现检查」：]

#code((
  "let occursin tyX tyT =",
  "  let rec o tyT = match tyT with",
  "      TyArr(tyT1,tyT2) -> o tyT1 || o tyT2",
  "    | TyNat -> false",
  "    | TyBool -> false",
  "    | TyId(s) -> (s=tyX)",
  "  in o tyT",
))

#bi[The unification function is now a direct transcription of the pseudocode given in Figure 22-2. As usual, it takes a file position and string as extra arguments to be used in printing error messages when unification fails.][现在，这个合一函数是对图 22-2 给出的伪代码的直接转写。与通常一样，它把文件位置和一个字符串作为额外参数，以便在合一失败时打印错误消息。]

#code((
  "let unify fi ctx msg constr =",
  "  let rec u constr = match constr with",
  "      | (tyS,TyId(tyX)) :: rest ->",
  "          if tyS = TyId(tyX) then u rest",
  "          else if occursin tyX tyS then",
  "            error fi (msg ^ \": circular constraints\")",
  "          else",
  "            List.append (u (substinconstr tyX tyS rest))",
  "              [(TyId(tyX),tyS)]",
  "      | (TyId(tyX),tyT) :: rest ->",
  "          if tyT = TyId(tyX) then u rest",
  "          else if occursin tyX tyT then",
  "            error fi (msg ^ \": circular constraints\")",
  "          else",
  "            List.append (u (substinconstr tyX tyT rest))",
  "              [(TyId(tyX),tyT)]",
  "      | (TyNat,TyNat) :: rest -> u rest",
  "      | (TyBool,TyBool) :: rest -> u rest",
  "      | (TyArr(tyS1,tyS2),TyArr(tyT1,tyT2)) :: rest ->",
  "          u ((tyS1,tyT1) :: (tyS2,tyT2) :: rest)",
  "      | (tyS,tyT)::rest ->",
  "          error fi \"Unsolvable constraints\"",
  "  in",
  "  u constr",
))

#bi[This pedagogical version of the unifier does not work very hard to print useful error messages.][这个教学版的合一器并没有花多大力气去打印有用的错误消息。]

#bi[In practice, “explaining” type errors can be one of the hardest parts of engineering a production compiler for a language with type reconstruction. See Wand (1986).][在实践中，对于一种带类型重构的语言来说，「解释」类型错误可能是构造生产级编译器时最困难的部分之一。参见 Wand（1986）。]

#thm("Solution", "解答", "22.5.6", "", "")

#bi[Extending the type reconstruction algorithm to handle records is not straightforward, though it can be done.][把类型重构算法推广到能处理记录并不简单，尽管是可以做到的。]

#bi[The main difficulty is that it is not clear what constraints should be generated for a record projection. A naive first attempt would be][主要困难在于：不清楚对记录投影应当生成什么约束。一个朴素的最初尝试是]

#rule-box(
  premises: (($Gamma tack t : T |_X C$,),),
  conclusion: ($Gamma tack t.l_i : X |_X C, quad (T = {l_i : X})$),
)

#bi[but this is not satisfactory, since this rule says, in effect, that the field $l_i$ can be projected only from a record containing just the field $l_i$ and no others.][但这并不令人满意，因为这条规则实际上说的是：只有当记录恰好只含字段 $l_i$ 而不含其他字段时，才能从它投影出字段 $l_i$。]

#bi[An elegant solution was proposed by Wand (1987) and further developed by Wand (1988, 1989b), Remy (1989, 1990), and others.][Wand（1987）提出了一个优雅的解决方案，Wand（1988，1989b）、Remy（1989，1990）等人又作了进一步发展。]

#bi[We introduce a new kind of variable, called a row variable, ranging not over types but over “rows” of field labels and associated types.][我们引入一种新的变量，称为行变量，它取值的范围不是类型，而是由字段标签及相关类型构成的「行」。]

#bi[Using row variables, the constraint generation rule for field projection can be written][使用行变量，字段投影的约束生成规则可以写成]

#rule-box(
  label: "CT-Proj",
  premises: (($Gamma tack t_0 : T |_X C$,),),
  conclusion: ($Gamma tack t_0.l_i : X |_X C, quad (T = {l_i : X} ⊕ rho)$),
)

#bi[where $sigma$ and $rho$ are row variables and the operator $⊕$ combines two rows (assuming that their fields are disjoint).][其中 $sigma$ 与 $rho$ 是行变量，算子 $⊕$ 把两行合并（假定它们的字段不相交）。]

#bi[That is, the term $t.l_i$ has type $X$ if $t$ has a record type with fields $rho$, where $rho$ contains the field $l_i : X$ and some other fields $sigma$.][也就是说，若项 $t$ 具有带字段 $rho$ 的记录类型，而 $rho$ 含字段 $l_i : X$ 以及另一些字段 $sigma$，则项 $t.l_i$ 具有类型 $X$。]

#bi[The constraints generated by this refined algorithm are more complicated than the simple sets of equations between types with unification variables of the original reconstruction algorithm, since the new constraint sets also involve the associative and commutative operator $⊕$.][这个精化算法生成的约束，比原先重构算法中带合一变量的简单类型方程集更复杂，因为新的约束集还涉及满足结合律与交换律的算子 $⊕$。]

#bi[A simple form of equational unification is needed to find solutions to such constraint sets.][需要一种简单形式的等式合一，才能求出这类约束集的解。]

#thm("Solution", "解答", "23.4.3", "", "")

#bi[Here is the standard solution using an auxiliary append][下面是使用辅助函数 append 的标准解答]

#code((
  "append = λX. (fix (λapp:(List X) → (List X) → (List X).",
  "  λl1:List X. λl2:List X.",
  "    if isnil [X] l1 then l2",
  "    else cons [X] (head [X] l1)",
  "           (app (tail [X] l1) l2)));",
  "▶ append : ∀X. List X → List X → List X",
  "reverse =",
  "  λX.",
  "    (fix (λrev:(List X) → (List X).",
  "      λl: (List X).",
  "        if isnil [X] l",
  "        then nil [X]",
  "        else append [X] (rev (tail [X] l))",
  "               (cons [X] (head [X] l) (nil [X]))));",
  "▶ reverse : ∀X. List X → List X",
))

#thm("Solution", "解答", "23.4.5", "", "")

#code((
  "and = λb:CBool. λc:CBool.",
  "  λX. λt:X. λf:X. b [X] (c [X] t f) f;",
))

#thm("Solution", "解答", "23.4.6", "", "")

#code((
  "iszro = λn:CNat. n [Bool] (λb:Bool. false) true;",
))

#thm("Solution", "解答", "23.4.8", "", "")

#code((
  "pairNat = λn1:CNat. λn2:CNat.",
  "  λX. λf:CNat→CNat→X. f n1 n2;",
  "fstNat = λp:PairNat. p [CNat] (λn1:CNat. λn2:CNat. n1);",
  "sndNat = λp:PairNat. p [CNat] (λn1:CNat. λn2:CNat. n2);",
))

#thm("Solution", "解答", "23.4.9", "", "")

#code((
  "zz = pairNat c0 c0;",
  "f = λp:PairNat. pairNat (sndNat p) (cplus c1 (sndNat p));",
  "prd = λm:CNat. fstNat (m [PairNat] f zz);",
))

#thm("Solution", "解答", "23.4.10", "", "")

#code((
  "vpred = λn:CNat. λX. λs:X→X.",
  "  λz:X.",
  "  (n [(X→X)→X]",
  "     (λp:(X→X)→X. λq:(X→X). q (p s))",
  "     (λx:X→X. z))",
  "  (λx:X. x);",
  "▶ vpred : CNat → CNat",
))

#bi[#text(size: 8.2pt, style: "italic")[I’m grateful to Michael Levin for making me aware of this example.]][#text(font: cjk-font, size: 8.8pt, style: "italic")[感谢 Michael Levin 让我注意到这个例子。]]

#thm("Solution", "解答", "23.4.11", "", "")

#code((
  "head = λX. λdefault:X. λl:List X.",
  "  l [X] (λhd:X. λtl:X. hd) default;",
))

#thm("Solution", "解答", "23.4.12", "", "")

#bi[The insertion function is the trickiest part of this exercise.][插入函数是本练习中最棘手的部分。]

#bi[This solution works by applying the given list $l$ to a function that constructs two new lists, one identical to the original and the other including $e$.][本解答的做法是：把给定的列表 $l$ 应用到一个函数上，该函数构造两个新列表，一个与原列表相同，另一个包含 $e$。]

#bi[For each element $"hd"$ of $l$ (working from right to left), this function is passed $"hd"$ and the pair of lists already constructed for the elements to the right of $"hd"$.][对 $l$ 的每个元素 $"hd"$（从右向左处理），该函数会收到 $"hd"$ 以及为 $"hd"$ 右侧各元素已构造好的那一对列表。]

#bi[The new pair of lists is built by comparing $e$ with $"hd"$: if it is smaller or equal, then it belongs at the beginning of the second resulting list; we therefore build the second resulting list by adding $e$ to the front of the first list we were passed (the one that does not yet contain $e$).][新的一对列表通过比较 $e$ 与 $"hd"$ 来构造：若 $e$ 小于或等于 $"hd"$，它就应位于第二个结果列表的开头；因此我们把 $e$ 加到传进来的第一个列表（尚未含 $e$ 的那个）的前面，作为新的第二个结果列表。]

#bi[On the other hand, if $e$ is greater than $"hd"$, then it belongs somewhere in the middle of the second list, and we construct a new second list by simply appending $"hd"$ to the already-constructed second list that we were passed.][另一方面，若 $e$ 大于 $"hd"$，它应位于第二个列表中间的某处，于是我们只需把 $"hd"$ 追加到传进来的、已构造好的第二个列表上，得到新的第二个列表。]

#code((
  "insert =",
  "  λX. λleq:X→X→Bool. λl:List X. λe:X.",
  "    let res =",
  "      l [Pair (List X) (List X)]",
  "        (λhd:X. λacc: Pair (List X) (List X).",
  "          let rest = fst [List X] [List X] acc in",
  "          let newrest = cons [X] hd rest in",
  "          let restwithe = snd [List X] [List X] acc in",
  "          let newrestwithe =",
  "            if leq e hd",
  "            then cons [X] e (cons [X] hd rest)",
  "            else cons [X] hd restwithe in",
  "          pair [List X] [List X] newrest newrestwithe)",
  "        (pair [List X] [List X] (nil [X]) (cons [X] e (nil [X])))",
  "    in snd [List X] [List X] res;",
  "▶ insert : ∀X. (X→X→Bool) → List X → X → List X",
))

#bi[Next we need a comparison function for numbers. Since we’re using primitive numbers, we need to use fix to write it. (We could avoid fix altogether by using CNat here instead of Nat.)][接下来需要一个数值比较函数。由于这里用的是原始数值，我们必须用 fix 来写它。（如果把这里的 Nat 换成 CNat，就完全可以避开 fix。）]

#code((
  "leqnat =",
  "  fix (λf:Nat→Nat→Bool. λm:Nat. λn:Nat.",
  "    if iszero m then true",
  "    else if iszero n then false",
  "    else f (pred m) (pred n));",
  "▶ leqnat : Nat → Nat → Bool",
))

#bi[Finally, we construct a sorting function by inserting each element of the list, in turn, into a new list:][最后，我们依次把列表中的每个元素插入一个新列表，从而构造出排序函数：]

#code((
  "sort = λX. λleq:X→X→Bool. λl:List X.",
  "  l [List X]",
  "    (λhd:X. λrest:List X. insert [X] leq rest hd)",
  "    (nil [X]);",
  "▶ sort : ∀X. (X→X→Bool) → List X → List X",
))

#bi[To test that sort is working correctly, we construct an out-of-order list,][为了检验 sort 是否正确工作，我们构造一个乱序的列表，]

#code((
  "l = cons [Nat] 9",
  "      (cons [Nat] 2 (cons [Nat] 6 (cons [Nat] 4 (nil [Nat]))));",
))

#bi[sort it,][对它排序，]

#code((
  "l = sort [Nat] leqnat l;",
))

#bi[and read out the contents:][再读出其中的内容：]

#code((
  "nth =",
  "  λX. λdefault:X.",
  "    fix (λf:(List X)→Nat→X. λl:List X. λn:Nat.",
  "      if iszero n",
  "      then head [X] default l",
  "      else f (tail [X] l) (pred n));",
  "▶ nth : ∀X. X → List X → Nat → X",
  "nth [Nat] 0 l 0;",
  "▶ 2 : Nat",
  "nth [Nat] 0 l 1;",
  "▶ 4 : Nat",
  "nth [Nat] 0 l 2;",
  "▶ 6 : Nat",
  "nth [Nat] 0 l 3;",
  "▶ 9 : Nat",
  "nth [Nat] 0 l 4;",
  "▶ 0 : Nat",
))

#bi[The demonstration that a well-typed sorting algorithm could be implemented in System F was a tour de force by Reynolds (1985). His algorithm was a little different from the one presented here.][在 System F 中可以实现一个良类型的排序算法，这一演示是 Reynolds（1985）的一项惊人之作。他的算法与这里给出的算法略有不同。]

#thm("Solution", "解答", "23.5.1", "", "")

#bi[The structure of the proof is almost exactly the same as for 9.3.9 (see page 107). For the type application rule E-TappTabs, we need one additional substitution lemma, paralleling Lemma 9.3.8 (see page 106).][证明的结构与 9.3.9（见第 107 页）几乎完全相同。对类型应用规则 E-TappTabs，我们还需要一条额外的替换引理，与引理 9.3.8（见第 106 页）平行。]

#dsp(
  $ "If" quad Gamma, X, Delta tack t : T, quad "then" quad Gamma, [X |-> S] Delta tack [X |-> S] t : [X |-> S] T. $,
  [若 $Gamma, X, Delta tack t : T$，则 $Gamma, [X |-> S]Delta tack [X |-> S]t : [X |-> S]T$。],
)

#bi[The extra context $Delta$ here is needed to obtain a strong enough induction hypothesis; if it is omitted, the T-Abs case will fail.][这里多出来的类型上下文 $Delta$ 是为获得足够强的归纳假设所必需的；若省略它，T-Abs 情形就无法通过。]

#thm("Solution", "解答", "23.5.2", "", "")

#bi[Again, the structure of this proof is very similar to the proof of progress for $lambda_(arrow)$, Theorem 9.3.5.][同样，这个证明的结构与 $lambda_(arrow)$ 的可进性证明（定理 9.3.5）非常相似。]

#bi[The canonical forms lemma (9.3.4) is extended with one additional case][典范形式引理（9.3.4）需增加一个额外情形]

#dsp(
  $ "If" v "is a value of type" forall X. T_(12), "then" v = lambda X. t_(12). $,
  [若 $v$ 是类型为 $forall X. T_(12)$ 的值，则 $v = lambda X. t_(12)$。],
)

#bi[which is used in the type application case of the main proof.][该情形用在主证明的类型应用情形中。]

#thm("Solution", "解答", "23.6.3", "", "")

#bi[All of the parts are relatively straightforward inductive and/or calculational arguments, except the last, where a bit more insight is needed to see how to piece things together and obtain a contradiction.][除最后一部分外，其余各部分都是相对直接的归纳论证和/或计算论证；最后一部分需要多动一点脑筋，才能看清如何把各部分拼起来并导出矛盾。]

#bi[Pawel Urzyczyn suggested the structure of this argument.][Pawel Urzyczyn 提示了这个论证的结构。]

#bi[(1) Straightforward induction on $t$, using the inversion lemma for typing.][（1）对 $t$ 作直接的结构归纳，使用定型关系的反演引理。]

#bi[(2) We show, by induction on the number of outer type abstractions and applications, that][（2）我们对最外层类型抽象与类型应用的数目作归纳，证明]

#dsp(
  $ "If" t "has the form" lambda Y. (r [B]) "for some" Y, B, "and" r " (where" r "is not" \
    "necessarily exposed), and if" "erase"(t) = m "and" Gamma tack t : T, "then there" \
    "is some type" s "of the form" s = lambda X. (u [A]), "with" "erase"(s) = m "and" \
    Gamma tack s : T, "where furthermore" u "is exposed." $,
  [若 $t$ 具有形式 $lambda Y. (r [B])$，其中 $Y$、$B$、$r$ 为某三个对象（且 $r$ 未必是暴露的），并且 $"erase"(t) = m$、$Gamma tack t : T$，则存在某个形如 $s = lambda X. (u [A])$ 的类型 $s$，满足 $"erase"(s) = m$ 且 $Gamma tack s : T$，其中 $u$ 还是暴露的。],
)

#bi[In the base case, there are no outer type abstractions or applications—i.e., $r$ itself is exposed and we are finished.][在基情形中，没有最外层的类型抽象或类型应用——也就是说，$r$ 本身就是暴露的，证毕。]

#bi[In the induction case, the outer constructor of $r$ is either a type abstraction or a type application.][在归纳情形中，$r$ 的最外层构造子要么是类型抽象，要么是类型应用。]

#bi[If it is a type application, say $r_1 [R]$, we add $R$ to the sequence $B$ and apply the induction hypothesis.][若是类型应用，比如 $r_1 [R]$，我们把 $R$ 加到序列 $B$ 上，然后应用归纳假设。]

#bi[If it is a type abstraction, say $lambda Z. r_1$, then there are two subcases to consider:][若是类型抽象，比如 $lambda Z. r_1$，则有两个子情形需要考虑：]

#bi[(a) If the sequence of applications $B$ is empty, then we can add $Z$ to the sequence of abstractions $Y$ and apply the induction hypothesis.][（a）若应用序列 $B$ 为空，则可以把 $Z$ 加到抽象序列 $Y$ 上，并应用归纳假设。]

#bi[(b) If $B$ is nonempty, then we may write $t$ as][（b）若 $B$ 非空，则可以把 $t$ 写成]

#dm($ t = lambda Y. ((lambda Z. r_1) [B_0] [B']) $)

#bi[where $B = B_0 B'$.][其中 $B = B_0 B'$。]

#bi[But this term contains an R-Beta2 redex; reducing this redex leaves us with the term][但这个项含有一个 R-Beta2 可归约式；归约这个可归约式后得到项]

#dm($ t' = lambda Y. ([B_0, Z] r_1 [B']) $)

#bi[where $[B_0, Z]r_1$ contains strictly fewer outer type abstractions and applications than $r$.][其中 $[B_0, Z]r_1$ 所含的最外层类型抽象与类型应用严格少于 $r$。]

#bi[Furthermore, the subject reduction theorem tells us that $t'$ has the same type as $t$. The desired result now follows by applying the induction hypothesis.][此外，主语归约定理告诉我们 $t'$ 与 $t$ 具有相同的类型。于是应用归纳假设即得所需结论。]

#bi[(3) Immediate from the inversion lemma.][（3）由反演引理立得。]

#bi[(4) Straightforward calculation from parts (1), (3), and (2) [twice].][（4）由第（1）、（3）部分及第（2）部分［两次］直接计算可得。]

#bi[(5) Immediate from part (2) and the inversion lemma.][（5）由第（2）部分与反演引理立得。]

#bi[(6) By induction on the size of $T_1$.][（6）对 $T_1$ 的大小作归纳。]

#bi[In the base case, where $T_1$ is a variable, this variable must come from $X_1 X_2$, since otherwise we would have][在基情形中 $T_1$ 是一个变量，该变量必定来自 $X_1 X_2$，因为否则就会有]

#dm($ [X_1 X_2, A](forall Y. T_1) = forall Y. W = forall Z. (forall Y. W) -> ([X_1, B] T_2), $)

#bi[which cannot be the case (there are no arrows on the left and at least one on the right).][而这是不可能的（左边没有箭头，右边至少有一个箭头）。]

#bi[The other cases follow directly from the induction hypothesis.][其余情形直接由归纳假设可得。]

#bi[(7) Suppose, for a contradiction, that $omega$ is typable.][（7）反设 $omega$ 是可定型的，以导出矛盾。]

#bi[Then, by parts (1) and (3), there is some exposed term $o = s u$ where][那么由第（1）与第（3）部分，存在某个暴露项 $o = s u$，其中]

#dm($ "erase"(s) = lambda x. x x quad quad "erase"(u) = lambda y. y y $)

#dm($ Gamma tack s : U -> V quad quad Gamma tack u : U. $)

#bi[By part (2), there exist terms $s' = lambda R. (s_0 [E])$ and $u' = lambda V. (u_0 [F])$ with $s_0$ and $u_0$ exposed and][由第（2）部分，存在项 $s' = lambda R. (s_0 [E])$ 与 $u' = lambda V. (u_0 [F])$，其中 $s_0$ 与 $u_0$ 是暴露的，且]

#dm($ "erase"(s_0) = lambda x. x x quad quad "erase"(u_0) = lambda y. y y $)

#dm($ Gamma tack s' : U -> V quad quad Gamma tack u' : U. $)

#bi[Since $s'$ has an arrow type, $R$ must be empty.][由于 $s'$ 具有箭头类型，$R$ 必为空。]

#bi[Similarly, since $s_0$ and $u_0$ are exposed, they must both begin with abstractions, so $E$ and $F$ are also empty, and we have][类似地，由于 $s_0$ 与 $u_0$ 是暴露的，它们都必以抽象开头，因此 $E$ 与 $F$ 也为空，于是有]

#dm($ o' = s' u' = s_0 (lambda V. u_0) = (lambda x : T_x . w) (lambda V. lambda y : T_y . v), $)

#bi[where $"erase"(w) = x x$ and $"erase"(v) = y y$.][其中 $"erase"(w) = x x$，$"erase"(v) = y y$。]

#bi[By the inversion lemma, $U = T_x$ and][由反演引理，$U = T_x$，且]

#dm($ Gamma, x : T_x tack w : W quad quad Gamma, V, y : T_y tack v : P. $)

#bi[Applying part (4) to the first of these, either (a) $T_x = forall X. X_i$, or (b) $T_x = forall X_1 X_2. T_1 -> T_2$, and, for some $A$ and $B$,][对其中第一个应用第（4）部分，或者（a）$T_x = forall X. X_i$，或者（b）$T_x = forall X_1 X_2. T_1 -> T_2$，并且对某些 $A$ 与 $B$，]

#dm($ [X_1 X_2, A] T_1 = [X_1, B](forall Z. T_1 -> T_2). $)

#bi[By part (5), $T_x$ must have the second form, so, by part (6), the leftmost leaf of $T_1$ is $X_i in X_1 X_2$.][由第（5）部分，$T_x$ 必取第二种形式，于是由第（6）部分，$T_1$ 的最左叶子是 $X_i in X_1 X_2$。]

#bi[Now, applying part (4) to the typing $Gamma, V, y : T_y tack v : P$, we have either][现在，对定型 $Gamma, V, y : T_y tack v : P$ 应用第（4）部分，我们得到：或者]

#bi[(a) $T_y = forall Y. Y_i$, or (b) $T_y = forall Y_1 Y_2. S_1 -> S_2$, and, for some $C$ and $D$,][（a）$T_y = forall Y. Y_i$；或者（b）$T_y = forall Y_1 Y_2. S_1 -> S_2$，并且对某些 $C$ 与 $D$，]

#dm($ [Y_1 Y_2, C] S_1 = [Y_1, D](forall Z'. S_1 -> S_2). $)

#bi[In the former case, we have immediately that the leftmost leaf of $T_y$ is $Y_i in Y$.][在前一种情形中，立刻可知 $T_y$ 的最左叶子是 $Y_i in Y$。]

#bi[In the latter case, we can use (6) to see that that, again, the leftmost leaf of $T_y$ is $Y_i in Y_1 Y_2$.][在后一种情形中，用（6）可以看出，$T_y$ 的最左叶子同样是 $Y_i in Y_1 Y_2$。]

#bi[But, from the shape of $o'$ and the inversion lemma, we have][但是，由 $o'$ 的形状与反演引理，我们有]

#dm($ forall V. T_y -> V = T_x = forall X_1 X_2. T_1 -> T_2, $)

#bi[so, in particular, $T_y = T_1$. In other words, the leftmost leaf of $T_1$ is the same as that of $T_y$.][特别地，$T_y = T_1$。换言之，$T_1$ 的最左叶子与 $T_y$ 的最左叶子相同。]

#bi[In summary, then, we have $T_x = forall X_1 X_2. (forall Y. S) -> T_2$, with both $"leftmost-leaf"(S) = X_i in X_1 X_2$ and $"leftmost-leaf"(S) = Y_i in Y$.][总而言之，我们有 $T_x = forall X_1 X_2. (forall Y. S) -> T_2$，同时 $"leftmost-leaf"(S) = X_i in X_1 X_2$ 且 $"leftmost-leaf"(S) = Y_i in Y$。]

#bi[Since the variables $X_1 X_2$ and $Y$ are bound at different places, we have derived a contradiction: our original assumption that $omega$ is typable must be false.][由于变量 $X_1 X_2$ 与 $Y$ 在不同的位置被约束，我们便导出了矛盾：原先「$omega$ 可定型」的假设必定为假。]

#thm("Solution", "解答", "23.7.1", "", "")

#code((
  "let r = λX. ref (λx:X. x) in",
  "  (r[Nat] := (λx:Nat. succ x);",
  "   (!(r[Bool])) true);",
))

#thm("Solution", "解答", "24.1.1", "", "")

#bi[The package $p_6$ provides a constant $a$ and a function $f$, but the only operation permitted by the types of these components is applying $f$ to $a$ some number of times and then throwing away the result.][包 $p_6$ 提供了一个常量 $a$ 和一个函数 $f$，但这些分量的类型所允许的唯一操作，就是把 $f$ 施加到 $a$ 上若干次，然后把结果丢掉。]

#bi[The package $p_7$ allows us to use $f$ to create values of type $X$, but we can’t do anything with these values.][包 $p_7$ 允许我们用 $f$ 造出类型 $X$ 的值，但我们无法对这些值做任何事情。]

#bi[In $p_8$, both components can be used, but now there is nothing hidden—we might as well drop the existential packaging altogether.][在 $p_8$ 中，两个分量都可以使用，但现在没有任何东西被隐藏——我们不如干脆去掉存在包装。]

#thm("Solution", "解答", "24.2.1", "", "")

#code((
  "stackADT =",
  "  {*List Nat,",
  "   {new = nil [Nat],",
  "    push = λn:Nat. λs:List Nat. cons [Nat] n s,",
  "    top = λs:List Nat. head [Nat] s,",
  "    pop = λs:List Nat. tail [Nat] s,",
  "    isempty = isnil [Nat]}}",
  "  as {∃Stack, {new: Stack, push: Nat→Stack→Stack, top: Stack→Nat,",
  "               pop: Stack→Stack, isempty: Stack→Bool}};",
  "▶ stackADT : {∃Stack,",
  "  {new:Stack,push:Nat→Stack→Stack,top:Stack→Nat,",
  "   pop:Stack→Stack,isempty:Stack→Bool}}",
  "let {Stack,stack} = stackADT in",
  "  stack.top (stack.push 5 (stack.push 3 stack.new));",
  "▶ 5 : Nat",
))

#thm("Solution", "解答", "24.2.2", "", "")

#code((
  "counterADT =",
  "  {*Ref Nat,",
  "   {new = λ_:Unit. ref 1,",
  "    get = λr:Ref Nat. !r,",
  "    inc = λr:Ref Nat. r := succ(!r)}}",
  "  as {∃Counter,",
  "      {new: Unit→Counter, get: Counter→Nat, inc: Counter→Unit}};",
  "▶ counterADT : {∃Counter,",
  "  {new:Unit→Counter,get:Counter→Nat,",
  "   inc:Counter→Unit}}",
))

#thm("Solution", "解答", "24.2.3", "", "")

#code((
  "FlipFlop = {∃X, {state:X, methods: {read: X→Bool, toggle: X→X,",
  "                                    reset: X→X}}};",
  "f = {*Counter,",
  "     {state = zeroCounter,",
  "      methods = {read = λs:Counter. iseven (sendget s),",
  "                 toggle = λs:Counter. sendinc s,",
  "                 reset = λs:Counter. zeroCounter}}}",
  "    as FlipFlop;",
  "▶ f : FlipFlop",
))

#thm("Solution", "解答", "24.2.4", "", "")

#code((
  "c = {*Ref Nat,",
  "     {state = ref 5,",
  "      methods = {get = λx:Ref Nat. !x,",
  "                 inc = λx:Ref Nat. (x := succ(!x); x)}}}",
  "    as Counter;",
))

#thm("Solution", "解答", "24.2.5", "", "")

#bi[This type would allow us to implement set objects with union methods, but it would prevent us from using them.][这个类型会允许我们实现带有 union 方法的集合对象，却会使我们无法使用它们。]

#bi[To invoke the union method of such an object, we need to pass it two values of the very same representation type $X$.][要调用这样一个对象的 union 方法，我们需要传给它的两个值必须属于同一个表示类型 $X$。]

#bi[But these cannot come from two different set objects, since to obtain the two states we would need to open each object, and this would bind two distinct type variables; the state of the second set could not be passed to the union operation of the first.][但这两个值不可能来自两个不同的集合对象：因为要取得这两个状态，就必须分别打开每个对象，而这会约束两个不同的类型变量；第二个集合的状态无法传给第一个集合的 union 操作。]

#bi[(This is not just stubbornness on the part of the typechecker: it is easy to see that it would be unsound to pass the concrete representation of one set to the union operation of another, since the representation of the second set may in general be arbitrarily different from the first.)][（这并不只是类型检查器固执己见：很容易看出，把一个集合的具体表示传给另一个集合的 union 操作是不可靠的，因为第二个集合的表示一般可能与第一个任意不同。）]

#bi[So this version of the NatSet type only allows us to take the union of a set with itself!][所以这个版本的 NatSet 类型只允许我们取一个集合与自身的并！]

#thm("Solution", "解答", "24.3.2", "", "")

#bi[At a minimum, we need to show that the typing and computation rules of existentials are preserved by the translation—i.e., that if we write $[|dot|]$ for the function that performs all of these translations, then][至少，我们需要证明存在类型的定型规则与计算规则在这个翻译下保持不变——也就是说，若用 $[|dot|]$ 表示执行所有这些翻译的函数，则]

#dm($ [|Gamma tack t : T|] quad "implies" quad [|Gamma|] tack [|t|] : [|T|] quad "and" quad t ->^* t' quad "implies" quad [|t|] ->^* [|t'|]. $)

#bi[These properties are easy to check.][这些性质很容易验证。]

#bi[We might also hope to find that the converses are true—i.e., that an ill-typed term in the language with existentials is always mapped to an ill-typed term by the translation, and a stuck term to a stuck term; these properties, unfortunately, fail: for example, the translation maps the ill-typed (and stuck) term $({*"Nat", 0} upright("as") {exists X. X}) [ "Bool" ]$ to a well-typed (and not stuck) one.][我们也许还希望证明其逆命题成立——即带存在类型的语言中的非良类型项经翻译后总是映射为非良类型项，停滞项映射为停滞项；不幸的是，这些性质都不成立：例如，该翻译把非良类型（且停滞）的项 $({*"Nat", 0} upright("as") {exists X. X}) [ "Bool" ]$ 映射成一个良类型（且不停滞）的项。]

#thm("Solution", "解答", "24.3.3", "", "")

#bi[I am not aware of any place where this is written out. It seems that it should be possible, but that the transformation will not be local syntactic sugar—it will need to be applied to a whole program all at once.][我不知道有哪里把这一点写出来过。看起来这应当是可能的，但这个变换不会只是局部的语法糖——它需要一次性作用于整个程序。]

#thm("Solution", "解答", "25.2.1", "", "")

#bi[The $d$-place shift of a type $T$ above cutoff $c$, written $arrow.t^d_c (T)$, is defined as follows:][类型 $T$ 在截断值 $c$ 之上的 $d$ 位移位，记作 $arrow.t^d_c (T)$，定义如下：]

#block(width: 100%, above: 0.7em, below: 0.7em)[
  #table(
    columns: (auto, auto, auto),
    align: (left, left, left),
    column-gutter: 1.2em,
    stroke: none,
    inset: (y: 1.4pt),
    [$arrow.t^d_c (k)$], [$= k$], [$"if" k < c$],
    [], [$= k + d$], [$"if" k >= c$],
    [$arrow.t^d_c (T_1 -> T_2)$], [$= arrow.t^d_c (T_1) -> arrow.t^d_c (T_2)$], [],
    [$arrow.t^d_c (forall. T_1)$], [$= forall. arrow.t^d_(c+1) (T_1)$], [],
    [$arrow.t^d_c ({exists, T_1})$], [$= {exists, arrow.t^d_(c+1) (T_1)}$], [],
  )
]

#bi[Write $arrow.t^d_0 (T)$ for the $d$-place shift of all the variables in a type $T$, i.e., $arrow.t^d (T)$.][把类型 $T$ 中所有变量的 $d$ 位移位记作 $arrow.t^d_0 (T)$，即 $arrow.t^d (T)$。]

#thm("Solution", "解答", "25.4.1", "", "")

#bi[It makes space for the type variable $X$.][它为类型变量 $X$ 腾出位置。]

#bi[The result of substituting $v_(12)$ into $t_2$ is supposed to be well-scoped in a context of the form $Gamma, X$, whereas the original $v_(12)$ is defined relative to just $Gamma$.][把 $v_(12)$ 替换进 $t_2$ 所得的结果，应当在一个形如 $Gamma, X$ 的类型上下文中是作用域良好的，而原来的 $v_(12)$ 只是相对于 $Gamma$ 定义的。]

#thm("Solution", "解答", "26.2.3", "", "")

#bi[One place where the full $F_(<:)$ rule is required is in the object encoding of Abadi, Cardelli, and Viswanathan (1996), also described in Abadi and Cardelli (1996).][需要完整 $F_(<:)$ 规则的地方之一，是 Abadi、Cardelli 与 Viswanathan（1996）的对象编码，Abadi 与 Cardelli（1996）也描述了它。]

#thm("Solution", "解答", "26.3.4", "", "")

#code((
  "spluszz = λn:SZero. λm:SZero.",
  "  λX. λS<:X. λZ<:X. λs:X→S. λz:Z.",
  "  n [X] [S] [Z] s (m [X] [S] [Z] s z);",
  "spluspn = λn:SPos. λm:SNat.",
  "  λX. λS<:X. λZ<:X. λs:X→S. λz:Z.",
  "  n [X] [S] [X] s (m [X] [S] [Z] s z);",
  "▶ spluspn : SPos → SNat → SPos",
))

#thm("Solution", "解答", "26.3.5", "", "")

#code((
  "SBool  = ∀X. ∀T<:X. ∀F<:X. T→F→X;",
  "STrue  = ∀X. ∀T<:X. ∀F<:X. T→F→T;",
  "SFalse = ∀X. ∀T<:X. ∀F<:X. T→F→F;",
  "tru = λX. λT<:X. λF<:X. λt:T. λf:F. t;",
  "▶ tru : STrue",
  "fls = λX. λT<:X. λF<:X. λt:T. λf:F. f;",
  "▶ fls : SFalse",
  "notft = λb:SFalse. λX. λT<:X. λF<:X. λt:T. λf:F. b[X][F][T] f t;",
  "▶ notft : SFalse → STrue",
  "nottf = λb:STrue. λX. λT<:X. λF<:X. λt:T. λf:F. b[X][F][T] f t;",
  "▶ nottf : STrue → SFalse",
))

#thm("Solution", "解答", "26.4.3", "", "")

#bi[In the abstraction and type abstraction cases in parts (1) and (2), and the quantifier case in (3) and (4).][在第（1）与（2）部分的抽象情形与类型抽象情形，以及第（3）与（4）部分的量词情形中用到。]

#thm("Solution", "解答", "26.4.5", "", "")

#bi[Part (1) proceeds induction on subtyping derivations.][第（1）部分对子类型化推导作归纳。]

#bi[All of the cases are either immediate (S-Refl, S-Top) or straightforward applications of the induction hypothesis (S-Trans, S-Arrow, S-All) except S-TVar, which is more interesting.][除 S-TVar 更有意思之外，所有情形要么是直接的（S-Refl、S-Top），要么是归纳假设的直接应用（S-Trans、S-Arrow、S-All）。]

#bi[Suppose the final rule of the derivation of $Gamma, X <: Q, Delta tack S <: T$ is an instance of S-TVar, i.e., $S$ is some variable $Y$ and $T$ is the upper bound of $Y$ in the context.][设 $Gamma, X <: Q, Delta tack S <: T$ 的推导的最后一条规则是 S-TVar 的一个实例，即 $S$ 是某个变量 $Y$，而 $T$ 是 $Y$ 在该上下文中的上界。]

#bi[There are two possibilities to consider. If $X$ and $Y$ are different variables, then the assumption $Y <: T$ can also be found in the context $Gamma, X <: P, Delta$, and the result is immediate.][有两种可能。若 $X$ 与 $Y$ 是不同的变量，那么假设 $Y <: T$ 在上下文 $Gamma, X <: P, Delta$ 中同样存在，结论立得。]

#bi[On the other hand, if $X = Y$, then $T = Q$; to complete the argument, we need to show that $Gamma, X <: P, Delta tack X <: Q$.][另一方面，若 $X = Y$，则 $T = Q$；为完成论证，我们需要证明 $Gamma, X <: P, Delta tack X <: Q$。]

#bi[We have by S-TVar that $Gamma, X <: P, Delta tack X <: P$. Moreover, by assumption, $Gamma tack P <: Q$, so by weakening (Lemma 26.4.2), $Gamma, X <: P, Delta tack P <: Q$. Pasting these two new derivations together with S-Trans yields the desired result.][由 S-TVar 有 $Gamma, X <: P, Delta tack X <: P$。此外，按假设 $Gamma tack P <: Q$，于是由弱化（引理 26.4.2），$Gamma, X <: P, Delta tack P <: Q$。把这两个新推导用 S-Trans 粘接起来，即得所需结论。]

#bi[Part (2) is a routine induction on typing derivations, using part (1) for the subtyping premise of the type application case.][第（2）部分是对定型推导的常规归纳，其中类型应用情形的子类型前提用第（1）部分处理。]

#thm("Solution", "解答", "26.4.11", "", "")

#bi[All the proofs are by straightforward induction on subtyping derivations. We show just the first, proceeding by case analysis on the final rule in the derivation.][所有证明都通过对子类型化推导作直接归纳得到。这里只给出第一个，按推导中最后一条规则作情形分析。]

#bi[The cases for S-Refl and S-Top are immediate. S-TVar cannot happen (the left-hand side of the conclusion of S-TVar can only be a variable, not an arrow); similarly, S-All cannot happen.][S-Refl 与 S-Top 的情形立得。S-TVar 不可能出现（S-TVar 结论的左边只能是变量，而不可能是箭头）；类似地，S-All 也不可能出现。]

#bi[If the final rule is an instance of S-Arrow, the subderivations are the desired results.][若最后一条规则是 S-Arrow 的实例，各子推导即为所需结论。]

#bi[Finally, suppose the last rule is an instance of S-Trans—i.e., we have $Gamma tack S_1 -> S_2 <: U$ and $Gamma tack U <: T$ for some $U$.][最后，设最后一条规则是 S-Trans 的实例——即对某个 $U$，有 $Gamma tack S_1 -> S_2 <: U$ 且 $Gamma tack U <: T$。]

#bi[By the induction hypothesis, either $U$ is Top (in which case $T$ is also Top by part (4) of the exercise and we are done) or else $U$ has the form $U_1 -> U_2$ with $Gamma tack U_1 <: S_1$ and $Gamma tack S_2 <: U_2$.][由归纳假设，或者 $U$ 是 Top（此时由练习的第（4）部分，$T$ 也是 Top，证毕），或者 $U$ 具有形式 $U_1 -> U_2$，且 $Gamma tack U_1 <: S_1$、$Gamma tack S_2 <: U_2$。]

#bi[In the latter case, we apply the induction hypothesis again to the second subderivation of the original S-Trans to learn that either $T = "Top"$ (and we are done) or else $T$ has the form $T_1 -> T_2$ with $Gamma tack T_1 <: U_1$ and $Gamma tack U_2 <: T_2$.][在后一种情形中，我们对原 S-Trans 的第二个子推导再次应用归纳假设，得知：或者 $T = "Top"$（证毕），或者 $T$ 具有形式 $T_1 -> T_2$，且 $Gamma tack T_1 <: U_1$、$Gamma tack U_2 <: T_2$。]

#bi[Two uses of transitivity tell us that $Gamma tack T_1 <: S_1$ and $Gamma tack S_2 <: T_2$, from which the desired result follows by S-Arrow.][两次使用传递性可得 $Gamma tack T_1 <: S_1$ 与 $Gamma tack S_2 <: T_2$，由此按 S-Arrow 即得所需结论。]

#thm("Solution", "解答", "26.5.1", "", "")

#rule-box(
  label: "S-Some",
  premises: (($Gamma tack S_1 <: T_1$, $Gamma, X <: S_1 tack S_2 <: T_2$),),
  conclusion: ($Gamma tack {exists X <: S_1, S_2} <: {exists X <: T_1, T_2}$,),
)

#thm("Solution", "解答", "26.5.2", "", "")

#bi[Without subtyping, there are just four:][没有子类型化时，只有四种：]

#code((
  "{*Nat, {a=5,b=7}} as {∃X, {a:Nat,b:Nat}};",
  "{*Nat, {a=5,b=7}} as {∃X, {a:X,b:Nat}};",
  "{*Nat, {a=5,b=7}} as {∃X, {a:Nat,b:X}};",
  "{*Nat, {a=5,b=7}} as {∃X, {a:X,b:X}};",
))

#bi[With subtyping and bounded quantification, there are quite a few more—for example:][有了子类型化与有界量化之后，就要多出不少——例如：]

#code((
  "{*Nat, {a=5,b=7}} as {∃X, {a:Nat}};",
  "{*Nat, {a=5,b=7}} as {∃X, {b:X}};",
  "{*Nat, {a=5,b=7}} as {∃X, {a:Top,b:X}};",
  "{*Nat, {a=5,b=7}} as {∃X, Top};",
  "{*Nat, {a=5,b=7}} as {∃X<:Nat, {a:X,b:X}};",
  "{*Nat, {a=5,b=7}} as {∃X<:Nat, {a:Top,b:X}};",
))

#thm("Solution", "解答", "26.5.3", "", "")

#bi[One way to accomplish this is to nest the reset counter ADT inside of the counter ADT:][实现这一点的一种做法，是把重置计数器 ADT 嵌套在计数器 ADT 内部：]

#code((
  "counterADT =",
  "  {*Nat,",
  "   {new = 1, get = λi:Nat. i, inc = λi:Nat. succ(i),",
  "    rcADT =",
  "      {*Nat,",
  "       {new = 1, get = λi:Nat. i, inc = λi:Nat. succ(i),",
  "        reset = λi:Nat. 1}}",
  "      as {∃ResetCounter<:Nat,",
  "          {new: ResetCounter, get: ResetCounter→Nat,",
  "           inc: ResetCounter→ResetCounter,",
  "           reset: ResetCounter→ResetCounter}} }}",
  "  as {∃Counter,",
  "      {new: Counter, get: Counter→Nat, inc: Counter→Counter,",
  "       rcADT:",
  "       {∃ResetCounter<:Counter,",
  "        {new: ResetCounter, get: ResetCounter→Nat,",
  "         inc: ResetCounter→ResetCounter,",
  "         reset: ResetCounter→ResetCounter}}}};",
  "▶ counterADT : {∃Counter,",
  "  {new:Counter,get:Counter→Nat,inc:Counter→Counter,",
  "   rcADT:{∃ResetCounter<:Counter,",
  "    {new:ResetCounter,get:ResetCounter→Nat,",
  "     inc:ResetCounter→ResetCounter,",
  "     reset:ResetCounter→ResetCounter}}}}",
))

#bi[When these packages are opened, the result is that the context in which the remainder of the program is checked will contain type variable bindings of the form Counter<:Top, counter:{...}, ResetCounter<:Counter, resetCounter:{...}:][当这些包被打开时，结果是：检查程序其余部分所用的类型上下文将含有形如 Counter<:Top、counter:{...}、ResetCounter<:Counter、resetCounter:{...} 的类型变量绑定：]

#code((
  "let {Counter,counter} = counterADT in",
  "let {ResetCounter,resetCounter} = counter.rcADT in",
  "counter.get",
  "  (counter.inc",
  "    (resetCounter.reset (resetCounter.inc resetCounter.new)));",
  "▶ 2 : Nat",
))

#thm("Solution", "解答", "26.5.4", "", "")

#bi[All we need to do is to add bounds in the obvious places to the encoding from §24.3.][我们只需在 §24.3 的编码中那些显然的位置加上界即可。]

#bi[At the level of types, we get:][在类型层面，我们得到：]

#dm($ {exists X <: S, T} = forall Y. (forall X <: S. T -> Y) -> Y. $)

#bi[The changes at the level of terms follow directly from this.][项层面的改动直接由此而来。]

#thm("Solution", "解答", "27.1", "", "")

#bi[Here is one way:][下面是一种做法：]

#code((
  "setCounterClass =",
  "  λM<:SetCounter. λR<:CounterRep.",
  "  λself: Ref(R→M).",
  "  λr: R.",
  "  {get = λ_:Unit. !(r.x),",
  "   set = λi:Nat. r.x:=i,",
  "   inc = λ_:Unit. (!self r).set (succ((!self r).get unit))};",
  "▶ setCounterClass : ∀M<:SetCounter.",
  "  ∀R<:CounterRep.",
  "  (Ref (R→M)) → R → SetCounter",
  "instrCounterClass =",
  "  λM<:InstrCounter.",
  "  λR<:InstrCounterRep.",
  "  λself: Ref(R→M).",
  "  λr: R.",
  "  let super = setCounterClass [M] [R] self in",
  "  {get = (super r).get,",
  "   set = λi:Nat. (r.a:=succ(!(r.a)); (super r).set i),",
  "   inc = (super r).inc,",
  "   accesses = λ_:Unit. !(r.a)};",
  "▶ instrCounterClass : ∀M<:InstrCounter.",
  "  ∀R<:InstrCounterRep.",
  "  (Ref (R→M)) → R → InstrCounter",
  "newInstrCounter =",
  "  let m = ref (λr:InstrCounterRep. error as InstrCounter) in",
  "  let m' =",
  "    instrCounterClass [InstrCounter] [InstrCounterRep] m in",
  "  (m := m';",
  "   λ_:Unit. let r = {x=ref 1, a=ref 0} in m' r);",
  "▶ newInstrCounter : Unit → InstrCounter",
))

#thm("Solution", "解答", "28.2.3", "", "")

#bi[In the T-TAbs case, we add a trivial use of S-Refl to supply the extra premise for S-All.][在 T-TAbs 情形中，我们补上一个 S-Refl 的平凡用法，为 S-All 提供那个额外前提。]

#bi[In the T-TApp case, the subtype inversion lemma (for full $F_(<:)$) tells us that $N_1 = forall X <: N_(11). N_(12)$, with $Gamma tack T_(11) <: N_(11)$ and $Gamma, X <: T_(11) tack N_(12) <: T_(12)$.][在 T-TApp 情形中，子类型反演引理（对完整 $F_(<:)$）告诉我们 $N_1 = forall X <: N_(11). N_(12)$，且 $Gamma tack T_(11) <: N_(11)$、$Gamma, X <: T_(11) tack N_(12) <: T_(12)$。]

#bi[Using transitivity, we see that $Gamma tack T_2 <: T_(11)$, which justifies using TA-TApp to obtain $Gamma tack t [T_1] : [X, T_2] N_(12)$.][用传递性可知 $Gamma tack T_2 <: T_(11)$，这正当我们使用 TA-TApp 得到 $Gamma tack t [T_1] : [X, T_2] N_(12)$。]

#bi[We finish, as before, using the preservation of subtyping under substitution (Lemma 26.4.8) to obtain][与前面一样，我们用替换下子类型化的保持性（引理 26.4.8）来完成，得到]

#dm($ Gamma tack [X, T_2] N_(12) <: [X, T_2] T_(12) = T. $)

#thm("Solution", "解答", "28.5.1", "", "")

#bi[Theorem 28.3.5 (in particular, the case for S-All) fails for full $F_(<:)$.][定理 28.3.5（特别是其中 S-All 的情形）对完整 $F_(<:)$ 不成立。]

#thm("Solution", "解答", "28.5.6", "", "")

#bi[Note, first, that bounded and unbounded quantifiers should not be allowed to mix: there should be a subtyping rule for comparing two bounded quantifiers and another for two unbounded quantifiers, but no rule for comparing a bounded to an unbounded quantifier.][首先要注意，不应当允许有界量词与无界量词混用：应当有一条比较两个有界量词的子类型规则，另有一条比较两个无界量词的规则，但不应有把有界量词与无界量词相比较的规则。]

#bi[Otherwise we’d be right back where we started!][否则我们就又回到起点了！]

#bi[For parts (1) and (2), see Katiyar and Sankar (1992) for details.][第（1）与（2）部分的细节参见 Katiyar 与 Sankar（1992）。]

#bi[For part (3), the answer is no: adding record types with width subtyping to the restricted system makes it undecidable again.][对第（3）部分，答案是否定的：在受限系统中加入带宽度子类型化的记录类型，又会使其不可判定。]

#bi[The problem is that the empty record type is a kind of maximal type (among record types), and it can be used to cause divergence in the subtype checker using a modified version of Ghelli’s example.][问题在于：空记录类型是（记录类型中的）一种极大类型，用一个改造过的 Ghelli 例子，就可以用它使子类型检查器发散。]

#bi[If $T = forall X <: {}. not {a : forall Y <: X. not Y}$, then the input $X_0 <: {a : T} tack X_0 <: {a : forall X_1 <: X_0. not X_1}$ will cause the subtype checker to diverge.][若 $T = forall X <: {}. not {a : forall Y <: X. not Y}$，则输入 $X_0 <: {a : T} tack X_0 <: {a : forall X_1 <: X_0. not X_1}$ 会使子类型检查器发散。]

#bi[Martin Hofmann helped me work out this example. The same observation was made by Katiyar and Sankar (1992).][Martin Hofmann 帮助我弄出了这个例子。Katiyar 与 Sankar（1992）也作出了同样的观察。]

#thm("Solution", "解答", "28.6.3", "", "")

#bi[1. I count 9 common subtypes:][1. 我数出 9 个公共子类型：]

#block(width: 100%, above: 0.7em, below: 0.7em, inset: (left: 2em))[
  #table(
    columns: (auto, auto, auto),
    align: (left, left, left),
    column-gutter: 1.8em,
    row-gutter: 3pt,
    stroke: none,
    [$forall X <: Y' -> Z. Y -> Z'$], [$forall X <: Y' -> Z. "Top" -> Z'$], [$forall X <: Y' -> Z. X$],
    [$forall X <: Y' -> "Top". Y -> Z'$], [$forall X <: Y' -> "Top". "Top" -> Z'$], [$forall X <: Y' -> "Top". X$],
    [$forall X <: "Top". Y -> Z'$], [$forall X <: "Top". "Top" -> Z'$], [$forall X <: "Top". X$],
  )
]

#bi[2. Both $forall X <: Y' -> Z. Y -> Z'$ and $forall X <: Y' -> Z. X$ are lower bounds for $S$ and $T$, but these two types have no common supertype that is also a subtype of $S$ and $T$.][2. $forall X <: Y' -> Z. Y -> Z'$ 与 $forall X <: Y' -> Z. X$ 都是 $S$ 与 $T$ 的下界，但这两个类型没有任何公共上界同时也是 $S$ 与 $T$ 的子类型。]

#bi[3. Consider $S -> "Top"$ and $T -> "Top"$. (Or $forall X <: Y' -> Z. Y -> Z'$ and $forall X <: Y' -> Z. X$.)][3. 考虑 $S -> "Top"$ 与 $T -> "Top"$。（或者 $forall X <: Y' -> Z. Y -> Z'$ 与 $forall X <: Y' -> Z. X$。）]

#thm("Solution", "解答", "28.7.1", "", "")

#bi[The functions $R_(X,Gamma)$ and $L_(X,Gamma)$, mapping types to their least $X$-free supertype and their largest $X$-free subtype, respectively, are defined in Figure A-2.][函数 $R_(X,Gamma)$ 与 $L_(X,Gamma)$ 分别把类型映射到其最小的无 $X$ 超类型与最大的无 $X$ 子类型，它们的定义见图 A-2。]

#bi[(To avoid clutter, we elide the subscripts $X$ and $Gamma$.)][（为避免杂乱，我们省略下标 $X$ 与 $Gamma$。）]

#bi[The two definitions have different side-conditions, since, whenever $L$ appears, we have to check whether it is defined (written $L(T) != "fail"$), while $R$ is always defined, thanks to the presence of the Top type.][这两个定义有不同的边条件：每当 $L$ 出现时，我们都必须检查它是否有定义（记作 $L(T) != "fail"$），而由于 Top 类型的存在，$R$ 总是有定义的。]

#bi[The correctness of these definitions is proved in Ghelli and Pierce (1998).][这些定义的正确性在 Ghelli 与 Pierce（1998）中得到证明。]

#fig("assets/fig/fig_p582_0.png", [Figure A-2: Minimal X-free supertype and maximal X-free subtype of a given type], [图 A-2：给定类型的最小无 X 超类型与最大无 X 子类型], 100)

#thm("Solution", "解答", "28.7.2", "", "")

#bi[One easy way to show the undecidability of full bounded existentials (due to Ghelli and Pierce, 1998) is to give a translation $[|dot|]$ from subtyping problems in full $F_(<:)$ into subtyping problems in the system with only existentials such that $Gamma tack S <: T$ is provable in $F_(<:)$ iff $[|Gamma tack S <: T|]$ is provable in the system with existentials.][证明完整有界存在类型不可判定（归功于 Ghelli 与 Pierce，1998）的一个简便办法，是给出一个从完整 $F_(<:)$ 的子类型问题到仅有存在类型的系统中的子类型问题的翻译 $[|dot|]$，使得 $Gamma tack S <: T$ 在 $F_(<:)$ 中可证当且仅当 $[|Gamma tack S <: T|]$ 在带存在类型的系统中可证。]

#bi[This encoding can be defined on types by][这个编码在类型上可定义如下：]

#dm($
  [|X|] &= X quad quad quad quad [|"Top"|] = "Top" \
  [|forall X <: T_1. T_2|] &= not {exists X <: T_1, not [|T_2|]} \
  [|T_1 -> T_2|] &= [|T_1|] -> [|T_2|] \
  &"where" quad not S = forall X <: S. X.
$)

#bi[We extend it to contexts by $[|X_1 <: T_1, ..., X_n <: T_n|] = X_1 <: [|T_1|], ..., X_n <: [|T_n|]$, and to subtyping statements by $[|Gamma tack S <: T|] = [|Gamma|] tack [|S|] <: [|T|]$.][我们把它推广到类型上下文：$[|X_1 <: T_1, ..., X_n <: T_n|] = X_1 <: [|T_1|], ..., X_n <: [|T_n|]$；并推广到子类型陈述：$[|Gamma tack S <: T|] = [|Gamma|] tack [|S|] <: [|T|]$。]

#thm("Solution", "解答", "29.1.1", "", "")

#bi[$forall X. X -> X$ is a proper type, with elements like $lambda X. lambda x : X. x$.][$forall X. X -> X$ 是一个真类型，其元素如 $lambda X. lambda x : X. x$。]

#bi[These terms are polymorphic functions that, when instantiated with a type $T$, yield a function from $T$ to $T$.][这些项是多态函数，当用类型 $T$ 实例化时，得到从 $T$ 到 $T$ 的函数。]

#bi[By contrast, $lambda X. X -> X$ is a type operator—a function that, when applied to a type $T$, yields the proper type $T -> T$ of functions from $T$ to $T$.][相比之下，$lambda X. X -> X$ 是一个类型算子——一个函数，当应用到类型 $T$ 上时，得到由从 $T$ 到 $T$ 的函数构成的真类型 $T -> T$。]

#bi[In other words, $forall X. X -> X$ is a type whose elements are term-level functions from types to terms; instantiating one of these (by applying it to a type, written $t [T]$) yields an element of the arrow type $T -> T$.][换言之，$forall X. X -> X$ 是一个类型，其元素是项层面的、从类型到项的函数；把其中一个实例化（即把它应用到某个类型上，记作 $t [T]$），就得到箭头类型 $T -> T$ 的一个元素。]

#bi[On the other hand, $lambda X. X -> X$ is itself a function (from types to types); instantiating it with a type $T$ (written $(lambda X. X -> X) T$) yields the type $T -> T$ itself, not one of its elements.][另一方面，$lambda X. X -> X$ 本身就是一个（从类型到类型的）函数；用类型 $T$ 实例化它（记作 $(lambda X. X -> X) T$），得到的是类型 $T -> T$ 本身，而不是它的某个元素。]

#bi[For example, if fn has type $forall X. X -> X$ and $"Op" = lambda X. X -> X$, then $"fn" [T] : T -> T = "Op" T$.][例如，若 fn 具有类型 $forall X. X -> X$，且 $"Op" = lambda X. X -> X$，则 $"fn" [T] : T -> T = "Op" T$。]

#thm("Solution", "解答", "29.1.2", "", "")

#bi[$"Nat" -> "Nat"$ is a (proper) type of functions, not a function at the level of types.][$"Nat" -> "Nat"$ 是函数的（真）类型，而不是类型层面的函数。]

#thm("Solution", "解答", "30.3", "", "")

#bi[Lemma 30.3.1 is used in the T-Abs, T-TApp, and T-Eq cases. Lemma 30.3.2 is used in the T-Var case.][引理 30.3.1 用在 T-Abs、T-TApp 与 T-Eq 情形中。引理 30.3.2 用在 T-Var 情形中。]

#thm("Solution", "解答", "30.3.8", "", "")

#bi[By induction on the total sizes of the given derivations, with a case analysis on the final rules of both.][对给定推导的总大小作归纳，并对两者的最后一条规则作情形分析。]

#bi[If either derivation ends with QR-Refl, then the other derivation is the desired result.][若任一推导以 QR-Refl 结尾，则另一个推导即为所需结论。]

#bi[If either derivation ends with QR-Abs, QR-Arrow, or QR-All, then by the form of the rules, both derivations must end with the same rule, and the result follows by straightforward use of the induction hypothesis.][若任一推导以 QR-Abs、QR-Arrow 或 QR-All 结尾，则由规则的形状，两个推导必以同一条规则结尾，结果可由归纳假设直接得到。]

#bi[If both derivations end with QR-App, then the result again follows by straightforward use of the induction hypothesis.][若两个推导都以 QR-App 结尾，结果同样可由归纳假设直接得到。]

#bi[The remaining cases are more interesting.][剩下的情形更有意思。]

#bi[If both derivations end with QR-AppAbs, then we have][若两个推导都以 QR-AppAbs 结尾，则我们有]

#dm($ S = (lambda X :: K_(11). S_(12)) S_2 quad quad T = [X, T_2] T_(12) quad quad U = [X, U_2] U_(12), $)

#bi[with $S_(12) arrow.r.triple T_(12)$, $S_2 arrow.r.triple T_2$, $S_(12) arrow.r.triple U_(12)$, $S_2 arrow.r.triple U_2$.][其中 $S_(12) arrow.r.triple T_(12)$、$S_2 arrow.r.triple T_2$、$S_(12) arrow.r.triple U_(12)$、$S_2 arrow.r.triple U_2$。]

#bi[By the induction hypothesis, there are $V_(12)$ and $V_2$ such that $T_(12) arrow.r.triple V_(12)$, $T_2 arrow.r.triple V_2$, $U_(12) arrow.r.triple V_(12)$, $U_2 arrow.r.triple V_2$.][由归纳假设，存在 $V_(12)$ 与 $V_2$，使得 $T_(12) arrow.r.triple V_(12)$、$T_2 arrow.r.triple V_2$、$U_(12) arrow.r.triple V_(12)$、$U_2 arrow.r.triple V_2$。]

#bi[Applying Lemma 30.3.7 twice, we obtain $[X, T_2]T_(12) arrow.r.triple [X, V_2]V_(12)$ and $[X, U_2]U_(12) arrow.r.triple [X, V_2]V_(12)$—that is, $T arrow.r.triple V$ and $U arrow.r.triple V$.][两次应用引理 30.3.7，得到 $[X, T_2]T_(12) arrow.r.triple [X, V_2]V_(12)$ 与 $[X, U_2]U_(12) arrow.r.triple [X, V_2]V_(12)$——也就是说，$T arrow.r.triple V$ 且 $U arrow.r.triple V$。]

#bi[Finally, suppose one derivation (say, the first one) ends with QR-App and the other with QR-AppAbs.][最后，设一个推导（比如第一个）以 QR-App 结尾，另一个以 QR-AppAbs 结尾。]

#bi[In this case, we have][此时我们有]

#dm($ S = (lambda X :: K_(11). S_(12)) S_2 quad quad T = (lambda X :: K_(11). T'_(12)) T'_2 quad quad U = [X, U_2] U_(12), $)

#bi[where again $S_(12) arrow.r.triple T_(12)$, $S_2 arrow.r.triple T_2$, $S_(12) arrow.r.triple U_(12)$, and $S_2 arrow.r.triple U_2$.][其中同样有 $S_(12) arrow.r.triple T_(12)$、$S_2 arrow.r.triple T_2$、$S_(12) arrow.r.triple U_(12)$ 与 $S_2 arrow.r.triple U_2$。]

#bi[Again, by the induction hypothesis, there are $V_(12)$ and $V_2$ such that $T_(12) arrow.r.triple V_(12)$, $T_2 arrow.r.triple V_2$, $U_(12) arrow.r.triple V_(12)$, and $U_2 arrow.r.triple V_2$.][同样由归纳假设，存在 $V_(12)$ 与 $V_2$，使得 $T_(12) arrow.r.triple V_(12)$、$T_2 arrow.r.triple V_2$、$U_(12) arrow.r.triple V_(12)$、$U_2 arrow.r.triple V_2$。]

#bi[Applying rule QR-AppAbs to the first and second of these and Lemma 30.3.7 to the third and fourth gives us $T arrow.r.triple V$ and $U arrow.r.triple V$.][对其中第一与第二个应用规则 QR-AppAbs，对第三与第四个应用引理 30.3.7，便得到 $T arrow.r.triple V$ 与 $U arrow.r.triple V$。]

#thm("Solution", "解答", "30.3.10", "", "")

#bi[We first observe that we can reorganize any derivation of $S arrow.l.r.double^* T$ so that neither symmetry nor transitivity is used in a subderivation of an instance of the symmetry rule—that is, we can get from $S$ to $T$ by a sequence of steps pasted together with QR-Trans, where each step consists of a single-step reduction optionally followed by a single instance of symmetry.][我们首先观察到，可以重新组织 $S arrow.l.r.double^* T$ 的任何推导，使得在对称规则某个实例的子推导中既不使用对称也不使用传递性——也就是说，我们可以用一系列步骤经 QR-Trans 粘接起来，从 $S$ 走到 $T$，其中每一步由一次单步归约、后面可选地跟一个对称规则的实例组成。]

#bi[This sequence can be visualized as follows.][这个序列可以图示如下。]

#code((
  "                     · ──▶ · ──▶ T",
  "                   ╱",
  "         · ──▶ · ──▶ ·",
  "       ╱",
  "S ──▶ · ──▶ ·",
))

#bi[(arrows pointing from right to left are reductions ending with symmetry, while left to right arrows are un-symmetrized reductions).][（从右指向左的箭头是以对称结尾的归约，而从左指向右的箭头是未加对称的归约。）]

#bi[We now use Lemma 30.3.8 repeatedly to add small diamonds to the bottom of this picture until we reach a common reduct of $S$ and $T$.][现在我们反复使用引理 30.3.8，在这幅图的底部不断补入小菱形，直到到达 $S$ 与 $T$ 的一个公共归约结果。]

#code((
  "                     · ──▶ · ──▶ T",
  "                   ╱       ╱",
  "         · ──▶ · ──▶ · ──▶ ·",
  "       ╱       ╱       ╱",
  "S ──▶ · ──▶ · ──▶ · ──▶ ·",
  "       ╲   ╱   ╲   ╱",
  "         ·       ·",
))

#bi[The same argument can also be presented in a standard inductive form, without appealing to pictures, but this will probably just make it harder to understand without making it any more convincing.][同一个论证也可以用标准的归纳形式给出，而不借助图形，但这大概只会让它更难理解，却不会让它更有说服力。]

#thm("Solution", "解答", "30.3.17", "", "")

#bi[If we add the first weird rule, the progress property will fail; preservation, though, is fine.][若加入第一条古怪的规则，可进性会失效；不过维型性仍然成立。]

#bi[If we add the second rule, both progress and preservation will fail.][若加入第二条规则，可进性与维型性都会失效。]

#thm("Solution", "解答", "30.3.20", "", "")

#bi[Compare your solution with the sources for the fomega checker.][把你的解答与 fomega 检查器的源码作比较。]

#thm("Solution", "解答", "30.5.1", "", "")

#bi[Instead of the type family $"FloatList" n$, we now have the parametric type family $"List" T n$, with the following operations:][现在，我们不再使用类型族 $"FloatList" n$，而是使用参数化类型族 $"List" T n$，其操作如下：]

#code((
  "nil  : ∀X. FloatList X 0",
  "cons : ∀X. Πn:Nat. X → FloatList X (succ n)",
  "hd   : ∀X. Πn:Nat. List X (succ n) → X",
  "tl   : ∀X. Πn:Nat. List X (succ n) → List X n",
))

#thm("Solution", "解答", "31.2.1", "", "")

#block(width: 100%, above: 0.7em, below: 0.7em)[
  #table(
    columns: (auto, auto),
    align: (left, left),
    column-gutter: 14pt,
    stroke: none,
    inset: (y: 1.6pt),
    $Gamma tack A <: "Id" B$, [Yes],
    $Gamma tack "Id" A <: B$, [Yes],
    $Gamma tack lambda X. X <: lambda X. "Top"$, [Yes],
    $Gamma tack lambda X. forall Y <: X. Y <: lambda X. forall Y <: "Top". Y$, [No],
    $Gamma tack lambda X. forall Y <: X. Y <: lambda X. forall Y <: X. X$, [Yes],
    $Gamma tack F B <: B$, [Yes],
    $Gamma tack B <: F B$, [No],
    $Gamma tack F B <: F B$, [Yes],
    $Gamma tack forall F <: (lambda Y. "Top" -> Y). F A <: forall F <: (lambda Y. "Top" -> Y). "Top" -> B$, [Yes],
    $Gamma tack forall F <: (lambda Y. "Top" -> Y). F A <: forall F <: (lambda Y. "Top" -> Y). F B$, [No],
    $Gamma tack "Top"[*=>*] <: "Top"[*=>*=>*]$, [No],
  )
]

#thm("Solution", "解答", "32.5.1", "", "")

#bi[The key observation is that $"Object" M$ is an existential type: Object is an abbreviation for the operator][关键的观察是：$"Object" M$ 是一个存在类型：Object 是如下算子的缩写]

#dm($ lambda M :: * => *. {exists X, {"state" : X, "methods" : M X}} $)

#bi[When we apply this to $M$ we obtain a redex, which reduces to the existential type][把它应用到 $M$ 上就得到一个可归约式，它归约为存在类型]

#dm($ {exists X, {"state" : X, "methods" : M X}}. $)

#bi[Note that no subsumption—hence no information loss—is involved in this transformation.][注意，这个变换不涉及任何包含规则——因而也没有信息损失。]

#thm("Solution", "解答", "32.7.2", "", "")

#bi[The minimal typing property fails for the calculus the way we have defined it.][就我们定义这个演算的方式而言，最小定型性质不成立。]

#bi[Consider the term][考虑项]

#dm[#box(raw("{#x={a=5,b=7}}"))]

#bi[This can be given both of the types #box(raw("{#x:{a:Nat}}")) and #box(raw("{#x:{a:Nat,b:Nat}}")), but these types are incomparable.][它可以同时被赋予类型 #box(raw("{#x:{a:Nat}}")) 与 #box(raw("{#x:{a:Nat,b:Nat}}"))，但这两个类型不可比较。]

#bi[One reasonable fix for this is to explicitly annotate each invariant field in a record term with its intended type.][一个合理的修补办法是：对记录项中每个不变字段显式标注其预期的类型。]

#bi[This effectively gives the programmer the responsibility of choosing between the two types above.][这实际上把在上述两个类型之间作选择的责任交给了程序员。]

#thm("Solution", "解答", "32.5.2", "", "")

#code((
  "sendget =",
  "  λM<:CounterM. λo:Object M.",
  "    let {X, b} = o in b.methods.get(b.state);",
  "sendreset =",
  "  λM<:ResetCounterM. λo:Object M.",
  "    let {X, b} = o in",
  "      {*X,",
  "       {state = b.methods.reset(b.state),",
  "        methods = b.methods}} as Object M;",
))

#thm("Solution", "解答", "32.9.1", "", "")

#code((
  "MyCounterM =",
  "  λR. {get: R→Nat, set:R→Nat→R, inc:R→R, accesses:R→Nat,",
  "       backup:R→R, reset:R→R};",
  "MyCounterR = {#x:Nat,#count:Nat,#old:Nat};",
  "myCounterClass =",
  "  λR<:MyCounterR.",
  "  λself: Unit→MyCounterM R.",
  "  λ_:Unit.",
  "  let super = instrCounterClass [R] self unit in",
  "  {get = super.get,",
  "   set = super.set,",
  "   inc = super.inc,",
  "   accesses = super.accesses,",
  "   reset = λs:R. s←x=s.old,",
  "   backup = λs:R. s←old=s.x}",
  "  as MyCounterM R;",
  "mc = {*MyCounterR,",
  "      {state = {#x=0,#count=0,#old=0},",
  "       methods = fix (myCounterClass [MyCounterR]) unit}}",
  "     as Object MyCounterM;",
  "sendget [MyCounterM]",
  "  (sendreset [MyCounterM] (sendinc [MyCounterM] mc));",
))

#epigraph(
  [“My dear Watson, try a little analysis yourself,” said he, with a touch of impatience. “You know my methods. Apply them, and it will be instructive to compare results.” —A. Conan Doyle, The Sign of the Four (1890)],
  [「亲爱的华生，你自己试着分析一下，」他带着一丝不耐烦说。「你知道我的方法。把它们用上，比较一下结果，会很有启发性。」——A. Conan Doyle，《四签名》（1890）],
)

#epigraph(
  [How to put it impeccably may be left as an exercise for the reader. I avail myself here of a favorite ploy by which mathematicians spare themselves sticky patches of exposition. —W. v. O. Quine (1987)],
  [如何把它说得无可挑剔，可以留给读者作为练习。我这里借用的是数学家们用来避开棘手论述段落的一个惯用伎俩。——W. v. O. Quine（1987）],
)

