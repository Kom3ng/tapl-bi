#import "../template.typ": *

#chapter("B", [Notational Conventions], [记号约定])

#sec("B.1", [Metavariable Names], [元变量名])

#block(above: 0.7em, below: 0.7em, width: 100%)[
  #set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 8.4pt)
  #table(
    columns: (auto, auto, 1fr),
    stroke: 0.4pt,
    inset: (x: 7pt, y: 3.6pt),
    align: (left + horizon, left + horizon, left + horizon),
    table.header(
      [*In text*#linebreak()正文中],
      [*In ML code*#linebreak()ML 代码中],
      [*Usage*#linebreak()用途],
    ),
    [$p, q, r, s, t, u$], [#raw("s, t")], [terms#linebreak()项],
    [$x, y, z$], [#raw("x, y")], [term variables#linebreak()项变量],
    [$v, w$], [#raw("v, w")], [values#linebreak()值],
    [$n v$], [#raw("nv")], [numeric values#linebreak()数值],
    [$l, j, k$], [#raw("l")], [record/variant field labels#linebreak()记录/变体字段标签],
    [$mu$], [#raw("store")], [stores#linebreak()存储],
    [$M, N, P, Q, S, T, U, V$], [#raw("tyS, tyT")], [types#linebreak()类型],
    [$A, B, C$], [#raw("tyA, tyB")], [base types#linebreak()基本类型],
    [$Sigma$], [], [store typings#linebreak()存储定型],
    [$X, Y, Z$], [#raw("tyX, tyY")], [type variables#linebreak()类型变量],
    [$K, L$], [#raw("kK, kL")], [kinds#linebreak()种类],
    [$sigma$], [], [substitutions#linebreak()替换],
    [$Gamma, Delta$], [#raw("ctx")], [contexts#linebreak()类型上下文],
    [$J$], [], [arbitrary statements#linebreak()任意陈述],
    [$D$], [], [typing derivations#linebreak()定型推导],
    [$C$], [], [subtyping derivations#linebreak()子类型化推导],
    [], [#raw("fi")], [file position information#linebreak()文件位置信息],
    [$i, j, k, l$], [], [numeric subscripts#linebreak()数字下标],
  )
]

#sec("B.2", [Rule Naming Conventions], [规则命名约定])

#block(above: 0.7em, below: 0.7em, width: 100%)[
  #set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 8.4pt)
  #table(
    columns: (auto, 1fr),
    stroke: 0.4pt,
    inset: (x: 7pt, y: 3.6pt),
    align: (left + horizon, left + horizon),
    table.header(
      [*Prefix*#linebreak()前缀],
      [*Usage*#linebreak()用途],
    ),
    [#raw("B-")], [big-step evaluation#linebreak()大步求值],
    [#raw("CT-")], [constraint typing#linebreak()约束定型],
    [#raw("E-")], [evaluation#linebreak()求值],
    [#raw("K-")], [kinding#linebreak()定类],
    [#raw("M-")], [matching#linebreak()匹配],
    [#raw("P-")], [pattern typing#linebreak()模式定型],
    [#raw("Q-")], [type equivalence#linebreak()类型等价],
    [#raw("QR-")], [parallel reduction of types#linebreak()类型的并行归约],
    [#raw("S-")], [subtyping#linebreak()子类型化],
    [#raw("SA-")], [algorithmic subtyping#linebreak()算法化子类型],
    [#raw("T-")], [typing#linebreak()定型],
    [#raw("TA-")], [algorithmic typing#linebreak()算法化定型],
    [#raw("XA-")], [exposure#linebreak()暴露],
  )
]

#sec("B.3", [Naming and Subscripting Conventions], [命名与下标约定])

#p2[The choice of metavariable names, numeric subscripts, and primes is guided throughout the book by the following principles:][全书对元变量名、数字下标与撇号的选择，自始至终遵循以下原则：]

#block(above: 0.4em, below: 0.6em, width: 100%)[
  #grid(
    columns: (14pt, 1fr),
    column-gutter: (6pt, 0pt),
    row-gutter: 0em,
    align: (right + top, left + top),
    [1.], [#bi[In syntax definitions, the bare metavariable $t$ is used for all terms, $T$ for types, $v$ for values, etc.][在语法定义中，一切项都用不带下标的元变量 $t$ 表示，类型用 $T$，值用 $v$，等等。]],
    [2.], [#bi[In typing rules, the main term (the one whose type is being calculated) is always called $t$, and its subterms are named $t_1$, $t_2$, etc. (Occasionally—e.g., in reduction rules—we need names for subterms of subterms; for these we use $t_(11)$, $t_(12)$, etc.)][在定型规则中，主项（即正在计算其类型的那个项）总是称为 $t$，其子项则命名为 $t_1$、$t_2$ 等。（偶尔——例如在归约规则中——我们需要为子项的子项命名；此时使用 $t_(11)$、$t_(12)$ 等。）]],
    [3.], [#bi[In evaluation rules, the whole term being reduced is called $t$ and the term it reduces to is $t'$.][在求值规则中，被归约的整个项称为 $t$，它归约到的项称为 $t'$。]],
    [4.], [#bi[The type of a term $t$ is called $T$. (Similarly, the type of a subterm $t_1$ is $T_1$, etc.)][项 $t$ 的类型称为 $T$。（类似地，子项 $t_1$ 的类型是 $T_1$，等等。）]],
    [5.], [#bi[The same conventions are used when stating and proving theorems, except that $t$ is sometimes replaced by $s$ (and $T$ by $S$ or $R$, etc.) to avoid name clashes between definitions and theorems.][陈述和证明定理时也使用同样的约定，只是 $t$ 有时会被替换成 $s$（$T$ 替换成 $S$ 或 $R$ 等），以避免定义与定理之间的名称冲突。]],
  )
]

#p2[There are a few cases where these rules cannot all be satisfied at the same time.][在少数情形下，这些规则无法同时得到满足。]

#bi[In such cases, the earlier ones are given priority.][此时，靠前的规则优先。]

#bi[(For example, in the rule $"T-Proj1"$ in Figure 11-5, rule 4 is relaxed: the type of the subterm $t_1$ is $T_1 times T_2$.)][（例如，在图 11-5 的规则 $"T-Proj1"$ 中，规则 4 被放宽：子项 $t_1$ 的类型是 $T_1 times T_2$。）]

#bi[The rules are ignored completely in a very small number of cases (for example, the record projection rule $"T-Proj"$ in Figure 11-7) where following them would yield unacceptably ugly or unreadable results.][在极少数情形下（例如图 11-7 的记录投影规则 $"T-Proj"$），遵循这些规则会得到令人无法接受的丑陋或不可读的结果，此时这些规则被完全忽略。]
