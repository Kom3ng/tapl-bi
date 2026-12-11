// ============================================================
//  TAPL 中英对照本 —— 版式模板
//  #bi[英文][中文]  逐句对照；规则/语法/代码用通栏容器
// ============================================================

#let lat-font = ("Libertinus Serif",)
#let cjk-font = ("Noto Serif CJK SC", "Noto Serif CJK TC")
#let mono-font = ("DejaVu Sans Mono", "Liberation Mono", "Noto Sans Mono")
#let sans-font = ("DejaVu Sans",)

#let en-size = 8.6pt
#let zh-size = 9.1pt

// ---------- 页面 ----------
#let setup(body) = {
  set page(
    paper: "a4",
    margin: (x: 46pt, top: 54pt, bottom: 52pt),
    header-ascent: 20pt,
    numbering: "1",
    header: context {
      let pn = counter(page).get().first()
      if pn > 1 {
        set text(size: 7.4pt, font: lat-font, style: "italic", fill: luma(45))
        grid(columns: (1fr, 1fr),
          align: (left, right),
          [Types and Programming Languages · 类型与程序设计语言],
          text(style: "normal")[#counter(page).display()])
      }
    },
  )
  set text(font: lat-font, size: en-size, lang: "en", region: "us",
           hyphenate: true, ligatures: true)
  set par(justify: true, leading: 0.58em, spacing: 0.70em, first-line-indent: 0pt)
  set footnote(numbering: "1")
  show footnote.entry: set text(size: 7.2pt)
  show raw: set text(font: mono-font, size: 0.90em)
  show heading: set text(font: lat-font)
  body
}

// ---------- 双语对照块 ----------
#let bi(en, zh) = block(
  above: 0.46em, below: 0.46em, width: 100%,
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

// 段落起始缩进（中文习惯用两字缩进，这里统一交给首行缩进宏）
#let p2(en, zh) = bi([#h(1em)#en], [#h(1em)#zh])

// ---------- 标题 ----------
#let chapter(num, en, zh) = {
  pagebreak(weak: true)
  v(26pt)
  align(center)[
    #text(size: 30pt, weight: "regular")[#num]
    #v(6pt)
    #text(size: 14pt, weight: "medium")[#en]
    #v(2pt)
    #text(font: cjk-font, size: 14pt, weight: "medium")[#zh]
  ]
  v(22pt)
}

#let sec(num, en, zh) = block(above: 1.25em, below: 0.55em, width: 100%)[
  #grid(columns: (1fr, 1fr), column-gutter: 20pt,
    text(size: 10pt, weight: "bold")[#num#h(0.55em)#en],
    text(font: cjk-font, size: 10.2pt, weight: "bold")[#num#h(0.55em)#zh],
  )
]

#let subsec(num, en, zh) = block(above: 0.95em, below: 0.4em, width: 100%)[
  #grid(columns: (1fr, 1fr), column-gutter: 20pt,
    text(size: 9.4pt, weight: "bold")[#num#h(0.5em)#en],
    text(font: cjk-font, size: 9.6pt, weight: "bold")[#num#h(0.5em)#zh],
  )
]

// 定理/引理/定义/练习 标题（左右各一份编号与名称）
#let thm(kind-en, kind-zh, num, name-en, name-zh) = block(
  above: 0.75em, below: 0.25em, width: 100%,
)[
  #grid(columns: (1fr, 1fr), column-gutter: 20pt,
    text(weight: "bold")[#kind-en #num#h(0.4em)#name-en],
    text(font: cjk-font, weight: "bold")[#kind-zh #num#h(0.4em)#name-zh],
  )
]

// ---------- 通栏容器 ----------
#let norm(x) = if type(x) == array { x } else { (x,) }

#let rule-box(label: none, premises: (), conclusion: (none,)) = {
  let row(cells) = norm(cells).map(c => c).join(h(16pt))
  let stack-rows(rows) = norm(rows).map(r => align(center, row(r))).join(linebreak())
  block(width: 100%, above: 0.7em, below: 0.7em)[
    #grid(columns: (1fr, 52pt), align: (center + horizon, right + horizon),
      block(width: auto)[
        #stack(spacing: 3.5pt,
          stack-rows(premises),
          if premises.len() > 0 { line(length: 100%, stroke: 0.5pt) },
          stack-rows(conclusion),
        )
      ],
      if label != none { text(size: 8pt, font: sans-font)[(#label)] },
    )
  ]
}

#let grammar(rows) = block(
  width: 100%, above: 0.55em, below: 0.55em, inset: (left: 1.4em),
)[
  #grid(columns: (auto, auto, 1fr), align: (left, left, left),
    column-gutter: 9pt, row-gutter: 4pt,
    ..(if type(rows) == array { rows } else { (rows,) }).map(r => {
      let c = if type(r) == array { r } else { (r,) }
      (c.at(0), [$::=$], c.at(1))
    }).flatten())
]

#show raw.where(block: true): set block(fill: none, stroke: none, inset: (x: 0pt, y: 2pt),
  above: 0.5em, below: 0.5em)
#show raw.where(block: true): set text(size: 8.2pt, font: mono-font)

// #code(""" ... """)  —— 传原始字符串，下划线与缩进原样保留
#let code(body) = block(width: 100%, inset: (left: 1.2em), raw(body, block: true, lang: "text"))

#let fig(path, en, zh, w) = figure(
  image(path, width: w * 1%),
  caption: grid(columns: (1fr, 1fr), column-gutter: 20pt,
    text(size: 8pt)[#en],
    text(font: cjk-font, size: 8.4pt)[#zh]),
  numbering: none, gap: 4pt, outlined: false,
)

// 引用/题记
#let epigraph(en, zh) = block(
  above: 1.2em, below: 1em, inset: (x: 2em), width: 100%,
)[
  #grid(columns: (1fr, 1fr), column-gutter: 20pt,
    text(size: 8.2pt, style: "italic", en),
    text(font: cjk-font, size: 8.8pt, zh),
  )
]

// ---------- 目录 ----------
#let toc-row(num, en, zh, label) = context {
  let pg = counter(page).at(locate(label))
  let pg = if pg.len() > 0 { pg.first() } else { 0 }
  grid(
    columns: (26pt, 1fr, 1fr, 22pt), gutter: 4pt,
    text(size: 9pt, weight: "medium")[#num],
    text(size: 9pt)[#en],
    text(font: cjk-font, size: 9.2pt)[#zh],
    align(right, text(size: 9pt)[#pg]),
  )
}

#let toc-head() = {
  v(18pt)
  align(center, text(size: 14pt, weight: "medium")[Contents · 目录])
  v(14pt)
}

// ---------- 无编号前置/后置页（References、Index） ----------
#let fronthead(en, zh) = {
  pagebreak(weak: true)
  v(22pt)
  align(center)[
    #text(size: 15pt, weight: "medium")[#en]
    #v(3pt)
    #text(font: cjk-font, size: 15pt, weight: "medium")[#zh]
  ]
  v(16pt)
}
