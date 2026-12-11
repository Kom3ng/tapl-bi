# 《Types and Programming Languages》（Benjamin C. Pierce, MIT Press 2002）的中英对照本

Translated by deepseek-v4.1-flash.

## 构建

```sh
typst compile main.typ tapl-bi.pdf
```

## 结构

```
main.typ            自动生成：扉页 + 目录（真实页码）+ 章节 include + 标签
template.typ        版式与全部宏
chapters/ch01..32   各章中英对照
chapters/appa.typ   附录 A 汇总（include appa_1..4）
chapters/appb.typ   附录 B
chapters/references.typ / index.typ   由 src/frontback.py 生成
assets/fig/         原书插图（400 dpi）
src/build.py        装订：扫描 chapters/*.typ → main.typ
src/dump.py         从 PDF 抽取结果切出每章英文原文（build/src/chNN.txt）
src/frontback.py    生成参考文献与索引
TRANSLATE.md        译写规范：宏 API、术语表、自检命令
```

## 宏

```typst
#chapter("9", [Simply Typed Lambda-Calculus], [简单类型 Lambda 演算])
#sec("9.1", [Function Types], [函数类型])      #subsec("9.1.1", [en], [zh])
#bi[English][中文]        // 一句一对
#p2[English][中文]        // 首行缩进
#thm("Theorem", "定理", "9.3.8", [Preservation], [维型性])
#rule-box(label: "T-App", premises: ((..),(..)), conclusion: ((..),))
#grammar((( [$t$], [$...$] ),))
#code("let x = 1 in\n  x")      // 原始字符串，缩进/下划线原样
#fig("assets/fig/fig_p125_0.png", [Figure 9-1: ...], [图 9-1：...], 100)
#epigraph[EN][ZH]                #fronthead([References], [参考文献])
```

## 术语

term 项 · value 值 · evaluation 求值 · stuck 停滞 · normal form 范式 ·
progress 可进性 · preservation 维型性 · type safety 类型安全 · typing relation 定型关系 ·
canonical forms 典范形式 · inversion 反演 · subject reduction 主语归约 ·
abstraction/application 抽象/应用 · substitution 替换 · capture-avoiding 避免捕获的 ·
free/bound variable 自由/约束变量 · subtyping/subsumption 子类型化/包含规则 ·
variance 变性 · iso-/equi-recursive 同构/等价递归 · parametric polymorphism 参数多态 ·
existential type 存在类型 · kind/kinding 种类/定类 · well typed 良类型的 · typable 可定型的。
