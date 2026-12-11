#import "template.typ": *
#show: setup

// ---------- 扉页 ----------
#v(1fr)
#align(center)[
  #text(size: 22pt, weight: "medium")[Types and Programming Languages]
  #v(8pt)
  #text(font: cjk-font, size: 16pt, weight: "medium")[类型与程序设计语言]
  #v(16pt)
  #text(size: 10pt, fill: luma(60))[Benjamin C. Pierce]
]
#v(1fr)
//#align(center)[
//  #text(size: 9pt, fill: luma(70))[中英对照 · Typst 精排本]
//  #v(3pt)
//  #text(font: cjk-font, size: 8pt, fill: luma(110))[左栏英文原文，右栏中文译文；规则、语法与代码通栏排版]
//]
#v(2fr)

#pagebreak()
#toc-head()
#toc-row("1", [Introduction], [引言], <ch-1>)
#toc-row("2", [Mathematical Preliminaries], [数学预备知识], <ch-2>)
#toc-row("3", [Untyped Arithmetic Expressions], [无类型的算术表达式], <ch-3>)
#toc-row("4", [An ML Implementation of Arithmetic Expressions], [算术表达式的 ML 实现], <ch-4>)
#toc-row("5", [The Untyped Lambda-Calculus], [无类型 Lambda 演算], <ch-5>)
#toc-row("6", [Nameless Representation of Terms], [项的无名表示], <ch-6>)
#toc-row("7", [An ML Implementation of the Lambda-Calculus], [Lambda 演算的 ML 实现], <ch-7>)
#toc-row("8", [Typed Arithmetic Expressions], [带类型的算术表达式], <ch-8>)
#toc-row("9", [Simply Typed Lambda-Calculus], [简单类型 Lambda 演算], <ch-9>)
#toc-row("10", [An ML Implementation of Simple Types], [简单类型的 ML 实现], <ch-10>)
#toc-row("11", [Simple Extensions], [简单扩展], <ch-11>)
#toc-row("12", [Normalization], [规范化], <ch-12>)
#toc-row("13", [References], [引用], <ch-13>)
#toc-row("14", [Exceptions], [异常], <ch-14>)
#toc-row("15", [Subtyping], [子类型化], <ch-15>)
#toc-row("16", [Metatheory of Subtyping], [子类型化的元理论], <ch-16>)
#toc-row("17", [An ML Implementation of Subtyping], [子类型化的 ML 实现], <ch-17>)
#toc-row("18", [Case Study: Imperative Objects], [案例研究：命令式对象], <ch-18>)
#toc-row("19", [Case Study: Featherweight Java], [案例研究：羽量级 Java], <ch-19>)
#toc-row("20", [Recursive Types], [递归类型], <ch-20>)
#toc-row("21", [Metatheory of Recursive Types], [递归类型的元理论], <ch-21>)
#toc-row("22", [Type Reconstruction], [类型重建], <ch-22>)
#toc-row("23", [Universal Types], [全称类型], <ch-23>)
#toc-row("24", [Existential Types], [存在类型], <ch-24>)
#toc-row("25", [An ML Implementation of System F], [System F 的 ML 实现], <ch-25>)
#toc-row("26", [Bounded Quantification], [有界量化], <ch-26>)
#toc-row("27", [Case Study: Imperative Objects, Redux], [案例研究：命令式对象（续）], <ch-27>)
#toc-row("28", [Metatheory of Bounded Quantification], [有界量化的元理论], <ch-28>)
#toc-row("29", [Type Operators and Kinding], [类型算子与定类], <ch-29>)
#toc-row("30", [Higher-Order Polymorphism], [高阶多态], <ch-30>)
#toc-row("31", [Higher-Order Subtyping], [高阶子类型化], <ch-31>)
#toc-row("32", [Case Study: Purely Functional Objects], [案例研究：纯函数式对象], <ch-32>)
#toc-row("A", [Solutions to Selected Exercises], [部分习题解答], <ch-a>)
#toc-row("B", [Notational Conventions], [记号约定], <ch-b>)
#toc-row("", [Index], [索引], <fm-index>)
#toc-row("", [References], [参考文献], <fm-references>)

#include "chapters/ch01.typ"
<ch-1>

#include "chapters/ch02.typ"
<ch-2>

#include "chapters/ch03.typ"
<ch-3>

#include "chapters/ch04.typ"
<ch-4>

#include "chapters/ch05.typ"
<ch-5>

#include "chapters/ch06.typ"
<ch-6>

#include "chapters/ch07.typ"
<ch-7>

#include "chapters/ch08.typ"
<ch-8>

#include "chapters/ch09.typ"
<ch-9>

#include "chapters/ch10.typ"
<ch-10>

#include "chapters/ch11.typ"
<ch-11>

#include "chapters/ch12.typ"
<ch-12>

#include "chapters/ch13.typ"
<ch-13>

#include "chapters/ch14.typ"
<ch-14>

#include "chapters/ch15.typ"
<ch-15>

#include "chapters/ch16.typ"
<ch-16>

#include "chapters/ch17.typ"
<ch-17>

#include "chapters/ch18.typ"
<ch-18>

#include "chapters/ch19.typ"
<ch-19>

#include "chapters/ch20.typ"
<ch-20>

#include "chapters/ch21.typ"
<ch-21>

#include "chapters/ch22.typ"
<ch-22>

#include "chapters/ch23.typ"
<ch-23>

#include "chapters/ch24.typ"
<ch-24>

#include "chapters/ch25.typ"
<ch-25>

#include "chapters/ch26.typ"
<ch-26>

#include "chapters/ch27.typ"
<ch-27>

#include "chapters/ch28.typ"
<ch-28>

#include "chapters/ch29.typ"
<ch-29>

#include "chapters/ch30.typ"
<ch-30>

#include "chapters/ch31.typ"
<ch-31>

#include "chapters/ch32.typ"
<ch-32>

#include "chapters/appa.typ"
<ch-a>

#include "chapters/appb.typ"
<ch-b>

#include "chapters/index.typ"
<fm-index>

#include "chapters/references.typ"
<fm-references>
