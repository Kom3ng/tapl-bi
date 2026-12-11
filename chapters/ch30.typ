#import "../template.typ": *

#chapter("30", [Higher-Order Polymorphism], [高阶多态])

#bi[Having seen in Chapter 29 how to add type operators to $lambda arrow$, the natural next step is to mix them with the other typing features we have studied throughout the book.][在第 29 章看过如何为 $lambda arrow$ 添加类型算子之后，自然的下一步是把它们与全书中研究过的其他定型特性混合起来。]

#bi[In this chapter, we combine type operators with the polymorphism of System F, yielding a well-known system called $F_omega$ (Girard, 1972).][本章我们把类型算子与 System F 的多态结合起来，得到一个著名系统 $F_omega$（Girard, 1972）。]

#bi[Chapter 31 enriches this system with subtyping to form System $F_omega^(<:)$, which is the setting for our final case study of purely functional objects in Chapter 32.][第 31 章用子类型化丰富该系统，形成 System $F_omega^(<:)$，它正是第 32 章对纯函数式对象进行最后案例研究的舞台。]

#bi[The definition of $F_omega$ is a straightforward combination of features from $lambda_omega$ and System F.][$F_omega$ 的定义是 $lambda_omega$ 与 System F 特性的直接组合。]

#bi[However, proving the basic properties of this system (in particular, preservation and progress) requires somewhat harder work than most of the systems we have seen, because we must deal with the fact that typechecking now requires evaluation at the level of types.][然而，证明该系统的基本性质（尤其是维型性与可进性）比我们见过的大多数系统都要费力，因为必须处理这样一个事实：类型检查现在需要在类型层面进行求值。]

#bi[These proofs will be the main job of this chapter.][这些证明将是本章的主要工作。]

#sec("30.1", [Definitions], [定义])

#bi[System $F_omega$ is formed by combining System F from Chapter 23 and $lambda_omega$ from Chapter 29, adding kinding annotations ($X :: K$) in places where type variables are bound (i.e., in type abstractions and quantifiers).][System $F_omega$ 由第 23 章的 System F 与第 29 章的 $lambda_omega$ 组合而成，并在绑定类型变量的地方（即类型抽象与量词中）加上定类标注（$X :: K$）。]

#bi[The formal definition for the system with just universal quantifiers (not existentials) is given in Figure 30-1.][只含全称量词（不含存在量词）的系统的形式定义见图 30-1。]

#bi[We list the rules in full, even though the differences from earlier systems are minor, for easy reference in the proofs in §30.3.][尽管与先前系统的差异很小，我们仍完整列出这些规则，以便在 §30.3 的证明中查阅。]

#bi[We abbreviate $forall X :: *. T$ as $forall X . T$ and ${exists X :: *, T}$ as ${exists X, T}$, so that terms of System F can be read directly as terms of $F_omega$.][我们把 $forall X :: *. T$ 缩写为 $forall X . T$，把 ${exists X :: *, T}$ 缩写为 ${exists X, T}$，这样 System F 的项可以直接读作 $F_omega$ 的项。]

#bi[Similarly, we obtain the higher-order variant of existential types by generalizing bindings from $X$ to $X :: K$ in the original presentation of existentials in Chapter 24.][类似地，把第 24 章存在类型的原始表述中的绑定从 $X$ 推广为 $X :: K$，就得到存在类型的高阶变体。]

#bi[Figure 30-2 summarizes this extension.][图 30-2 汇总了这一扩展。]

#fig("assets/fig/fig_p472_0.png", [Figure 30-1: Higher-order polymorphic lambda-calculus ($F_omega$) (→∀, ⇒, extends $lambda_omega$ (29-1) and System F (23-1))], [图 30-1：高阶多态 lambda 演算（$F_omega$）（→∀，⇒，扩展 $lambda_omega$（29-1）与 System F（23-1））], 100)

#fig("assets/fig/fig_p473_0.png", [Figure 30-1: Higher-order polymorphic lambda-calculus ($F_omega$), continued], [图 30-1：高阶多态 lambda 演算（$F_omega$），续], 100)

#fig("assets/fig/fig_p474_0.png", [Figure 30-2: Higher-order existential types (→∀∃⇒, extends $F_omega$ (30-1) and 24-1)], [图 30-2：高阶存在类型（→∀∃⇒，扩展 $F_omega$（30-1）与 24-1）], 100)

#sec("30.2", [Example], [例子])

#bi[We will see an extended example of programming using abstractions ranging over type operators in Chapter 32.][我们将在第 32 章看到一个使用跨越类型算子的抽象来编程的扩展例子。]

#bi[Here is a much smaller one.][这里给出一个小得多的例子。]

#bi[Recall the encoding of abstract data types in terms of existentials from §24.2.][回忆 §24.2 用存在类型对抽象数据类型的编码。]

#bi[Suppose now that we want to implement an ADT of pairs, in the same way as we earlier implemented ADTs of types like counters.][现在假设我们想实现一个二元组的抽象数据类型，方式与先前实现计数器之类类型的抽象数据类型相同。]

#bi[This ADT should provide operations for building pairs and taking them apart.][这个抽象数据类型应提供构造二元组与拆解二元组的操作。]

#bi[Moreover, we would like these operations to be polymorphic, so that we can use them to build and use pairs of elements from any types $S$ and $T$.][此外，我们希望这些操作是多态的，以便用它们构造并使用元素来自任意类型 $S$ 与 $T$ 的二元组。]

#bi[That is, the abstract type that we provide should not be a proper type, but rather an abstract type constructor (or operator).][也就是说，我们提供的抽象类型不应是一个真类型，而应是一个抽象类型构造子（或算子）。]

#bi[It should be abstract in the same sense as the earlier ADTs: for each $S$ and $T$, the pair operation should take an element of $S$ and one of $T$ and return an element of $"Pair" S T$, while fst and snd should take a $"Pair" S T$ and return, respectively, an $S$ or a $T$, and these facts should be all that a client of our abstraction knows about it.][它应当在与先前抽象数据类型相同的意义上保持抽象：对每个 $S$ 与 $T$，pair 操作应接受一个 $S$ 的元素与一个 $T$ 的元素，返回一个 $"Pair" S T$ 的元素；而 fst 与 snd 应接受一个 $"Pair" S T$，分别返回一个 $S$ 或一个 $T$；这些事实应当就是抽象的使用者所知道的全部。]

#bi[From these requirements, we can read off the signature that we want our pair ADT to present to the world:][从这些要求可以读出我们希望二元组抽象数据类型向外界呈现的签名：]

#code("PairSig = {∃Pair::*⇒*⇒*,\n  {pair: ∀X. ∀Y. X→Y→(Pair X Y),\n   fst: ∀X. ∀Y. (Pair X Y)→X,\n   snd: ∀X. ∀Y. (Pair X Y)→Y}};")

#bi[That is, an implementation of pairs should provide a type operator Pair plus polymorphic functions pair, fst, and snd of the given types.][也就是说，二元组的实现应提供一个类型算子 Pair，以及具有给定类型的多态函数 pair、fst 与 snd。]

#bi[Here is one way of building a package with this type:][下面是构造具有该类型的包的一种方式：]

#code("pairADT =\n  {*λX. λY. ∀R. (X→Y→R) → R,\n   {pair = λX. λY. λx:X. λy:Y.\n             λR. λp:X→Y→R. p x y,\n    fst = λX. λY. λp: ∀R. (X→Y→R) → R.\n             p [X] (λx:X. λy:Y. x),\n    snd = λX. λY. λp: ∀R. (X→Y→R) → R.\n             p [Y] (λx:X. λy:Y. y)}}\n  as PairSig;\n  ▶ pairADT : PairSig")

#bi[The hidden representation type is the operator $lambda X . lambda Y . forall R . (X -> Y -> R) -> R$ that we have used before (§23.4) to represent pairs.][隐藏的表示类型是算子 $lambda X . lambda Y . forall R . (X -> Y -> R) -> R$，我们先前（§23.4）曾用它表示二元组。]

#bi[The components pair, fst, and snd of the body are appropriate polymorphic functions.][包体中的分量 pair、fst 与 snd 是相应的多态函数。]

#bi[Having defined pairADT, we can unpack it in the usual way.][定义 pairADT 之后，我们可以按通常方式解包它。]

#code("let {Pair,pair}=pairADT\nin pair.fst [Nat] [Bool] (pair.pair [Nat] [Bool] 5 true);\n  ▶ 5 : Nat")

#sec("30.3", [Properties], [性质])

#bi[We now turn to establishing the basic properties of $F_omega$—in particular the usual preservation and progress theorems.][现在转向建立 $F_omega$ 的基本性质——特别是通常的维型性与可进性定理。]

#bi[The ideas behind these proofs are similar to what we’ve seen before, but we need to proceed carefully because we are now dealing with a somewhat larger and more complicated system.][这些证明背后的想法与先前所见类似，但我们必须谨慎行事，因为现在处理的是一个更大也更复杂的系统。]

#bi[In particular, it will require some work to analyze the structure of the type equivalence relation.][特别是，分析类型等价关系的结构需要一些工作。]

#bi[To shorten the proofs, we treat only the universal part of $F_omega$, the system defined in Figure 30-1.][为缩短证明，我们只处理 $F_omega$ 的全称部分，即图 30-1 定义的系统。]

#bi[Extending the arguments to cover existential types is straightforward.][把这些论证推广到存在类型是直接的。]

#subsec("", [Basic Properties], [基本性质])

#bi[We begin with some simple properties that will be needed later.][我们先从后面会用到的几个简单性质开始。]

#thm("Lemma", "引理", "30.3.1", [Strengthening], [强化])

#bi[If $Gamma, x : S, Delta tack T :: K$, then $Gamma, Delta tack T :: K$. #h(1fr) □][若 $Gamma, x : S, Delta tack T :: K$，则 $Gamma, Delta tack T :: K$。#h(1fr) □]

#bi[*Proof:* The kinding relation does not refer to term variable bindings. #h(1fr) □][*证明：*定类关系不涉及项变量的绑定。#h(1fr) □]

#bi[For the sake of variety, let us prove permutation and weakening for $F_omega$ together, rather than one after the other as we have done previously.][为了变化一下，我们把 $F_omega$ 的置换与弱化放在一起证明，而不是像先前那样一个接一个地证。]

#bi[Suppose we have contexts $Gamma$ and $Delta$ such that $Delta$ is a well-formed permutation of $Gamma, Sigma$ for some context $Sigma$—that is, $Delta$ is a permutation of an extension of $Gamma$.][设给定类型上下文 $Gamma$ 与 $Delta$，使得对某个类型上下文 $Sigma$，$Delta$ 是 $Gamma, Sigma$ 的良构置换——也就是说，$Delta$ 是 $Gamma$ 的某个扩张的置换。]

#thm("Lemma", "引理", "30.3.2", [Permutation and Weakening], [置换与弱化])

#bi[1. If $Gamma tack T :: K$, then $Delta tack T :: K$.][1. 若 $Gamma tack T :: K$，则 $Delta tack T :: K$。]

#bi[2. If $Gamma tack t : T$, then $Delta tack t : T$. #h(1fr) □][2. 若 $Gamma tack t : T$，则 $Delta tack t : T$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on derivations. #h(1fr) □][*证明：*对推导作直接归纳。#h(1fr) □]

#thm("Lemma", "引理", "30.3.3", [Term Substitution], [项替换])

#bi[If $Gamma, x : S, Delta tack t : T$ and $Gamma tack s : S$, then $Gamma, Delta tack [x |-> s]t : T$. #h(1fr) □][若 $Gamma, x : S, Delta tack t : T$ 且 $Gamma tack s : S$，则 $Gamma, Delta tack [x |-> s]t : T$。#h(1fr) □]

#bi[*Proof:* By induction on derivations. (Exercise [«]: Where is Lemma 30.3.1 used? What about Lemma 30.3.2?) #h(1fr) □][*证明：*对推导作归纳。（练习 [«]：引理 30.3.1 用在哪里？引理 30.3.2 呢？）#h(1fr) □]

#thm("Lemma", "引理", "30.3.4", [Type Substitution], [类型替换])

#bi[1. If $Gamma, Y :: J, Delta tack T :: K$ and $Gamma tack S :: J$, then $Gamma, [Y |-> S]Delta tack [Y |-> S]T :: K$.][1. 若 $Gamma, Y :: J, Delta tack T :: K$ 且 $Gamma tack S :: J$，则 $Gamma, [Y |-> S]Delta tack [Y |-> S]T :: K$。]

#bi[2. If $T equiv U$, then $[Y |-> S]T equiv [Y |-> S]U$.][2. 若 $T equiv U$，则 $[Y |-> S]T equiv [Y |-> S]U$。]

#bi[3. If $Gamma, Y :: J, Delta tack t : T$ and $Gamma tack S :: J$, then $Gamma, [Y |-> S]Delta tack [Y |-> S]t : [Y |-> S]T$. #h(1fr) □][3. 若 $Gamma, Y :: J, Delta tack t : T$ 且 $Gamma tack S :: J$，则 $Gamma, [Y |-> S]Delta tack [Y |-> S]t : [Y |-> S]T$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on derivations, using weakening (Lemma 30.3.2) for the K-TVar, and T-Var cases.][*证明：*对推导作直接归纳，K-TVar 与 T-Var 情形使用弱化（引理 30.3.2）。]

#bi[For the Q-AppAbs case, we also need the observation that $[X |-> [Y |-> S]T_2]([Y |-> S]T_(12))$ is the same thing as $[Y |-> S]([X |-> T_2]T_(12))$. #h(1fr) □][对 Q-AppAbs 情形，还需要注意到 $[X |-> [Y |-> S]T_2]([Y |-> S]T_(12))$ 与 $[Y |-> S]([X |-> T_2]T_(12))$ 是同一回事。#h(1fr) □]

#subsec("", [Type Equivalence and Reduction], [类型等价与归约])

#bi[For establishing the properties of typing in $F_omega$, it is convenient to use a directed variant of the type equivalence relation, called parallel reduction (see Figure 30-3).][为建立 $F_omega$ 中定型的性质，使用类型等价关系的一个有向变体比较方便，称为并行归约（见图 30-3）。]

#bi[The differences from type equivalence are that the rules of symmetry and transitivity are dropped, and that the QR-AppAbs rule allows reductions in the subphrases of the redex.][与类型等价的不同之处在于：去掉了对称性与传递性规则，并且 QR-AppAbs 规则允许在可归约表达式的子短语中进行归约。]

#bi[Dropping symmetry gives the reduction relation a more “computational” feel, with $(lambda X :: K_(11) . T_(12)) T_2$ reducing to $[X |-> T_2]T_(12)$, but not the other way around; this directedness makes the relation easier to analyze, e.g., in the proof of Lemma 30.3.12 below.][去掉对称性使归约关系更具「计算」意味：$(lambda X :: K_(11) . T_(12)) T_2$ 归约为 $[X |-> T_2]T_(12)$，反之则不然；这种有向性使该关系更易分析，例如在下面引理 30.3.12 的证明中。]

#bi[Dropping transitivity and allowing reduction of the components at the same time as reducing a lambda-redex are technicalities: we make these changes to obtain a relation with the single-step diamond property stated in Lemma 30.3.8 below.][去掉传递性、并允许在归约 lambda-可归约表达式的同时归约其各分量，都是技术性处理：作这些改动是为了得到一个具有下面引理 30.3.8 所述单步菱形性质的关系。]

#fig("assets/fig/fig_p476_0.png", [Figure 30-3: Parallel reduction on types], [图 30-3：类型上的并行归约], 100)

#bi[A key property of the parallel reduction relation is that its transitive and symmetric closure, written $arrow.l.triple arrow.r.triple"*"$, coincides with type equivalence.][并行归约关系的一个关键性质是：它的传递对称闭包（写作 $arrow.l.triple arrow.r.triple"*"$）与类型等价重合。]

#thm("Lemma", "引理", "30.3.5", "", "")

#bi[$S equiv T$ iff $S arrow.l.triple arrow.r.triple"*" thin T$. #h(1fr) □][$S equiv T$ 当且仅当 $S arrow.l.triple arrow.r.triple"*" thin T$。#h(1fr) □]

#bi[*Proof:* The ($arrow.l.triple$) direction is obvious.][*证明：*（$arrow.l.triple$）方向是显然的。]

#bi[For the ($arrow.r.triple$) direction, the only difficulty is the fact that a type equivalence derivation may use instances of Q-Symm and Q-Trans at arbitrary points, while the definition of the $arrow.l.triple arrow.r.triple"*"$ relation permits uses of symmetry and transitivity only at the outermost level.][对（$arrow.r.triple$）方向，唯一的困难在于：类型等价的推导可能在任意位置使用 Q-Symm 与 Q-Trans 的实例，而 $arrow.l.triple arrow.r.triple"*"$ 关系的定义只允许在最外层使用对称性与传递性。]

#bi[This can be dealt with by observing that any derivation of $S equiv T$ can be transformed into a chain of transitivity-free derivations $S = S_0 equiv S_1 equiv S_2 equiv dots.c equiv S_n = T$ glued together with transitivity at the top, where, in each subderivation $S_i equiv S_(i+1)$, Q-Symm is used only as the final rule (or not at all). #h(1fr) □][这可以通过如下观察处理：任何 $S equiv T$ 的推导都可变换为一串无传递性的推导 $S = S_0 equiv S_1 equiv S_2 equiv dots.c equiv S_n = T$，再在顶层用传递性粘合起来；其中每个子推导 $S_i equiv S_(i+1)$ 里，Q-Symm 只作为最后一条规则使用（或根本不用）。#h(1fr) □]

#bi[Moreover, parallel reduction is easily seen to be confluent, as the next few lemmas show.][此外，如接下来几个引理所示，并行归约容易看出是合流的。]

#bi[(Confluence is often called the Church-Rosser property.)][（合流性常被称为 Church-Rosser 性质。）]

#thm("Lemma", "引理", "30.3.6", "", "")

#bi[If $S arrow.r.triple S'$, then $[Y |-> S]T arrow.r.triple [Y |-> S']T$ for any type $T$. #h(1fr) □][若 $S arrow.r.triple S'$，则对任意类型 $T$ 有 $[Y |-> S]T arrow.r.triple [Y |-> S']T$。#h(1fr) □]

#bi[*Proof:* By induction on the structure of $T$. #h(1fr) □][*证明：*对 $T$ 的结构作归纳。#h(1fr) □]

#thm("Lemma", "引理", "30.3.7", "", "")

#bi[If $S arrow.r.triple S'$ and $T arrow.r.triple T'$, then $[Y |-> S]T arrow.r.triple [Y |-> S']T'$. #h(1fr) □][若 $S arrow.r.triple S'$ 且 $T arrow.r.triple T'$，则 $[Y |-> S]T arrow.r.triple [Y |-> S']T'$。#h(1fr) □]

#bi[*Proof:* By induction on the second given derivation.][*证明：*对第二个给定推导作归纳。]

#bi[The QR-Refl case uses Lemma 30.3.6.][QR-Refl 情形使用引理 30.3.6。]

#bi[The cases for QR-Abs, QR-App, QR-Arrow, and QR-All proceed by straightforward use of the induction hypothesis.][QR-Abs、QR-App、QR-Arrow 与 QR-All 情形直接使用归纳假设。]

#bi[In QR-AppAbs case, we have $T = (lambda X :: K_(11) . T_(12)) T_2$ and $T' = [X |-> T'_2]T'_(12)$, with $T_(12) arrow.r.triple T'_(12)$ and $T_2 arrow.r.triple T'_2$.][在 QR-AppAbs 情形，有 $T = (lambda X :: K_(11) . T_(12)) T_2$ 与 $T' = [X |-> T'_2]T'_(12)$，且 $T_(12) arrow.r.triple T'_(12)$、$T_2 arrow.r.triple T'_2$。]

#bi[By the induction hypothesis, $[Y |-> S]T_(12) arrow.r.triple [Y |-> S']T'_(12)$ and $[Y |-> S]T_2 arrow.r.triple [Y |-> S']T'_2$.][由归纳假设，$[Y |-> S]T_(12) arrow.r.triple [Y |-> S']T'_(12)$ 且 $[Y |-> S]T_2 arrow.r.triple [Y |-> S']T'_2$。]

#bi[Applying QR-AppAbs, we obtain $(lambda X :: K_(11) . [Y |-> S]T_(12)) [Y |-> S]T_2 arrow.r.triple [X |-> [Y |-> S']T'_2]([Y |-> S']T'_(12))$, i.e., $[Y |-> S]((lambda X :: K_(11) . T_(12)) T_2) arrow.r.triple [Y |-> S']([X |-> T'_2]T'_(12))$. #h(1fr) □][应用 QR-AppAbs 得到 $(lambda X :: K_(11) . [Y |-> S]T_(12)) [Y |-> S]T_2 arrow.r.triple [X |-> [Y |-> S']T'_2]([Y |-> S']T'_(12))$，即 $[Y |-> S]((lambda X :: K_(11) . T_(12)) T_2) arrow.r.triple [Y |-> S']([X |-> T'_2]T'_(12))$。#h(1fr) □]

#thm("Lemma", "引理", "30.3.8", [Single-step diamond property of reduction], [归约的单步菱形性质])

#bi[If $S arrow.r.triple T$ and $S arrow.r.triple U$, then there is some type $V$ such that $T arrow.r.triple V$ and $U arrow.r.triple V$. #h(1fr) □][若 $S arrow.r.triple T$ 且 $S arrow.r.triple U$，则存在某个类型 $V$ 使得 $T arrow.r.triple V$ 且 $U arrow.r.triple V$。#h(1fr) □]

#bi[*Proof:* Exercise [Recommended, « « «]. #h(1fr) □][*证明：*练习［推荐，« « «］。#h(1fr) □]

#thm("Lemma", "引理", "30.3.9", [Confluence], [合流性])

#bi[If $S arrow.r.triple"*" thin T$ and $S arrow.r.triple"*" thin U$, then there is some type $V$ such that $T arrow.r.triple"*" thin V$ and $U arrow.r.triple"*" thin V$. #h(1fr) □][若 $S arrow.r.triple"*" thin T$ 且 $S arrow.r.triple"*" thin U$，则存在某个类型 $V$ 使得 $T arrow.r.triple"*" thin V$ 且 $U arrow.r.triple"*" thin V$。#h(1fr) □]

#bi[*Proof:* If we visualize the individual steps of reduction from $S$ to $T$ and from $S$ to $U$ like this,][*证明：*如果把从 $S$ 到 $T$ 与从 $S$ 到 $U$ 的各个归约步骤这样画出来，]

#code("      S\n     / \\\n    :   :\n   T     U")

#bi[then we can repeatedly use Lemma 30.3.8 to tile the interior of the diagram][那么可以反复使用引理 30.3.8 铺满该图的内部，]

#code("      S\n     / \\\n    :   :\n   T     U\n    \\   /\n      V")

#bi[to obtain a large diamond.][得到一个大菱形。]

#bi[The lower edges of this diamond are the required reductions. #h(1fr) □][这个大菱形的下边缘就是所需的归约。#h(1fr) □]

#thm("Proposition", "命题", "30.3.10", "", "")

#bi[If $S arrow.l.triple arrow.r.triple"*" thin T$, then there is some $U$ such that $S arrow.r.triple"*" thin U$ and $T arrow.r.triple"*" thin U$. #h(1fr) □][若 $S arrow.l.triple arrow.r.triple"*" thin T$，则存在某个 $U$ 使得 $S arrow.r.triple"*" thin U$ 且 $T arrow.r.triple"*" thin U$。#h(1fr) □]

#bi[*Proof:* Exercise [« «]. #h(1fr) □][*证明：*练习（« «）。#h(1fr) □]

#bi[This brings us to the crucial observation relating equivalence and reduction: if two types are equivalent, then they share a common reduct.][这就把我们带到等价与归约之间的关键观察：若两个类型等价，则它们有一个共同的归约结果。]

#bi[This gives us the structure we need to prove the inversion properties that follow.][这给出了证明随后各反演性质所需的结构。]

#thm("Corollary", "推论", "30.3.11", "", "")

#bi[If $S equiv T$, then there is some $U$ such that $S arrow.r.triple"*" thin U$ and $T arrow.r.triple"*" thin U$. #h(1fr) □][若 $S equiv T$，则存在某个 $U$ 使得 $S arrow.r.triple"*" thin U$ 且 $T arrow.r.triple"*" thin U$。#h(1fr) □]

#subsec("", [Preservation], [维型性])

#bi[We are now almost ready for the main proof that types are preserved during reduction.][现在我们几乎可以着手证明类型在归约下保持这一主要结果了。]

#bi[The only other thing we need is, as usual, an inversion lemma that, given a typing derivation whose conclusion has a certain shape, tells us about the shape of its subderivations.][像往常一样，唯一还需要的是一个反演引理：给定结论具有某种形状的定型推导，它告诉我们其子推导的形状。]

#bi[This lemma, in turn, depends on a simple observation about parallel reduction.][这个引理又依赖于关于并行归约的一个简单观察。]

#thm("Lemma", "引理", "30.3.12", [Preservation of shapes under reduction], [归约下形状的保持])

#bi[1. If $S_1 -> S_2 arrow.r.triple"*" thin T$, then $T = T_1 -> T_2$ with $S_1 arrow.r.triple"*" thin T_1$ and $S_2 arrow.r.triple"*" thin T_2$.][1. 若 $S_1 -> S_2 arrow.r.triple"*" thin T$，则 $T = T_1 -> T_2$，且 $S_1 arrow.r.triple"*" thin T_1$、$S_2 arrow.r.triple"*" thin T_2$。]

#bi[2. If $forall X :: K_1 . S_2 arrow.r.triple"*" thin T$, then $T = forall X :: K_1 . T_2$ with $S_2 arrow.r.triple"*" thin T_2$. #h(1fr) □][2. 若 $forall X :: K_1 . S_2 arrow.r.triple"*" thin T$，则 $T = forall X :: K_1 . T_2$，且 $S_2 arrow.r.triple"*" thin T_2$。#h(1fr) □]

#bi[*Proof:* Straightforward induction. #h(1fr) □][*证明：*直接归纳。#h(1fr) □]

#thm("Lemma", "引理", "30.3.13", [Inversion], [反演])

#bi[1. If $Gamma tack lambda x : S_1 . s_2 : T_1 -> T_2$, then $T_1 equiv S_1$ and $Gamma, x : S_1 tack s_2 : T_2$. Also, $Gamma tack S_1 :: *$.][1. 若 $Gamma tack lambda x : S_1 . s_2 : T_1 -> T_2$，则 $T_1 equiv S_1$ 且 $Gamma, x : S_1 tack s_2 : T_2$。此外，$Gamma tack S_1 :: *$。]

#bi[2. If $Gamma tack lambda X :: J_1 . s_2 : forall X :: K_1 . T_2$, then $J_1 = K_1$ and $Gamma, X :: J_1 tack s_2 : T_2$. #h(1fr) □][2. 若 $Gamma tack lambda X :: J_1 . s_2 : forall X :: K_1 . T_2$，则 $J_1 = K_1$ 且 $Gamma, X :: J_1 tack s_2 : T_2$。#h(1fr) □]

#bi[*Proof:* For part 1, we prove, by induction, the following slightly more general statement: If $Gamma tack lambda x : S_1 . s_2 : S$ and $S equiv T_1 -> T_2$, then $T_1 equiv S_1$ and $Gamma, x : S_1 tack s_2 : T_2$.][*证明：*对第 1 部分，我们用归纳证明下面略为一般的陈述：若 $Gamma tack lambda x : S_1 . s_2 : S$ 且 $S equiv T_1 -> T_2$，则 $T_1 equiv S_1$ 且 $Gamma, x : S_1 tack s_2 : T_2$。]

#bi[The induction step, rule T-Eq is straightforward.][归纳步（规则 T-Eq）是直接的。]

#bi[The interesting case is the base of the induction, rule T-Abs.][有意思的情形是归纳基（规则 T-Abs）。]

#bi[In this case, $S$ has the form $S_1 -> S_2$, where $Gamma, x : S_1 tack s_2 : S_2$.][此时 $S$ 形如 $S_1 -> S_2$，且 $Gamma, x : S_1 tack s_2 : S_2$。]

#bi[Lemma 30.3.12(1) gives us $T_1 equiv S_1$ and $T_2 equiv S_2$, from which T-Eq gives $Gamma, x : S_1 tack s_2 : T_2$.][引理 30.3.12(1) 给出 $T_1 equiv S_1$ 与 $T_2 equiv S_2$，再由 T-Eq 得 $Gamma, x : S_1 tack s_2 : T_2$。]

#bi[Moreover, the other premise of T-Abs gives us $Gamma tack S_1 :: *$.][此外，T-Abs 的另一前提给出 $Gamma tack S_1 :: *$。]

#bi[Part 2 is similar. #h(1fr) □][第 2 部分类似。#h(1fr) □]

#thm("Theorem", "定理", "30.3.14", [Preservation], [维型性])

#bi[If $Gamma tack t : T$ and $t -> t'$, then $Gamma tack t' : T$. #h(1fr) □][若 $Gamma tack t : T$ 且 $t -> t'$，则 $Gamma tack t' : T$。#h(1fr) □]

#bi[*Proof:* Straightforward induction on typing derivations.][*证明：*对定型推导作直接归纳。]

#bi[The argument is similar to the proof of preservation for the simply typed lambda-calculus with subtyping (15.3.5).][论证类似于带子类型化的简单类型 lambda 演算的维型性证明（15.3.5）。]

#bi[*Case* $"T-Var"$: $t = x$. Can’t happen (there are no evaluation rules for variables).][*情形* $"T-Var"$：$t = x$。不可能发生（变量没有求值规则）。]

#bi[*Case* $"T-Abs"$: $t = lambda x : T_1 . t_2$. Can’t happen ($t$ is already a value).][*情形* $"T-Abs"$：$t = lambda x : T_1 . t_2$。不可能发生（$t$ 已经是值）。]

#bi[*Case* $"T-App"$: $t = t_1 t_2$, $Gamma tack t_1 : T_(11) -> T_(12)$, $Gamma tack t_2 : T_(11)$, and $T = T_(12)$.][*情形* $"T-App"$：$t = t_1 t_2$，$Gamma tack t_1 : T_(11) -> T_(12)$，$Gamma tack t_2 : T_(11)$，且 $T = T_(12)$。]

#bi[From Figure 30-1, we see that there are three rules by which $t -> t'$ can be derived: E-App1, E-App2, and E-AppAbs.][由图 30-1 可见，$t -> t'$ 可由三条规则导出：E-App1、E-App2 与 E-AppAbs。]

#bi[For the first two, the result follows by straightforward use of the induction hypothesis.][前两条规则的情形可直接用归纳假设得到结果。]

#bi[The third is more interesting:][第三条更有意思：]

#bi[*Subcase* $"E-AppAbs"$: $t_1 = lambda x : S_(11) . t_(12)$, $t_2 = v_2$, $t' = [x |-> v_2]t_(12)$.][*子情形* $"E-AppAbs"$：$t_1 = lambda x : S_(11) . t_(12)$，$t_2 = v_2$，$t' = [x |-> v_2]t_(12)$。]

#bi[By Lemma 30.3.13(1), $T_(11) equiv S_(11)$ and $Gamma, x : S_(11) tack t_(12) : T_(12)$.][由引理 30.3.13(1)，$T_(11) equiv S_(11)$ 且 $Gamma, x : S_(11) tack t_(12) : T_(12)$。]

#bi[By T-Eq, $Gamma tack t_2 : S_(11)$.][由 T-Eq，$Gamma tack t_2 : S_(11)$。]

#bi[From this and the substitution lemma (30.3.3), we obtain $Gamma tack t' : T_(12)$.][由此及替换引理（30.3.3）得到 $Gamma tack t' : T_(12)$。]

#bi[*Case* $"T-TAbs"$: $t = lambda X :: K_1 . t_2$. Can’t happen ($t$ is already a value).][*情形* $"T-TAbs"$：$t = lambda X :: K_1 . t_2$。不可能发生（$t$ 已经是值）。]

#bi[*Case* $"T-TApp"$: $t = t_1 [T_2]$, $Gamma tack t_1 : forall X :: K_(11) . T_(12)$, $Gamma tack T_2 :: K_(11)$, $T = [X |-> T_2]T_(12)$.][*情形* $"T-TApp"$：$t = t_1 [T_2]$，$Gamma tack t_1 : forall X :: K_(11) . T_(12)$，$Gamma tack T_2 :: K_(11)$，$T = [X |-> T_2]T_(12)$。]

#bi[Similar to the T-App case, using the type substitution lemma (30.3.4) in place of the term substitution lemma (30.3.3).][与 T-App 情形类似，只是用类型替换引理（30.3.4）代替项替换引理（30.3.3）。]

#bi[*Case* $"T-Eq"$: $Gamma tack t : S$, $S equiv T$, $Gamma tack T :: *$.][*情形* $"T-Eq"$：$Gamma tack t : S$，$S equiv T$，$Gamma tack T :: *$。]

#bi[By the induction hypothesis, $Gamma tack t' : S$. By T-Eq, $Gamma tack t' : T$. #h(1fr) □][由归纳假设 $Gamma tack t' : S$；由 T-Eq，$Gamma tack t' : T$。#h(1fr) □]

#subsec("", [Progress], [可进性])

#bi[Our next task is the progress theorem.][下一个任务是可进性定理。]

#bi[Again, we already have most of what we need for the proof—all that remains is a standard canonical forms lemma that tells us about the shapes of closed values.][同样，证明所需的大部分内容已经具备——剩下的只是一个标准的典范形式引理，它告诉我们闭值的形状。]

#thm("Lemma", "引理", "30.3.15", [Canonical Forms], [典范形式])

#bi[1. If $t$ is a closed value with $tack t : T_1 -> T_2$, then $t$ is an abstraction.][1. 若 $t$ 是闭值且 $tack t : T_1 -> T_2$，则 $t$ 是一个抽象。]

#bi[2. If $t$ is a closed value with $tack t : forall X :: K_1 . T_2$, then $t$ is a type abstraction. #h(1fr) □][2. 若 $t$ 是闭值且 $tack t : forall X :: K_1 . T_2$，则 $t$ 是一个类型抽象。#h(1fr) □]

#bi[*Proof:* The arguments for the two parts are similar; we show just (1).][*证明：*两部分的论证类似；我们只展示 (1)。]

#bi[Since there are only two forms of values, if $t$ is a value and not an abstraction, then it must be a type abstraction.][由于值只有两种形式，若 $t$ 是值而不是抽象，则它必是类型抽象。]

#bi[So suppose (for a contradiction) that it is a type abstraction.][于是（为导出矛盾）假设它是类型抽象。]

#bi[Then the given typing derivation for $tack t : T_1 -> T_2$ must end with a use of T-TAbs followed by a nonempty sequence of uses of T-Eq.][那么给定 $tack t : T_1 -> T_2$ 的定型推导必以一次 T-TAbs 的使用结尾，随后是非空的一串 T-Eq 使用。]

#bi[That is, it must have the following form (eliding kinding premises):][也就是说，它必具有如下形式（省略定类前提）：]

#code("                    ⋮\n  ⊢ t : ∀X::K11.S12      ∀X::K11.S12 ≡ U1\n  ─────────────────────────────────────── (T-Eq)\n                  ⊢ t : U1\n                  ⋮\n  ⊢ t : Un-1             Un-1 ≡ Un\n  ─────────────────────────────────────── (T-Eq)\n                  ⊢ t : Un\n                  Un ≡ T1→T2\n  ─────────────────────────────────────── (T-Eq)\n                  ⊢ t : T1→T2")

#bi[Since type equivalence is transitive, we can collapse all of these uses of equivalence into one and conclude that $forall X :: K_(11) . S_(12) equiv T_1 -> T_2$.][由于类型等价是传递的，我们可以把所有这些等价的使用合并为一次，断定 $forall X :: K_(11) . S_(12) equiv T_1 -> T_2$。]

#bi[Now, by Proposition 30.3.11, there must be some type $U$ such that $forall X :: K_(11) . S_(12) arrow.r.triple"*" thin U$ and $T_1 -> T_2 arrow.r.triple"*" thin U$.][现在由命题 30.3.11，必存在某个类型 $U$ 使得 $forall X :: K_(11) . S_(12) arrow.r.triple"*" thin U$ 且 $T_1 -> T_2 arrow.r.triple"*" thin U$。]

#bi[By Lemma 30.3.12, such a $U$ must have both a quantifier and an arrow as its outermost constructor, a contradiction. #h(1fr) □][由引理 30.3.12，这样的 $U$ 必以量词与箭头同时作为最外层构造子，矛盾。#h(1fr) □]

#thm("Theorem", "定理", "30.3.16", [Progress], [可进性])

#bi[Suppose $t$ is a closed, well-typed term (that is, $tack t : T$ for some $T$). Then either $t$ is a value or else there is some $t'$ with $t -> t'$. #h(1fr) □][设 $t$ 是闭且良类型的项（即对某个 $T$ 有 $tack t : T$）。那么 $t$ 要么是值，要么存在某个 $t'$ 使得 $t -> t'$。#h(1fr) □]

#bi[*Proof:* By induction on typing derivations.][*证明：*对定型推导作归纳。]

#bi[The T-Var case cannot occur, because $t$ is closed.][T-Var 情形不可能出现，因为 $t$ 是闭的。]

#bi[The T-Abs and T-TAbs cases are immediate, since abstractions are values.][T-Abs 与 T-TAbs 情形是直接的，因为抽象是值。]

#bi[The T-Eq case follows directly from the induction hypothesis.][T-Eq 情形直接由归纳假设得到。]

#bi[The remaining cases, for application and type application, are more interesting.][其余情形（应用与类型应用）更有意思。]

#bi[We give just the case for type application; the other is similar.][我们只给出类型应用的情形；另一个类似。]

#bi[*Case* $"T-TApp"$: $t = t_1 [T_2]$, $tack t_1 : forall X :: K_(11) . T_(12)$, $tack T_2 :: K_(11)$.][*情形* $"T-TApp"$：$t = t_1 [T_2]$，$tack t_1 : forall X :: K_(11) . T_(12)$，$tack T_2 :: K_(11)$。]

#bi[By the induction hypothesis, either $t_1$ is a value or else it can make a step of evaluation.][由归纳假设，$t_1$ 要么是值，要么可以走一步求值。]

#bi[If $t_1$ can take a step, then rule E-TApp applies to $t$.][若 $t_1$ 能走一步，则规则 E-TApp 适用于 $t$。]

#bi[If $t_1$ is a value, then the canonical forms lemma (30.3.15) tells us that $t_1$ is a type abstraction, so rule E-TAppTAbs applies to $t$. #h(1fr) □][若 $t_1$ 是值，则典范形式引理（30.3.15）告诉我们 $t_1$ 是类型抽象，故规则 E-TAppTAbs 适用于 $t$。#h(1fr) □]

#bi[#text(weight: "bold")[Exercise 30.3.17 [Recommended, « «]]: Suppose we add to the type equivalence relation the following peculiar rule:][#text(weight: "bold")[练习 30.3.17［推荐，« «］]：假设我们向类型等价关系加入下面这条古怪的规则：]

#rule-box(
  conclusion: (([$T -> T equiv forall X :: *. T$],),),
)

#bi[Which, if any, of the basic properties of the system would fail?][系统的哪些基本性质会失效（如果有的话）？]

#bi[On the other hand, suppose that we add this rule:][另一方面，假设我们加入这条规则：]

#rule-box(
  conclusion: (([$S -> T equiv T -> S$],),),
)

#bi[Now which properties fail, if any? #h(1fr) □][那么哪些性质会失效（如果有的话）？#h(1fr) □]

#subsec("", [Kinding], [定类])

#bi[In the definition of $F_omega$ in Figure 30-1 we took some pains to ensure the wellkindedness of the types we can derive for terms using the rules.][在图 30-1 的 $F_omega$ 定义中，我们费了一番功夫来确保用这些规则能为项导出的类型是良定类的。]

#bi[In particular, T-Abs checks that the type annotation on a lambda-abstraction is well formed before adding it to the context, and T-Eq checks that the type $T$ being attributed to $t$ has kind $*$.][特别是，T-Abs 在把 lambda-抽象上的类型标注加入类型上下文之前，会检查它是良构的；T-Eq 则检查赋予 $t$ 的类型 $T$ 具有种类 $*$。]

#bi[The precise sense in which these checks ensure well-formedness is given by the following proposition.][这些检查在何种确切意义上确保良构性，由下面的命题给出。]

#thm("Definition", "定义", "30.3.18", "", "")

#bi[A context $Gamma$ is said to be well formed if (1) $Gamma$ is empty, or (2) $Gamma = Gamma_1, x : T$ with $Gamma_1$ well formed and $Gamma tack T :: *$, or (3) $Gamma = Gamma_1, X :: K$ with $Gamma_1$ well formed. #h(1fr) □][称类型上下文 $Gamma$ 是良构的，若 (1) $Gamma$ 为空；或 (2) $Gamma = Gamma_1, x : T$，其中 $Gamma_1$ 良构且 $Gamma tack T :: *$；或 (3) $Gamma = Gamma_1, X :: K$，其中 $Gamma_1$ 良构。#h(1fr) □]

#thm("Proposition", "命题", "30.3.19", "", "")

#bi[If $Gamma tack t : T$ and $Gamma$ is well formed, then $Gamma tack T :: *$. #h(1fr) □][若 $Gamma tack t : T$ 且 $Gamma$ 良构，则 $Gamma tack T :: *$。#h(1fr) □]

#bi[*Proof:* Routine induction, using Lemma 30.3.4(1) for the T-TApp case. #h(1fr) □][*证明：*例行归纳，T-TApp 情形使用引理 30.3.4(1)。#h(1fr) □]

#subsec("", [Decidability], [可判定性])

#bi[Space constraints preclude the inclusion in this book of a full proof of decidability for $F_omega$—i.e., a typechecking algorithm and proofs of its soundness, completeness, and termination—but almost all the required ideas are already familiar from the minimal typing algorithm for System $F^(<:)$ in Chapter 28.][篇幅限制使本书无法收录 $F_omega$ 可判定性的完整证明——即一个类型检查算法及其可靠性、完备性与终止性的证明——但几乎所有需要的想法都已从第 28 章 System $F^(<:)$ 的最小定型算法中熟悉了。]

#bi[We begin by observing that the kinding relation is decidable (since its rules are syntax directed).][我们首先观察到定类关系是可判定的（因为其规则是语法导向的）。]

#bi[This is no surprise, since we have seen that kinding is essentially a copy of the simply typed lambda-calculus “one level up.”][这并不奇怪，因为我们已经看到，定类本质上是简单类型 lambda 演算「升一层」的翻版。]

#bi[This assures us that the well-kindedness checks in the typing rules can be implemented effectively.][这保证定型规则中的良定类检查可以被有效地实现。]

#bi[Next, we remove the one non-syntax-directed rule, T-Eq, from the typing relation, just as we removed T-Sub from $F^(<:)$.][接下来，我们从定型关系中删去唯一一条非语法导向的规则 T-Eq，正如先前从 $F^(<:)$ 中删去 T-Sub 一样。]

#bi[We then examine the other rules to see which premises must be generalized in order to account for essential uses of the now-missing T-Eq rule.][然后检查其余规则，看哪些前提必须推广，以顾及现已缺失的 T-Eq 规则的本质性使用。]

#bi[It turns out there are two critical points.][结果发现有两个关键点。]

#bi[1. In the first premise of rules T-App and T-TApp, we may need to use T-Eq to rewrite the type of the left-hand subexpression $t_1$ to bring an arrow or a quantifier to the outside.][1. 在规则 T-App 与 T-TApp 的第一个前提中，我们可能需要用 T-Eq 重写左侧子表达式 $t_1$ 的类型，把一个箭头或量词移到最外层。]

#bi[(For example, if the context associates variable $x$ with type $(lambda X . X -> X) "Nat"$, then the application $x 5$ has type $"Nat"$ only because we can rewrite $x$’s type as $"Nat" -> "Nat"$.)][（例如，若类型上下文把变量 $x$ 与类型 $(lambda X . X -> X) "Nat"$ 关联，那么应用 $x 5$ 具有类型 $"Nat"$ 仅仅是因为我们可以把 $x$ 的类型重写为 $"Nat" -> "Nat"$。）]

#bi[We accomplish this by introducing an analog of the exposure relation from §28.1.][我们通过引入 §28.1 中暴露关系的类似物来做到这一点。]

#bi[Here, rather than promoting $t_1$’s minimal type until it becomes an arrow or quantifier, as appropriate, we reduce it—for example, by repeatedly applying the rules in Figure 30-3 until no more nontrivial reductions are possible.][这里，我们不是把 $t_1$ 的最小类型提升为适当的箭头或量词，而是对它进行归约——例如反复应用图 30-3 的规则，直到不再可能有非平凡归约。]

#bi[To be sure that this process will terminate, we need to show that our reduction rules are normalizing.][为了确信该过程会终止，我们需要证明归约规则是规范化的。]

#bi[Of course, on ill-kinded terms, reduction will not be normalizing, since the syntax of types in $F_omega$ includes all the primitives we need to encode divergent terms such as omega (page 65).][当然，对于非良定类的项，归约不会规范化，因为 $F_omega$ 的类型语法包含了编码 $omega$（第 65 页）这类发散项所需的全部基本构造。]

#bi[Fortunately, it follows from Proposition 30.3.19 that, as long as we start with a well-formed context (and perform appropriate kind-checks as we go along to ensure that any annotation we put into the context is well kinded), we need to deal only with well-kinded terms, and for these it is possible to show (by adapting the technique of Chapter 12, for example) that reduction always leads to a unique normal form.][幸运的是，由命题 30.3.19 可知，只要从良构的类型上下文出发（并在过程中执行适当的种类检查，以确保放入上下文的任何标注都是良定类的），我们只需处理良定类的项；而对这类项可以证明（例如通过改造第 12 章的技术）归约总能到达唯一的范式。]

#bi[2. In the second premise of T-App, we may need to use equivalence to match the type $T_2$ calculated for $t_2$ with the left-hand side $T_(11)$ of the arrow type of $t_1$.][2. 在 T-App 的第二个前提中，我们可能需要用等价来把为 $t_2$ 算出的类型 $T_2$ 与 $t_1$ 的箭头类型左侧 $T_(11)$ 匹配起来。]

#bi[An algorithmic variant of this rule will therefore include an equivalence check between $T_2$ and $T_(11)$.][因此该规则的算法变体会包含 $T_2$ 与 $T_(11)$ 之间的等价检查。]

#bi[This check can be implemented, for example, by reducing both $T_2$ and $T_(11)$ to their respective normal forms and then testing whether these are identical (modulo the names of bound variables).][这个检查可以实现为：把 $T_2$ 与 $T_(11)$ 分别归约到各自的范式，然后检验二者是否相同（模去约束变量的名字）。]

#bi[#text(weight: "bold")[Exercise 30.3.20 [« « « «]]: Implement a typechecker for $F_omega$ based on these ideas, using the purefsub checker as a starting point. #h(1fr) □][#text(weight: "bold")[练习 30.3.20 [« « « «]]：基于这些想法为 $F_omega$ 实现一个类型检查器，以 purefsub 检查器为起点。#h(1fr) □]

#sec("30.4", [Fragments of $F_omega$], [$F_omega$ 的片段])

#bi[Intuitively, it is clear that both $lambda arrow$ and System F are contained in $F_omega$.][直观上很清楚，$lambda arrow$ 与 System F 都包含在 $F_omega$ 中。]

#bi[We can make this intuition precise by defining a hierarchy of systems, $F_1$, $F_2$, $F_3$, etc., whose limit is $F_omega$.][我们可以通过定义系统层级 $F_1$、$F_2$、$F_3$ 等（其极限是 $F_omega$）来精确表达这一直觉。]

#thm("Definition", "定义", "30.4.1", "", "")

#bi[In System $F_1$, the only kind is $*$ and no quantification ($forall$) or abstraction ($lambda$) over types is permitted.][在系统 $F_1$ 中，唯一的种类是 $*$，不允许对类型进行量化（$forall$）或抽象（$lambda$）。]

#bi[The remaining systems are defined with reference to a hierarchy of kinds at level $i$, defined as follows:][其余系统参照第 $i$ 层的种类层级定义如下：]

$ K_1 &= emptyset \
  K_(i+1) &= {*} union {J arrow.r.double K | J in K_i "and" K in K_(i+1)} \
  K_omega &= union.big_(1 <= i) K_i $

#bi[In System $F_2$, we still have only kind $*$ and no lambda-abstraction at the level of types, but we allow quantification over proper types (of kind $*$).][在系统 $F_2$ 中，我们仍只有种类 $*$，且类型层面没有 lambda-抽象，但允许对真类型（种类为 $*$）量化。]

#bi[In $F_3$, we allow quantification over type operators (i.e., we can write type expressions of the form $forall X :: K . T$, where $K in K_3$) and introduce abstraction over proper types (i.e., we consider type expressions of the form $lambda X :: *. T$, giving them kinds like $* arrow.r.double *$).][在 $F_3$ 中，我们允许对类型算子量化（即可以写形如 $forall X :: K . T$ 的类型表达式，其中 $K in K_3$），并引入对真类型的抽象（即考虑形如 $lambda X :: *. T$ 的类型表达式，赋予它们 $* arrow.r.double *$ 之类的种类）。]

#bi[In general, $F_(i+1)$ permits quantification over types with kinds in $K_(i+1)$ and abstraction over types with kinds in $K_i$. #h(1fr) □][一般地，$F_(i+1)$ 允许对种类属于 $K_(i+1)$ 的类型量化，并允许对种类属于 $K_i$ 的类型抽象。#h(1fr) □]

#bi[$F_1$ is just our simply typed lambda-calculus, $lambda arrow$.][$F_1$ 就是我们的简单类型 lambda 演算 $lambda arrow$。]

#bi[Its definition is superficially more complicated than Figure 9-1 because it includes kinding and type equivalence relations, but these are both trivial: every syntactically well formed type is also well kinded, with kind $*$, and the only type equivalent to a type $T$ is $T$ itself.][其定义表面上比图 9-1 复杂，因为它包含定类关系与类型等价关系；但这两者都是平凡的：每个语法上良构的类型也都是良定类的，种类为 $*$；而与类型 $T$ 等价的唯一类型就是 $T$ 本身。]

#bi[$F_2$ is our System F; its position in this hierarchy is the reason why it is often called the second-order lambda-calculus.][$F_2$ 就是我们的 System F；它在这一层级中的位置，正是它常被称为二阶 lambda 演算的原因。]

#bi[$F_3$ is the first system where the kinding and type equivalence relations become non-degenerate.][$F_3$ 是定类关系与类型等价关系首次变得非退化的系统。]

#bi[Interestingly, all the programs in this book live in $F_3$.][有趣的是，本书中的所有程序都生活在 $F_3$ 中。]

#bi[(Strictly speaking, the type operators Object and Class in Chapter 32 are in $F_4$, since their argument is a type operator of kind $(* arrow.r.double *) arrow.r.double *$, but we could just as well treat these two as abbreviation mechanisms of the metalanguage rather than fullfledged expressions of the calculus, as we did with Pair before Chapter 29, since in the examples using Object and Class we do not need to quantify over types of this kind.)][（严格来说，第 32 章的类型算子 Object 与 Class 属于 $F_4$，因为它们的参数是种类为 $(* arrow.r.double *) arrow.r.double *$ 的类型算子；但我们完全可以把这两个算子当作元语言的缩写机制，而非演算的完整表达式，就像第 29 章之前对待 Pair 那样，因为在用到 Object 与 Class 的例子中，我们不需要对这种种类的类型量化。）]

#bi[On the other hand, restricting our programming language to $F_3$ instead of using full $F_omega$ does not actually simplify things very much, in terms of either implementation difficulty or metatheoretic intricacy, since the key mechanisms of type operator abstraction and type equivalence are already present at this level.][另一方面，把编程语言限制在 $F_3$ 而不使用完整的 $F_omega$，其实并不会在实现难度或元理论复杂性上简化多少，因为类型算子抽象与类型等价这两个关键机制在这一层已经具备。]

#bi[#text(weight: "bold")[Exercise 30.4.2 [« « « « 3]]: Are there any useful programs that can be written in $F_4$ but not $F_3$? #h(1fr) □][#text(weight: "bold")[练习 30.4.2 [« « « « 3]]：是否存在一些有用的程序，可以在 $F_4$ 中写而在 $F_3$ 中不能写？#h(1fr) □]

#sec("30.5", [Going Further: Dependent Types], [进一步：依赖类型])

#bi[Much of this book has been concerned with formalizing abstraction mechanisms of various sorts.][本书的很大一部分都在把各种抽象机制形式化。]

#bi[In the simply typed lambda-calculus, we formalized the operation of taking a term and abstracting out a subterm, yielding a function that can later be instantiated by applying it to different terms.][在简单类型 lambda 演算中，我们把「取一个项并抽象出某个子项」这一操作形式化，得到一个函数，稍后可以通过把它应用于不同的项来实例化。]

#bi[In System F, we considered the operation of taking a term and abstracting out a type, yielding a term that can be instantiated by applying it to various types.][在 System F 中，我们考虑了「取一个项并抽象出一个类型」的操作，得到一个可以通过应用于各种类型来实例化的项。]

#bi[In $lambda_omega$, we recapitulated the mechanisms of the simply typed lambda-calculus “one level up,” taking a type and abstracting out a subexpression to obtain a type operator that can later be instantiated by applying it to different types.][在 $lambda_omega$ 中，我们在「升一层」的位置重述了简单类型 lambda 演算的机制：取一个类型并抽象出某个子表达式，得到一个类型算子，稍后可以通过把它应用于不同的类型来实例化。]

#bi[A convenient way of thinking of all these forms of abstraction is in terms of families of expressions, indexed by other expressions.][思考所有这些抽象形式的一个方便方式，是把它们看作由其他表达式索引的表达式族。]

#bi[An ordinary lambda-abstraction $lambda x : T_1 . t_2$ is a family of terms $[x |-> s]t_1$ indexed by terms $s$.][普通的 lambda-抽象 $lambda x : T_1 . t_2$ 是由项 $s$ 索引的项族 $[x |-> s]t_1$。]

#bi[Similarly, a type abstraction $lambda X :: K_1 . t_2$ is a family of terms indexed by types, and a type operator is a family of types indexed by types.][类似地，类型抽象 $lambda X :: K_1 . t_2$ 是由类型索引的项族，而类型算子是由类型索引的类型族。]

#bi[$lambda x : T_1 . t_2$ — a family of terms indexed by terms][$lambda x : T_1 . t_2$——由项索引的项族]

#bi[$lambda X :: K_1 . t_2$ — a family of terms indexed by types][$lambda X :: K_1 . t_2$——由类型索引的项族]

#bi[$lambda X :: K_1 . T_2$ — a family of types indexed by types.][$lambda X :: K_1 . T_2$——由类型索引的类型族。]

#bi[Looking at this list, it is clear that there is one possibility that we have not considered yet: families of types indexed by terms.][看这份清单，显然还有一种可能尚未考虑：由项索引的类型族。]

#bi[This form of abstraction has also been studied extensively, under the rubric of dependent types.][这种抽象形式也已被广泛研究，名目是依赖类型。]

#bi[Dependent types offer a degree of precision in describing program behaviors that goes far beyond the other typing features we have seen.][依赖类型在描述程序行为方面提供的精确度，远远超出我们已经见过的其他定型特性。]

#bi[As a simple example of this, suppose we have a built-in type FloatList with the usual associated operations:][作为一个简单例子，假设有一个内建类型 FloatList 及其通常的关联操作：]

#code("nil   : FloatList\ncons  : Float → FloatList → FloatList\nhd    : FloatList → Float\ntl    : FloatList → FloatList\nisnil : FloatList → Bool")

#bi[In a language with dependent types, we can refine the simple type FloatList to a family of types $"FloatList" n$—the types of lists with $n$ elements.][在带依赖类型的语言中，我们可以把简单类型 FloatList 细化为类型族 $"FloatList" n$——即含 $n$ 个元素的表的类型。]

#bi[To take advantage of this refinement, we sharpen the types of the basic list operations.][为利用这一细化，我们锐化基本表操作的类型。]

#bi[To begin with, we give the constant nil type $"FloatList" 0$.][首先，给常量 nil 赋予类型 $"FloatList" 0$。]

#bi[To give more accurate types to the rest of the operations, we need to refine the notation for function types to express the dependency between their arguments and the types of their results.][为给其余操作更准确的类型，我们需要细化函数类型的记法，以表达参数与结果类型之间的依赖。]

#bi[For example, the type of cons should be roughly “a function that takes a Float and a list of length $n$ and returns a list of length $n+1$.”][例如，cons 的类型大致应是「一个接受 Float 与长度为 $n$ 的表、返回长度为 $n+1$ 的表的函数」。]

#bi[If we make the binding of $n$ explicit by providing it as an initial argument, this description becomes “a function that takes a number $n$, a Float, and a list of length $n$, and returns a list of length $"succ" n$.”][如果把 $n$ 的绑定显式化，把它作为第一个参数提供，这一描述就变成「一个接受数 $n$、一个 Float 与一个长度为 $n$ 的表，并返回长度为 $"succ" n$ 的表的函数」。]

#bi[That is, what we need to capture in the type is the dependency between the value of the first argument ($n$) and the types of the third argument ($"FloatList" n$) and the result ($"FloatList" ("succ" n)$).][也就是说，类型中需要刻画的是第一个参数的值（$n$）与第三个参数的类型（$"FloatList" n$）以及结果类型（$"FloatList" ("succ" n)$）之间的依赖。]

#bi[We accomplish this by binding a name to the first argument, writing $Pi n : "Nat" . dots$ instead of $"Nat" -> dots$.][我们通过给第一个参数绑定一个名字来做到这一点：写 $Pi n : "Nat" . dots$ 而不是 $"Nat" -> dots$。]

#bi[The types of cons and the other list operations then become][cons 与其他表操作的类型于是成为]

#code("nil  : FloatList 0\ncons : Πn:Nat. Float → FloatList n → FloatList (succ n)\nhd   : Πn:Nat. FloatList (succ n) → Float\ntl   : Πn:Nat. FloatList (succ n) → FloatList n.")

#bi[The types of nil, cons, and tl tell us exactly how many elements are in their results, while hd and tl demand non-empty lists as arguments.][nil、cons 与 tl 的类型精确告诉我们其结果中有多少个元素，而 hd 与 tl 要求参数是非空表。]

#bi[Also, note that we don’t need isnil any more, since we can tell whether an element of $"FloatList" n$ is nil just by testing whether $n$ is $0$.][另外注意，我们不再需要 isnil，因为只需检验 $n$ 是否为 $0$，就能判断 $"FloatList" n$ 的元素是否为 nil。]

#bi[Dependent function types of the form $Pi x : T_1 . T_2$ are a more precise form of arrow types $T_1 -> T_2$, where we bind a variable $x$ representing the function’s argument so that we can mention it in the result type $T_2$.][形如 $Pi x : T_1 . T_2$ 的依赖函数类型是箭头类型 $T_1 -> T_2$ 的一种更精确形式：我们绑定一个表示函数参数的变量 $x$，以便在结果类型 $T_2$ 中提到它。]

#bi[In the degenerate case, when $T_2$ does not mention $x$, we write $Pi x : T_1 . T_2$ as $T_1 -> T_2$.][在退化情形，即 $T_2$ 不提及 $x$ 时，我们把 $Pi x : T_1 . T_2$ 写作 $T_1 -> T_2$。]

#bi[Of course, we can also define new terms with dependent function types.][当然，我们也可以用依赖函数类型定义新的项。]

#bi[For example, the function][例如，函数]

#code("consthree = λn:Nat. λf:Float. λl:FloatList n.\n  cons (succ(succ n)) f\n    (cons (succ n) f\n      (cons n f l));")

#bi[which prepends three copies of its second argument ($f$) at the front of its third argument ($l$), has type][它把第二个参数（$f$）的三份副本前插到第三个参数（$l$）的前面，具有类型]

#bi[$Pi n : "Nat" . "Float" -> "FloatList" n -> "FloatList" ("succ"("succ"("succ" n)))$.][$Pi n : "Nat" . "Float" -> "FloatList" n -> "FloatList" ("succ"("succ"("succ" n)))$。]

#bi[Note that the first argument to each of the three calls to cons is different, reflecting the different lengths of their list arguments.][注意，三次调用 cons 时的第一个参数各不相同，反映了其表参数的不同长度。]

#bi[There is an extensive literature on dependent types in computer science and logic.][计算机科学与逻辑学中关于依赖类型的文献非常丰富。]

#bi[Some good starting points are Smith, Nordström, and Petersson (1990), Thompson (1991), Luo (1994), and Hofmann (1997).][一些好的起点是 Smith、Nordström 与 Petersson（1990），Thompson（1991），Luo（1994）以及 Hofmann（1997）。]

#bi[#text(weight: "bold")[Exercise 30.5.1 [« «]]: Fixing the type of the elements of lists to be Float keeps the example simple, but we can generalize it to lists of an arbitrary type $T$ using ordinary type operators.][#text(weight: "bold")[练习 30.5.1 [« «]]：把表元素的类型固定为 Float 使例子保持简单，但我们可以用普通类型算子把它推广到任意类型 $T$ 的表。]

#bi[Show how to do this. #h(1fr) □][请说明如何做到这一点。#h(1fr) □]

#bi[Continuing along the same lines, we can build higher-level list-manipulating functions with similarly refined types.][沿着同样的思路，我们可以构造具有类似精细类型的高层表操作函数。]

#bi[For example, we can write a sorting function whose type,][例如，我们可以写一个排序函数，其类型]

#code("sort : Πn:Nat. FloatList n → FloatList n,")

#bi[tells us that it returns a list of the same length as its input.][告诉我们它返回与输入长度相同的表。]

#bi[Indeed, by further refining the type families involved, we can even write a sort function whose type tells us that the list it returns is always sorted.][事实上，通过进一步细化所涉及的类型族，我们甚至可以写出一个排序函数，其类型告诉我们它返回的表总是有序的。]

#bi[Checking that this sort function actually belongs to this type will then amount to proving that it meets its specification!][检查这个排序函数确实属于该类型，就相当于证明它满足其规约！]

#bi[Such examples conjure up an alluring picture of a world in which programs are correct by construction, where a program’s type tells us everything we want to know about its behavior and an “ok” from the typechecker gives us complete confidence that the program behaves as we expect.][这类例子唤起一幅诱人的图景：一个程序按构造即正确的世界——程序的类型告诉我们关于其行为想知道的一切，而类型检查器的一声「ok」让我们完全确信程序会如预期运行。]

#bi[This vision is related to the idea of programming by “extracting the computational content” from a proof that a specification is satisfiable.][这一愿景与「从规格可满足性的证明中提取计算内容」来编程的想法相关。]

#bi[The key observation is that a constructive proof of a theorem of the form “For every $x$ there exists a $y$ such that $P$” can be viewed as a function mapping $x$ to $y$, together with some evidence (which is computationally inessential—i.e., of interest only to the typechecker) that this function has the property $P$.][关键观察是：形如「对每个 $x$，存在一个 $y$ 使得 $P$」的定理的构造性证明，可以看作把 $x$ 映射到 $y$ 的函数，连同该函数具有性质 $P$ 的某种证据（它在计算上无关紧要——即只对类型检查器有意义）。]

#bi[These ideas have been pursued by researchers in the Nuprl (Constable et al., 1986), LEGO (Luo and Pollack, 1992; Pollack, 1994) and Coq (Paulin-Mohring, 1989) projects, among others.][这些想法已在 Nuprl（Constable et al., 1986）、LEGO（Luo and Pollack, 1992; Pollack, 1994）与 Coq（Paulin-Mohring, 1989）等项目中得到了发展。]

#bi[Unfortunately, the power of dependent types is a two-edged sword.][不幸的是，依赖类型的能力是一把双刃剑。]

#bi[Blurring the distinction between checking types and carrying out proofs of arbitrary theorems does not magically make theorem proving simple—on the contrary, it makes typechecking computationally intractable!][模糊类型检查与执行任意定理证明之间的区分，并不会神奇地使定理证明变简单——恰恰相反，它使类型检查在计算上变得棘手！]

#bi[Mathematicians working with mechanical proof assistants do not just type in a theorem, press a button, and sit back to wait for a Yes or No: they spend significant effort writing proof scripts and tactics to guide the tool in constructing and verifying a proof.][使用机械证明助手工作的数学家并不是输入一个定理、按一个按钮，然后坐等「是」或「否」：他们要花费大量精力编写证明脚本与策略，引导工具构造并验证证明。]

#bi[If we carry the idea of correctness by construction to its limit, programmers should expect to expend similar amounts of effort annotating programs with hints and explanations to guide the typechecker.][如果把「按构造即正确」的想法推到极限，程序员就应预期花费类似的精力，用提示与解释标注程序，以引导类型检查器。]

#bi[For certain critical programming tasks, this degree of effort may be justified, but for day-to-day programming it is almost certainly too costly.][对某些关键编程任务，这种程度的努力也许是值得的；但对日常编程而言，几乎可以肯定代价太高。]

#bi[Nonetheless, there have been several attempts to use dependent types in the design of practical programming languges, including Russell (Donahue and Demers, 1985; Hook, 1984), Cayenne (Augustsson, 1998), Dependent ML (Xi and Pfenning, 1998, 1999), Dependently Typed Assembly Language (Xi and Harper, 2001), and the shape types of Jay and Sekanina (1997).][尽管如此，已有若干尝试把依赖类型用于实际程序设计语言的设计，包括 Russell（Donahue and Demers, 1985; Hook, 1984）、Cayenne（Augustsson, 1998）、Dependent ML（Xi and Pfenning, 1998, 1999）、Dependently Typed Assembly Language（Xi and Harper, 2001），以及 Jay 与 Sekanina（1997）的形状类型。]

#bi[The trend in these languages is toward restricting the power of dependent types in various ways, obtaining more tractable systems, for which typechecking can be better automated.][这些语言的趋势是以各种方式限制依赖类型的能力，得到更易处理的系统，使类型检查能更好地自动化。]

#bi[For example, in the languages of Xi et al., dependent types are used only for static elimination of run-time bounds checking on array accesses; the “theorem proving” problems generated during typechecking in these languages are just systems of linear constraints, for which good automatic procedures exist.][例如，在 Xi 等人的语言中，依赖类型只用于静态消除数组访问的运行时边界检查；这些语言在类型检查过程中产生的「定理证明」问题只是线性约束系统，已有良好的自动求解过程。]

#bi[One area where dependent types have a long history of influence on programming languages is in the design of module systems that incorporate mechanisms for tracking sharing between inter-module dependencies.][依赖类型对程序设计语言有长期影响的一个领域，是设计带有跟踪模块间依赖共享之机制的模块系统。]

#bi[Landmarks in this area include Pebble (Burstall and Lampson, 1984), MacQueen (1986), Mitchell and Harper (1988), Harper et al. (1990), and Harper and Stone (2000).][这一领域的里程碑包括 Pebble（Burstall and Lampson, 1984）、MacQueen（1986）、Mitchell and Harper（1988）、Harper et al.（1990）以及 Harper and Stone（2000）。]

#bi[Recent papers in this area have adopted the technical device of singleton kinds, in which module dependency is tracked at the level of kinds instead of types (e.g., Stone and Harper, 2000; Crary, 2000; also see Hayashi, 1991; Aspinall, 1994).][该领域近期的论文采用了单例种类这一技术装置，其中模块依赖在种类层面而非类型层面被跟踪（例如 Stone and Harper, 2000; Crary, 2000；另见 Hayashi, 1991; Aspinall, 1994）。]

#bi[The combination of dependent types with subtyping was first considered by Cardelli (1988b), and has been further developed and generalized by Aspinall (1994), Pfenning (1993b), Aspinall and Compagnoni (2001), Chen and Longo (1996), and Zwanenburg (1999).][依赖类型与子类型化的结合最早由 Cardelli（1988b）考虑，后由 Aspinall（1994）、Pfenning（1993b）、Aspinall and Compagnoni（2001）、Chen and Longo（1996）与 Zwanenburg（1999）进一步发展与推广。]

#bi[Another important application of dependent types in computer science is in building proof assistants and automated theorem provers.][依赖类型在计算机科学中的另一个重要应用是构建证明助手与自动定理证明器。]

#bi[In particular, simple type systems with dependent types are often called logical frameworks.][特别是，带依赖类型的简单类型系统常被称为逻辑框架。]

#bi[The most famous of these is the pure simply typed calculus with dependent types, LF (Harper, Honsell, and Plotkin, 1992).][其中最著名的是带依赖类型的纯简单类型演算 LF（Harper, Honsell, and Plotkin, 1992）。]

#bi[LF and its relatives, in particular the calculus of constructions (Coquand and Huet, 1988; Luo, 1994), have formed the basis for a long line of theorem proving environments, including AutoMath (de Bruijn, 1980), NuPRL (Constable et al., 1986), LEGO (Luo and Pollack, 1992; Pollack, 1994), Coq (Barras et al., 1997), ALF (Magnusson and Nordström, 1994), and ELF (Pfenning, 1994).][LF 及其相关系统，特别是构造演算（Coquand and Huet, 1988; Luo, 1994），构成了一系列定理证明环境的基础，包括 AutoMath（de Bruijn, 1980）、NuPRL（Constable et al., 1986）、LEGO（Luo and Pollack, 1992; Pollack, 1994）、Coq（Barras et al., 1997）、ALF（Magnusson and Nordström, 1994）与 ELF（Pfenning, 1994）。]

#bi[Pfenning (1996) surveys this area in more depth.][Pfenning（1996）对该领域作了更深入的综述。]

#bi[The four forms of abstraction discussed earlier in this section are neatly summarized by the following diagram, known as the Barendregt cube:][本节前面讨论的四种抽象形式，由下面这张称为 Barendregt 立方体的图简洁地汇总：]

#code("   λω --------- Fω --------- CC\n   |             |             |\n   |             |             |\n   λ→ ---------- F ---------- LF")

#bi[All the systems of the cube include ordinary term abstraction.][立方体中的所有系统都包含普通的项抽象。]

#bi[The top face represents systems with polymorphism (families of terms indexed by types), the back face systems with type operators, and the right face systems with dependent types.][顶面表示带多态的系统（由类型索引的项族），背面表示带类型算子的系统，右面表示带依赖类型的系统。]

#bi[In the far right corner is the calculus of constructions, containing all four forms of abstraction.][最右角是构造演算，包含全部四种抽象形式。]

#bi[The other corner that we have mentioned above is LF, the simply typed lambda-calculus with dependent types.][我们上面提到的另一个角是 LF，即带依赖类型的简单类型 lambda 演算。]

#bi[All the systems of the Barendregt cube, and many others, can be presented as instances of the general framework of pure type systems (Terlouw, 1989; Berardi, 1988; Barendregt, 1991, 1992; Jutting, McKinna, and Pollack, 1994; McKinna and Pollack, 1993; Pollack, 1994).][Barendregt 立方体的所有系统以及许多其他系统，都可呈现为纯类型系统这一一般框架的实例（Terlouw, 1989; Berardi, 1988; Barendregt, 1991, 1992; Jutting, McKinna, and Pollack, 1994; McKinna and Pollack, 1993; Pollack, 1994）。]
