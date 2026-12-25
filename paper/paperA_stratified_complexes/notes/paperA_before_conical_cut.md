---
title: Branch-, Homologically and Homotopically Stratified Simplicial Complexes
author: Yu-Wei Huang\thanks{l28071504@gs.ncku.edu.tw}
date: \today
documentclass: article
header-includes: |
    ```{=latex}
    \usepackage{fullpage}

    \usepackage{amsthm}

    \theoremstyle{plain}
    \newtheorem{theorem}{Theorem}[section]
    \newtheorem{proposition}[theorem]{Proposition}
    \newtheorem{lemma}[theorem]{Lemma}
    \newtheorem{corollary}[theorem]{Corollary}
    \newtheorem{conjecture}[theorem]{Conjecture}

    \theoremstyle{definition}
    \newtheorem{definition}[theorem]{Definition}
    \newtheorem{example}[theorem]{Example}

    \theoremstyle{remark}
    \newtheorem{remark}[theorem]{Remark}
    ```

abstract: |
    We introduce local transport properties of combinatorial stratifications of simplicial complexes and prove that they are hereditary to links. We give an algorithm that refines any partition to such a stratification, prove that its output is canonical and, with connected strata, coarsest at the branch, homology and homotopy levels.
...


# Introduction

A stratification of a space is usually required to satisfy two kinds of conditions: conditions on the strata, such as being manifolds of a given dimension, and conditions on how the strata fit together near each other, such as the Whitney conditions, local cone-likeness [@siebenmann1972], conical stratification [@lurieHA, Def. A.5.5], or the fibration condition on homotopy links of homotopically stratified sets [@quinn1988].

Stratifications have also been computed. The canonical stratification of Goresky–MacPherson [@goreskymacpherson1983] and the intrinsic homology stratifications of Rourke–Sanderson [@rourkesanderson1999] are determined by local homology, and Nanda [@nanda2020] and Asai–Shah [@asaishah] computed them for regular CW and simplicial complexes. These algorithms find the strata: they group points by the local homology $H_*(X,X-x)$ of the whole link, which must be locally constant along a stratum, and they grade strata by dimension. What they do not address is the second kind of condition, how a stratum meets each stratum above it: through how many branches, and whether these branches are carried consistently along the lower stratum.

Our motivation is to stratify spaces computationally with this relation between strata as the main object. Triangulated spaces are the natural input, but the conditions of the first paragraph are stated for topological spaces, through neighborhoods, homotopy links or tubular structures, and there is no developed combinatorial theory of them. Three problems arise. First, to state conditions on how strata meet, one pair of strata at a time, as finite checks on the links of simplices. Second, to know that such conditions pass to links, so that the link of a simplex is again a stratified complex of the same kind, as a conical chart is again conically stratified. Third, to construct, for a triangulated space and a partition of it, for instance by marked subcomplexes, a canonical refinement that satisfies the conditions, and to know when it is the coarsest one.

In this paper we focus on how strata meet: on conditions that compare a stratum with each stratum above it through the links of simplices, with no condition on the strata themselves, on how such conditions behave under passing to links, and on computing refinements of a partition that satisfy them.

The paper is organized as follows. Section 2 defines combinatorial stratifications and their labellings, the coarsest stratified refinement of a partition, paths and path homotopy, and the relation to the geometric realization. Section 3 studies links, labelled links, fibres and branches, transport classes and the local transport properties and their relation to conical structures, and interprets them in the realization. Section 4 gives the algorithm and its canonicity, and compares the result with intrinsic stratifications. Section 5 collects open questions.

# Combinatorial Stratification

We work with stratifications of a simplicial complex rather than of a topological space. A triangulable space is replaced by an abstract simplicial complex, and a stratification by a partition of its simplices into pieces that represent the strata. The simplicial complex provides the underlying combinatorial structure, and the conditions on how strata fit together, the transport properties of the next section, are finite checks on the links of simplices.

We use the face poset of the complex in two ways. Its Alexandrov topology, in which the open sets are the up-sets, gives closures, connectedness and paths without passing to the geometric realization; every simplex has a smallest open neighborhood, its set of cofaces. Its order complex is the barycentric subdivision, through which the link of a simplex is related to its neighborhood in the realization. Both are compared with the realization at the end of this section and in the next.

## Definition and conventions

Throughout, $K$ is a **locally finite** abstract simplicial complex, meaning that every vertex belongs to only finitely many simplices, and we identify $K$ with the poset of all its simplices ordered by inclusion, **including the empty simplex** $\varnothing$, which is the least element. Nonempty simplices are called **proper**. We equip $K$ with the poset (Alexandrov) topology in which the open sets are the up-sets. Thus
$$
U_\sigma=\{\tau\in K\mid \sigma\subseteq\tau\}
$$
is the smallest open neighborhood of $\sigma$, and the closure of $A\subseteq K$ is its down-set
$$
\overline A=\{\rho\in K\mid \rho\subseteq\sigma\text{ for some }\sigma\in A\}.
$$

Local finiteness is equivalent to the finiteness of $U_\sigma$ for every proper simplex $\sigma$, since every coface of $\sigma$ contains a fixed vertex of $\sigma$; only $U_\varnothing=K$ is large. Consequently every strictly increasing chain $\sigma_0\subsetneq\sigma_1\subsetneq\cdots$ is finite, since from its first proper element on it lies in a finite set $U_{\sigma_i}$. Strata, defined next, may be infinite, and $K$ need not be finite-dimensional.

::: {#def:strat .definition name="Combinatorial stratification"}
A partition $\mathcal S=\{S_i\}_{i\in I}$ of the proper simplices $K\setminus\{\varnothing\}$, whose elements are called **strata**, is a **combinatorial stratification** if it satisfies

- **Frontier condition:** For any two strata $S_i,S_j\in\mathcal S$, if $S_i\cap\overline{S_j}\neq\varnothing$, then $S_i\subseteq\overline{S_j}$.

The **frontier order** is the relation $S_i\leq S_j$ if $S_i\subseteq\overline{S_j}$.
:::

Every proper simplex has the neighborhood $U_\sigma$, which meets only finitely many strata, so $\mathcal S$ is locally finite automatically. Strata are not required to be connected: a stratum may consist of several pieces that are incident to the other strata in the same way. Nor is any condition placed on the strata themselves, such as being manifolds, since it is irrelevant to how strata fit together; branching and singularities inside a stratum are allowed, and conditions such as manifold or homology manifold strata can be added separately when they are needed.

A stratification partitions the proper simplices only. To treat the empty simplex uniformly, we adjoin it as an extra piece: the **augmented stratification** is
$$
\mathcal S^+=\mathcal S\sqcup\bigl\{\{\varnothing\}\bigr\},
$$
and $\{\varnothing\}$ is called the **improper stratum**, written $\varnothing$ when no confusion arises. The elements of $\mathcal S$ are the (proper) strata. Since $\varnothing$ is a face of every simplex, the improper stratum lies in the closure of every stratum, and the frontier condition holds for $\mathcal S^+$ as well; we use the frontier order on $\mathcal S^+$, in which the improper stratum is the least element. The improper stratum is invisible in the geometric realization, where $\operatorname{int}\varnothing$ is empty.

Closures are down-sets, so they contain $\varnothing$: for every $A\neq\varnothing$, the closure $\overline A$ meets the improper stratum. Consequently the closure of a stratum is a union of pieces of $\mathcal S^+$, not of $\mathcal S$; by the frontier condition,
$$
\overline S=\bigsqcup_{R\in\mathcal S^+,\ R\leq S}R .
$$
Whenever closures are decomposed into strata, the decomposition is taken in $\mathcal S^+$.

::: {.proposition name="The frontier order is a partial order"}
The frontier order $\leq$ is a partial order on $\mathcal S$, and on $\mathcal S^+$, where the improper stratum is the least element.
:::

**Proof.**
Reflexivity holds since $S\subseteq\overline S$, and transitivity since closure is monotone and idempotent: $S\subseteq\overline R\subseteq\overline T$ for $S\leq R\leq T$. For antisymmetry, let $S\leq R$ and $R\leq S$ with $S\neq R$, so that $S\cap R=\varnothing$. Starting from $\sigma_0\in S$, choose alternately $\sigma_1\in R$, $\sigma_2\in S$, $\ldots$ with $\sigma_i\subsetneq\sigma_{i+1}$, which is possible because each simplex of one stratum is a face of a simplex of the other, and the inclusions are strict because the strata are disjoint. This infinite strictly increasing chain contradicts local finiteness. $\square$

::: {.remark name="Infinite chains"}
The proof of antisymmetry uses local finiteness only to exclude infinite strictly increasing chains of simplices; it holds as well when $K$ is finite-dimensional, locally finite or not. Some such hypothesis is needed. Let $K$ be the infinite simplex, whose simplices are all finite subsets of $\mathbb N$, and let $S$ and $R$ consist of the simplices with an even and an odd number of vertices. Every simplex of either is a face of a simplex of the other, so $S\subseteq\overline R$ and $R\subseteq\overline S$; the frontier condition holds, but $S\leq R\leq S$ with $S\neq R$. The alternating chain of the proof is $\{0\}\subsetneq\{0,1\}\subsetneq\{0,1,2\}\subsetneq\cdots$.
:::

::: {#cor:lc .corollary name="Strata are locally closed"}
Every stratum $S\in\mathcal S^+$ is locally closed in the poset topology of $K$, that is, $\overline S\setminus S$ is closed.
:::

**Proof.**
By the frontier condition, $\overline S\setminus S$ is the union of the strata $R<S$ in $\mathcal S^+$, and by antisymmetry each $\overline R$ is disjoint from $S$. So $\overline S\setminus S=\bigcup_{R<S}\overline R$ is a union of down-sets, hence closed. $\square$

## Stratifications as labellings

::: {#def:labelled-complex .definition name="Labelled complex"}
A **labelling** of a simplicial complex $L$ is an order-preserving map $f:L\setminus\{\varnothing\}\to P$ to a poset $P$, and $(L,f)$ is then a **labelled complex**. The **augmentation** of $f$ is
$$
f^+:L\longrightarrow P^+=P\sqcup\{\varnothing\},\qquad f^+|_{L\setminus\{\varnothing\}}=f,\quad f^+(\varnothing)=\varnothing,
$$
where $P^+$ is $P$ with a new least element $\varnothing$ adjoined. The **fibre partition** $\mathcal S_f$ is the partition of $L\setminus\{\varnothing\}$ into the nonempty fibres $f^{-1}(p)$, and its augmentation $\mathcal S_f^+=\mathcal S_f\sqcup\bigl\{\{\varnothing\}\bigr\}$ is the fibre partition of $f^+$.
:::

A stratification labels the simplices by their strata. By abuse of notation, we write
$$
\mathcal S:K\setminus\{\varnothing\}\longrightarrow\mathcal S,
\qquad
\mathcal S^+:K\longrightarrow\mathcal S^+
$$
for its **label functions**, where $\mathcal S(\sigma)$ is the stratum containing the proper simplex $\sigma$, and $\mathcal S^+$ extends $\mathcal S$ by $\mathcal S^+(\varnothing)=\varnothing$, the improper stratum. By the next lemma, $\mathcal S$ is a labelling with augmentation $\mathcal S^+$, so $(K,\mathcal S)$ is a labelled complex whose fibre partition is the stratification $\mathcal S$.

::: {#lem:monotone .lemma name="Strata are monotone along faces"}
Let $\mathcal S$ be a combinatorial stratification of $K$. If $\sigma\subseteq\tau$ in $K$, then $\mathcal S^+(\sigma)\leq \mathcal S^+(\tau)$ in $\mathcal S^+$.
:::

**Proof.**
$\sigma\in\overline{\{\tau\}}\subseteq\overline{\mathcal S^+(\tau)}$, so $\mathcal S^+(\sigma)$ meets $\overline{\mathcal S^+(\tau)}$, and the frontier condition for $\mathcal S^+$ gives $\mathcal S^+(\sigma)\leq\mathcal S^+(\tau)$. $\square$

Conversely, a stratification can be recovered from a labelling whose fibre partition it is, provided the labelling is open in the following sense.

::: {.definition name="Open labelling"}
A labelling $f:K\setminus\{\varnothing\}\to P$ is **open** if it preserves up-sets onto its image: $f(U)$ is an up-set of $f(K\setminus\{\varnothing\})$ for every up-set $U\subseteq K\setminus\{\varnothing\}$.
:::

Since every up-set is a union of the minimal neighborhoods $U_\sigma$, and $f(U_\sigma)\subseteq\{q\mid q\geq f(\sigma)\}$ by monotonicity, $f$ is open if and only if
$$
f(U_\sigma)=\{q\in f(K\setminus\{\varnothing\})\mid q\geq f(\sigma)\}
\qquad\text{for every proper simplex }\sigma,
$$
that is, every label above $f(\sigma)$ is attained on a coface of $\sigma$. In the poset topologies, labellings are exactly the continuous maps, and open labellings are the continuous maps that are open onto their image. (Openness into $P$ itself would also require the image to be an up-set of $P$, which is not needed.)

::: {#prop:labellings .proposition name="Stratifications as labellings"}
If $f:K\setminus\{\varnothing\}\to P$ is an open labelling, then $\mathcal S_f$ is a combinatorial stratification, and $f$ induces an isomorphism of posets from $(\mathcal S_f,\leq)$, with the frontier order, onto the image $f(K\setminus\{\varnothing\})$. Every combinatorial stratification $\mathcal S$ arises in this way, from the label map $\sigma\mapsto\mathcal S(\sigma)$.
:::

**Proof.**
Let $X=f^{-1}(p)$ and $Y=f^{-1}(q)$. If some simplex of $X$ is a face of one of $Y$, then $p\leq q$ by monotonicity, and by openness every simplex of $X$ is a face of a simplex labelled $q$; so $X\subseteq\overline Y$. Thus the frontier condition holds and $X\leq Y\iff p\leq q$, so $p\mapsto f^{-1}(p)$ is an isomorphism from the image onto $(\mathcal S_f,\leq)$. Conversely, the label map of a stratification is order-preserving by Lemma \ref{lem:monotone}, its fibres are the strata, and it is open, since $\mathcal S(\sigma)\leq T$ means that $\sigma$ is a face of a simplex of $T$. $\square$

The same holds for augmentations. If $f$ is open, then $\mathcal S_f^+$ is the augmented stratification of $\mathcal S_f$, and $f^+$ induces an isomorphism from $(\mathcal S_f^+,\leq)$ onto $f(K\setminus\{\varnothing\})^+$, since $f^+$ only adds the fibre $\{\varnothing\}$ over the new least element. For a stratification, the label functions are therefore an open labelling and its augmentation, with fibre partitions $\mathcal S$ and $\mathcal S^+$, so using one symbol for the partition and for its labelling loses nothing.

A labelling that is not open, or a partition that is not a stratification, can always be refined to a stratification, and there is a best way to do so. A partition $\mathcal R$ **refines** a partition $\mathcal P$ if every piece of $\mathcal R$ lies in a piece of $\mathcal P$. The **join** of a family of partitions is the finest partition that each of them refines; its pieces are the classes of the equivalence relation generated by "lying in a common piece of some member".

::: {#prop:csr .proposition name="Coarsest stratified refinement"}
Let $\mathcal P$ be a partition of $K\setminus\{\varnothing\}$.

1. The join of any family of combinatorial stratifications refining $\mathcal P$ is a combinatorial stratification refining $\mathcal P$. If every member has connected strata, so does the join.
2. Consequently there is a coarsest combinatorial stratification $\mathcal P^\natural$ refining $\mathcal P$, and a coarsest combinatorial stratification $\mathcal P^{c}$ with connected strata refining $\mathcal P$.
3. $\mathcal P$ is a stratification if and only if $\mathcal P^\natural=\mathcal P$. The partition $\pi_0\mathcal P$ into the connected components of the pieces of $\mathcal P$ is a stratification if and only if $\mathcal P^{c}=\pi_0\mathcal P$.
:::

**Proof.**
(1) Let $\{\mathcal R_i\}$ be the family and $\mathcal R$ its join. Each piece of $\mathcal R$ is a union of pieces of the $\mathcal R_i$ lying in one piece of $\mathcal P$, so $\mathcal R$ refines $\mathcal P$. Let $X,Y\in\mathcal R$ with $X\cap\overline Y\neq\varnothing$.

First, if a piece $C\subseteq X$ of some $\mathcal R_i$ meets $\overline Y$, then $C\subseteq\overline Y$. Indeed, pick $\gamma\in C$ and $\eta\in Y$ with $\gamma\subseteq \eta$, and let $D$ be the piece of $\mathcal R_i$ containing $\eta$. Then $D\subseteq Y$, because $\mathcal R_i$ refines $\mathcal R$, and $C\cap\overline D\ni \gamma$, so $C\subseteq\overline D\subseteq\overline Y$ by the frontier condition for $\mathcal R_i$.

Now $X$ meets $\overline Y$, so some member piece $C_0\subseteq X$ does, and $C_0\subseteq\overline Y$. By the definition of the join, $X$ is an equivalence class of the relation generated by lying in a common member piece. So every $x\in X$ lies in a member piece $C_k$ for which there is a finite sequence $C_0,C_1,\ldots,C_k$ of member pieces with $C_{j}\cap C_{j+1}\neq\varnothing$; all of them lie in $X$. This chain is a chain of overlaps, not a path in the poset topology, so no connectedness of $X$ is used. Inductively, $C_{j+1}$ meets $C_j\subseteq\overline Y$, so $C_{j+1}\subseteq\overline Y$. Hence $X\subseteq\overline Y$. If all member pieces are connected, each piece of $\mathcal R$ is a union of connected sets chained by nonempty intersections, hence connected.

(2) The partition into single simplices is a stratification with connected strata refining $\mathcal P$, so the families in (1) are nonempty, and their joins are the coarsest members.

(3) The first statement is clear. A stratification with connected strata refining $\mathcal P$ refines $\pi_0\mathcal P$, so if $\pi_0\mathcal P$ is a stratification, it is the coarsest such. $\square$

For a stratification $\mathcal S$, we have $\mathcal S^\natural=\mathcal S$, while $\mathcal S^{c}$ refines the partition $\pi_0\mathcal S$ into the components of the strata and can be strictly finer. Openness is not inherited by components: labelled links of a stratification are open, but splitting their fibres into components can violate the frontier condition, and the coarsest connected refinement then splits further (Example \ref{ex:frontier-links}). Under the local frontier property, $\mathcal S^{c}=\pi_0\mathcal S$ (Theorem \ref{thm:linkreg}).

## Paths and path homotopy

Paths in $K$ move between incident simplices, so they live in the face poset rather than in a geometric space. They play the role of continuous paths in the Alexandrov topology: this section defines paths and their homotopies, shows that connectedness coincides with path-connectedness, and assembles the homotopy classes into a groupoid. The next subsection shows that these classes agree with the classes of continuous paths in the geometric realization.

::: {.definition name="Path"}
A **path** in an abstract simplicial complex $K$ is a finite sequence of proper simplices
$$
p=(\sigma_0,\sigma_1,\ldots,\sigma_n)
$$
such that, for every $0\leq i<n$, the two consecutive simplices are incident; that is,
$$
\sigma_i\subseteq\sigma_{i+1}
\quad\text{or}\quad
\sigma_{i+1}\subseteq\sigma_i .
$$
The initial simplex $\sigma_0$ and terminal simplex $\sigma_n$ are called the **endpoints** of the path. A step with $\sigma_i\subsetneq\sigma_{i+1}$ is called **ascending**, a step with $\sigma_i\supsetneq\sigma_{i+1}$ is called **descending**, and a step with $\sigma_i=\sigma_{i+1}$ is called **stationary**. A path lies **in** a subset $A\subseteq K$ if all its simplices belong to $A$.

If $p=(\sigma_0,\ldots,\sigma_n)$ and $q=(\tau_0,\ldots,\tau_m)$ satisfy $\sigma_n=\tau_0$, their **concatenation** is
$$
p*q=(\sigma_0,\ldots,\sigma_n,\tau_1,\ldots,\tau_m),
$$
and the **reverse** of $p$ is $\bar p=(\sigma_n,\ldots,\sigma_0)$.
:::

Paths avoid $\varnothing$ by definition; otherwise every two simplices would be joined through the least element $\varnothing$, and every path class would be trivial.

::: {#lem:pathconn .lemma name="Connectedness implies path-connectedness"}
If a set $S$ of proper simplices of $K$ is connected in the poset topology, then $S$ is path-connected: any two simplices of $S$ are joined by a path in $S$.
:::

**Proof.**
Fix $\sigma_0\in S$ and let $A$ be the set of simplices of $S$ joined to $\sigma_0$ by a path in $S$. For $\sigma\in S$, every $\tau\in U_\sigma\cap S$ contains $\sigma$, so $(\sigma,\tau)$ is a path in $S$; hence $U_\sigma\cap S$ lies in $A$ if $\sigma\in A$ and in $S\setminus A$ if $\sigma\notin A$. Thus $A$ and $S\setminus A$ are open in $S$, and $A=S$ since $A\ni\sigma_0$ is nonempty and $S$ is connected. $\square$

So the simplices of a connected set are linked by the order: any two are joined by a chain of comparable simplices. An order-preserving map sends comparable simplices to comparable elements, hence paths to paths, and so it maps connected sets to connected sets.

::: {.definition name="Path homotopy"}
Two paths $p$ and $q$ with the same endpoints are **homotopic**, denoted by $p\simeq q$, if there exists a finite sequence of paths
$$
p=p_0,p_1,\ldots,p_m=q
$$
such that each $p_{j+1}$ is obtained from $p_j$ by one of the following **elementary moves** or its inverse:

1. **Duplication removal:** replace a subpath $(\sigma_i,\sigma_{i+1})$ with $\sigma_i=\sigma_{i+1}$ by $(\sigma_i)$.
2. **Face insertion:** replace a subpath $(\sigma_i,\sigma_{i+1})$ by $(\sigma_i,\sigma',\sigma_{i+1})$.

Each elementary move is required to produce a valid path.

The **homotopy class** of $p$ is denoted by $[p]_{\simeq}$.
:::

::: {.proposition name="Path groupoid"}
Let $A\subseteq K$. Concatenation of paths induces a well-defined composition of homotopy classes of paths in $A$, where homotopies run through paths in $A$,
$$
[q]_{\simeq}\cdot[p]_{\simeq}=[p*q]_{\simeq},
$$
and with this composition the proper simplices of $A$ and the homotopy classes of paths in $A$ between them form a groupoid, denoted by $\Pi(A)$. The identity at $\sigma$ is the class of the one-element path $(\sigma)$, and the inverse of $[p]_{\simeq}$ is $[\bar p]_{\simeq}$.
:::

**Proof.**
An elementary move applied inside $p$ or inside $q$ is an elementary move applied inside $p*q$, so composition is well defined on classes. Concatenation is associative on the nose, and $(\sigma)$ is a two-sided unit.

For inverses, it suffices to treat a single step. Let $(\sigma,\tau)$ be a path in $A$, so $\sigma$ and $\tau$ are comparable. Then
$$
(\sigma,\tau)*(\tau,\sigma)=(\sigma,\tau,\sigma)\simeq(\sigma,\sigma)\simeq(\sigma),
$$
where the first move deletes $\tau$ (the inverse of a face insertion: $\{\sigma,\tau,\sigma\}$ is a chain) and the second is a duplication removal. For a general path $p$, the reverse $\bar p$ is cancelled step by step from the middle of $p*\bar p$. Every move used stays in $A$. $\square$

## Relation to the geometric realization

Everything so far is purely combinatorial. We now record how it corresponds to the geometric realization $|K|$. For $\sigma\in K$, let $\operatorname{int}\sigma\subseteq|K|$ denote the open simplex, with $\operatorname{int}\varnothing=\varnothing$, so that $|K|$ is the disjoint union of the open proper simplices. For $A\subseteq K$, put
$$
|A|^\circ=\bigcup_{\sigma\in A}\operatorname{int}\sigma\subseteq|K|.
$$

::: {#prop:closure .proposition name="Closure and connectedness in the realization"}
Let $A\subseteq K$.

1. The topological closure of $|A|^\circ$ in $|K|$ is $|\overline A|^\circ$, where $\overline A$ is the closure in the poset topology.
2. If $A$ consists of proper simplices, then $A$ is connected in the poset topology if and only if $|A|^\circ$ is connected.

Consequently, a partition $\mathcal S$ of $K\setminus\{\varnothing\}$ is a combinatorial stratification if and only if $\{|S|^\circ\}_{S\in\mathcal S}$ is a partition of $|K|$ satisfying the topological frontier condition, and the two frontier orders agree. Moreover, the components of a stratum $S$ correspond to the components of $|S|^\circ$.
:::

**Proof.**
(1) The closure of $\operatorname{int}\sigma$ in $|K|$ is the closed simplex $|\sigma|$, which is the union of $\operatorname{int}\rho$ over the faces $\rho\subseteq\sigma$. Since $K$ is locally finite, the closed simplices form a locally finite family of closed sets in $|K|$, and the union of a locally finite family of closed sets is closed. Hence the closure of a union of open simplices is the union of their closures, so
$$
\overline{|A|^\circ}=\bigcup_{\sigma\in A}|\sigma|=\bigcup_{\rho\in\overline A}\operatorname{int}\rho=|\overline A|^\circ .
$$

(2) Suppose $A$ is connected in the poset topology. By Lemma \ref{lem:pathconn} it is path-connected, so any two of its simplices are joined by a path in $A$. For consecutive simplices $\rho\subseteq\tau$ of such a path, $\operatorname{int}\rho\cup\operatorname{int}\tau$ is connected, because $\operatorname{int}\tau$ is connected and $\operatorname{int}\rho\subseteq\overline{\operatorname{int}\tau}$. Hence $|A|^\circ$ is a chain of connected sets with consecutive members meeting in closure, and is connected.

Conversely, suppose $A=A_1\sqcup A_2$ with $A_1,A_2$ nonempty and open in $A$. Openness in the poset topology means that no simplex of $A_1$ is comparable with a simplex of $A_2$: if $\rho\subseteq\tau$ with $\rho\in A_1$, then $\tau\in U_\rho\cap A\subseteq A_1$, and similarly for $A_2$. By (1),
$$
\overline{|A_1|^\circ}\cap|A_2|^\circ=|\overline{A_1}\cap A_2|^\circ=\varnothing,
$$
since a simplex of $A_2$ lying below a simplex of $A_1$ would be comparable with it. Symmetrically $|A_1|^\circ\cap\overline{|A_2|^\circ}=\varnothing$, so $|A|^\circ$ is the union of two nonempty separated sets and is disconnected.

The final statement follows: by (1), $|S_i|^\circ\cap\overline{|S_j|^\circ}=|S_i\cap\overline{S_j}|^\circ$ and $|S_i|^\circ\subseteq\overline{|S_j|^\circ}$ if and only if $S_i\subseteq\overline{S_j}$. For the components, let $C$ be a component of a stratum $S$. Then $|C|^\circ$ is connected by (2), and $C$ and $S\setminus C$ are open in $S$, so by the converse part of the proof of (2), $|C|^\circ$ and $|S\setminus C|^\circ$ are separated. Hence $|C|^\circ$ is a component of $|S|^\circ$. $\square$

Thus a combinatorial stratification is the same thing as a stratification of the polyhedron $|K|$ into unions of open simplices satisfying the frontier condition. To compare paths with continuous paths, we use the barycentric subdivision.

::: {#def:sd .definition name="Barycentric subdivision"}
Let $K$ be an abstract simplicial complex. Its **barycentric subdivision** $\operatorname{sd}K$ is the abstract simplicial complex whose vertices are the proper simplices of $K$ and whose simplices are the strictly increasing chains of proper simplices,
$$
\operatorname{sd}K
=
\left\{
\{\sigma_0,\ldots,\sigma_n\}
\;\middle|\;
\sigma_0\subsetneq\cdots\subsetneq\sigma_n
\right\}.
$$
For $A\subseteq K$, the chains of proper simplices of $A$ form a subcomplex $\operatorname{sd}A\subseteq\operatorname{sd}K$, since a subset of a chain is a chain.
:::

Sending the vertex $\sigma$ of $\operatorname{sd}K$ to the barycenter $\hat\sigma$ of $\operatorname{int}\sigma$ and extending linearly identifies $|\operatorname{sd}K|$ with $|K|$. Under this identification, a path in $A$ is exactly an edge path in $\operatorname{sd}A$, possibly with stationary edges.

::: {#prop:paths .proposition name="Combinatorial and topological path classes"}
Let $A\subseteq K$. Then
$$
\Pi(A)\;\cong\;\Pi_1\bigl(|\operatorname{sd}A|\bigr)\big|_{\{\hat\sigma\,:\,\sigma\in A\}},
$$
the fundamental groupoid of the realization of $\operatorname{sd}A$, restricted to the barycenters $\hat\sigma$ of the simplices of $A$.
:::

**Proof.**
Paths in $A$ are the edge paths in $\operatorname{sd}A$, possibly with stationary edges. Duplication removal is the removal of a stationary edge, and face insertion replaces an edge $(\sigma_i,\sigma_{i+1})$ by two edges $(\sigma_i,\sigma'),(\sigma',\sigma_{i+1})$ with $\{\sigma_i,\sigma',\sigma_{i+1}\}$ a simplex of $\operatorname{sd}A$. These are exactly the generating relations of the edge-path groupoid of a simplicial complex, which is isomorphic to the fundamental groupoid of its realization on the vertices [@spanier1966, §3.6]. $\square$

::: {#prop:retract .proposition name="Locally closed sets in the realization"}
If $A\subseteq K$ is locally closed, then $|\operatorname{sd}A|$ is a deformation retract of $|A|^\circ$, fixing $|\operatorname{sd}A|$ pointwise. Hence $\Pi(A)$ is isomorphic to the fundamental groupoid of $|A|^\circ$ restricted to the barycenters of the simplices of $A$; this applies to every proper stratum. If $A'\subseteq A$ is also locally closed, then $|\operatorname{sd}A'|\subseteq|\operatorname{sd}A|$ is a homotopy equivalence if and only if $|A'|^\circ\subseteq|A|^\circ$ is.
:::

**Proof.**
Let $C=\overline A$, and let $D=C\setminus A$, which is closed under faces since $A$ is open in $C$. Then $|C|\setminus|D|=|A|^\circ$, since every point of $|C|$ lies in the interior of exactly one simplex of $C$. In $\operatorname{sd}C$, the chains in $D$ and the chains in $A$ span the full subcomplexes $\operatorname{sd}D$ and $\operatorname{sd}A$, and every chain of $C$ is a chain in $D$ followed by a chain in $A$, because $D$ is a down-set of $C$. So every point of $|C|\setminus|D|$ is uniquely $(1-t)x+ty$ with $x\in|\operatorname{sd}D|$, $y\in|\operatorname{sd}A|$ and $0<t\leq1$, where $x$ is irrelevant for $t=1$, and $\bigl((1-t)x+ty,u\bigr)\mapsto(1-t_u)x+t_uy$ with $t_u=t+u(1-t)$, $u\in[0,1]$, is a deformation retraction of $|A|^\circ$ onto $|\operatorname{sd}A|$. It fixes $|\operatorname{sd}A|$ pointwise, in particular the barycenters, so the inclusion $|\operatorname{sd}A|\subseteq|A|^\circ$ induces an isomorphism of fundamental groupoids restricted to the barycenters. If $A'\subseteq A$ is also locally closed, the inclusions $|\operatorname{sd}A'|\subseteq|\operatorname{sd}A|\subseteq|A|^\circ$ and $|\operatorname{sd}A'|\subseteq|A'|^\circ\subseteq|A|^\circ$ agree, so $|\operatorname{sd}A'|\subseteq|\operatorname{sd}A|$ is a homotopy equivalence if and only if $|A'|^\circ\subseteq|A|^\circ$ is. $\square$

# Local Structure

This section studies the neighborhood of a single simplex. Everything is combinatorial until the last subsection, which interprets the results in the geometric realization.

## Simplicial links

We recall standard facts about simplicial links.

::: {.definition name="Simplicial link"}
Let $\sigma$ be a simplex of an abstract simplicial complex $K$. The **link** of $\sigma$ in $K$ is
$$
\operatorname{lk}_K(\sigma)
=
\left\{
\tau\in K
\;\middle|\;
\tau\cap\sigma=\varnothing,\;
\tau\cup\sigma\in K
\right\}.
$$
:::

The link is again an abstract simplicial complex containing the empty simplex: $\varnothing\cup\sigma=\sigma\in K$, and if $\rho\subseteq\tau\in\operatorname{lk}_K(\sigma)$, then $\rho\cap\sigma=\varnothing$ and $\rho\cup\sigma\subseteq\tau\cup\sigma\in K$. Since $K$ is locally finite, $\operatorname{lk}_K(\sigma)$ is finite for proper $\sigma$: every simplex of the link is contained in a coface of $\sigma$, and $\sigma$ has finitely many cofaces.

::: {#prop:composition .proposition name="Composition of simplicial links"}
Let $K$ be an abstract simplicial complex, and let $\sigma,\tau\in K$ be simplices such that
$$
\sigma\cap\tau=\varnothing,
\qquad
\sigma\cup\tau\in K.
$$
Then
$$
\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(\tau)
=
\operatorname{lk}_K(\sigma\cup\tau).
$$
:::

**Proof.**
A simplex $\rho$ lies in the left-hand side if and only if $\rho\cap\sigma=\varnothing$, $\rho\cup\sigma\in K$, $\rho\cap\tau=\varnothing$ and $(\rho\cup\tau)\cap\sigma=\varnothing$, $\rho\cup\tau\cup\sigma\in K$. Since $\sigma\cap\tau=\varnothing$ and $K$ is closed under subsets, this says exactly that $\rho\cap(\sigma\cup\tau)=\varnothing$ and $\rho\cup\sigma\cup\tau\in K$. $\square$

In the barycentric subdivision (Definition \ref{def:sd}), the link of a vertex splits into the simplices below and above it [@kozlov2008, §2.1].

::: {#prop:lkdec .proposition name="Link decomposition in barycentric subdivision"}
Let $\sigma$ be a proper simplex of $K$, regarded as a vertex of $\operatorname{sd}K$. Then
$$
\operatorname{lk}_{\operatorname{sd}K}(\sigma)
\cong
\operatorname{sd}(\partial\sigma)
*
\operatorname{sd}(\operatorname{lk}_K(\sigma)).
$$
:::

**Proof.**
A simplex of $\operatorname{lk}_{\operatorname{sd}K}(\sigma)$ is a chain of proper simplices that stays a chain when $\sigma$ is added, that is, a chain in $P_-(\sigma)\sqcup P_+(\sigma)$, where $P_-(\sigma)=\{\rho\mid\varnothing\neq\rho\subsetneq\sigma\}$ and $P_+(\sigma)=\{\tau\mid\sigma\subsetneq\tau\}$. Every element of $P_-(\sigma)$ lies below every element of $P_+(\sigma)$, so these chains are the joins of a chain in each, and $\operatorname{lk}_{\operatorname{sd}K}(\sigma)\cong\Delta(P_-(\sigma))*\Delta(P_+(\sigma))$. Here $P_-(\sigma)$ is the face poset of $\partial\sigma$, and $\tau\mapsto\tau\setminus\sigma$ is an order isomorphism from $P_+(\sigma)$ onto the proper simplices of $\operatorname{lk}_K(\sigma)$, with inverse $\eta\mapsto\sigma\cup\eta$. $\square$

In particular, the strictly increasing paths $\sigma\subsetneq\sigma_1\subsetneq\cdots\subsetneq\sigma_n$ starting at $\sigma$ correspond to the simplices $\{\sigma_1\setminus\sigma,\ldots,\sigma_n\setminus\sigma\}$ of $\operatorname{sd}(\operatorname{lk}_K(\sigma))$.

## Labelled links

The stratification restricts to every link. This is the combinatorial form of the slice of a conical neighborhood. Among the simplices above $\sigma$, some stay in the stratum of $\sigma$; they give the directions along the stratum.

::: {#def:tangential .definition name="Tangential link"}
Let $\sigma\in K$ and $S=\mathcal S^+(\sigma)$. The closure $\overline S$ is a subcomplex of $K$, although $S$ itself need not be. The **tangential link** of $\sigma$ is the link of $\sigma$ in this subcomplex,
$$
\operatorname{lk}^{\parallel}(\sigma)=\operatorname{lk}_{\overline S}(\sigma).
$$
:::

::: {#cor:tangential .corollary name="The tangential link stays in the stratum"}
Let $\sigma\in K$ and $S=\mathcal S^+(\sigma)$. Then
$$
\operatorname{lk}^{\parallel}(\sigma)=\{\tau\in\operatorname{lk}_K(\sigma)\mid \mathcal S^+(\sigma\cup\tau)=S\}.
$$
In particular, $\operatorname{lk}^{\parallel}(\sigma)$ is a subcomplex of $\operatorname{lk}_K(\sigma)$, and its complement in $\operatorname{lk}_K(\sigma)$ is closed under cofaces.
:::

**Proof.**
Let $\tau\in\operatorname{lk}_K(\sigma)$. If $\mathcal S^+(\sigma\cup\tau)=S$, then $\sigma\cup\tau\in\overline S$. Conversely, if $\sigma\cup\tau\in\overline S$, then $\mathcal S^+(\sigma\cup\tau)$ meets $\overline S$, so $\mathcal S^+(\sigma\cup\tau)\leq S$ by the frontier condition; and $\mathcal S^+(\sigma\cup\tau)\geq \mathcal S^+(\sigma)=S$ by Lemma \ref{lem:monotone}. By antisymmetry, $\mathcal S^+(\sigma\cup\tau)=S$. The link of a simplex in a subcomplex is a subcomplex of its link in $K$, and the complement of a subcomplex is closed under cofaces. $\square$

So, although a stratum is not a subcomplex, nothing in $\overline S\setminus S$ lies above $\sigma$: the tangential link records the directions in which one can move from $\sigma$ while staying in $\mathcal S^+(\sigma)$. If $\sigma$ is a maximal simplex of its stratum, then $\operatorname{lk}^{\parallel}(\sigma)=\{\varnothing\}$. In general $\operatorname{lk}^{\parallel}(\sigma)$ need not be a sphere, since branching inside a stratum is allowed.

Labelled complexes (Definition \ref{def:labelled-complex}) restrict to links in the same way.

::: {#def:labelled-link .definition name="Labelled link"}
Let $(L,f)$ be a labelled complex and $\tau\in L$. The **labelled link** of $\tau$ is $\operatorname{lk}_L(\tau)$ with the labelling $f_\tau(\rho)=f(\tau\cup\rho)$ of its proper simplices. For $(K,\mathcal S)$ and $\sigma\in K$ this is
$$
\mathcal S_\sigma:\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}\longrightarrow\mathcal S,
\qquad
\tau\longmapsto \mathcal S(\sigma\cup\tau).
$$
:::

The map $\tau\mapsto\sigma\cup\tau$ is an isomorphism of posets from the proper simplices of $\operatorname{lk}_K(\sigma)$ onto the proper cofaces $U_\sigma\setminus\{\sigma\}$ of $\sigma$, and under it $\mathcal S_\sigma$ is the restriction of $\mathcal S$ to $U_\sigma\setminus\{\sigma\}$. The empty simplex of the link, which would correspond to $\sigma$ itself, is not labelled. The tangential part is mapped to the stratum of $\sigma$: for proper $\sigma$, Corollary \ref{cor:tangential} gives $\mathcal S_\sigma^{-1}(\mathcal S(\sigma))=\operatorname{lk}^{\parallel}(\sigma)\setminus\{\varnothing\}$, and every other proper simplex of the link is mapped to a stratum strictly above $\mathcal S(\sigma)$. For $\sigma=\varnothing$, the labelled link is the stratification itself, $\mathcal S_\varnothing=\mathcal S$. As with $\mathcal S$, we use $\mathcal S_\sigma$ both for the label function and for the link labelled by it.

::: {#lem:labels .lemma name="Labels in the link"}
Let $\sigma\in K$.

1. $\mathcal S_\sigma$ is monotone: $\rho\subseteq\tau$ implies $\mathcal S_\sigma(\rho)\leq \mathcal S_\sigma(\tau)$.
2. $\mathcal S_\sigma(\tau)\geq \mathcal S^+(\sigma)$ for every proper $\tau\in\operatorname{lk}_K(\sigma)$.
3. $\mathcal S_\sigma$ is open: if $\tau\in\operatorname{lk}_K(\sigma)$ is proper and $T\geq \mathcal S_\sigma(\tau)$ is a label of the link, then $\mathcal S_\sigma(\rho)=T$ for some $\rho\supseteq\tau$ in $\operatorname{lk}_K(\sigma)$.
:::

**Proof.**
(1) $\rho\subseteq\tau$ gives $\sigma\cup\rho\subseteq\sigma\cup\tau$, and Lemma \ref{lem:monotone} applies. (2) follows from $\sigma\subseteq\sigma\cup\tau$. (3) Since $\mathcal S(\sigma\cup\tau)\leq T$, the frontier condition gives $\sigma\cup\tau\in\overline T$, so $\sigma\cup\tau\subseteq\eta$ for some $\eta\in T$; put $\rho=\eta\setminus\sigma$. $\square$

::: {#cor:link-strat .corollary name="Labelled links are stratifications"}
For every $\sigma\in K$, the nonempty fibres of $\mathcal S_\sigma$ form a combinatorial stratification of $\operatorname{lk}_K(\sigma)$, the **link stratification**. Its frontier order is the frontier order of $\mathcal S$ restricted to the labels that occur, which are strata $T\geq \mathcal S(\sigma)$.
:::

**Proof.**
By (1) and (3) of Lemma \ref{lem:labels}, $\mathcal S_\sigma$ is an open labelling of the link. Apply Proposition \ref{prop:labellings}. $\square$

::: {#prop:link-hered .proposition name="Labelled links are hereditary"}
Let $\sigma\in K$ and $\tau\in\operatorname{lk}_K(\sigma)$. Under the identification
$\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(\tau)=\operatorname{lk}_K(\sigma\cup\tau)$ of Proposition \ref{prop:composition},
$$
(\mathcal S_\sigma)_\tau=\mathcal S_{\sigma\cup\tau}.
$$
:::

**Proof.**
For $\rho\in\operatorname{lk}_K(\sigma\cup\tau)$,
$$
(\mathcal S_\sigma)_\tau(\rho)=\mathcal S_\sigma(\tau\cup\rho)=\mathcal S(\sigma\cup\tau\cup\rho)=\mathcal S_{\sigma\cup\tau}(\rho).
\qquad\square
$$

Thus taking the labelled link of a labelled link is again taking a labelled link. This is the combinatorial form of the statement that the link of a point in a link is a link of the space.

The strata of the link stratification, the fibres, are often disconnected even when the strata of $\mathcal S$ are connected. Their components are the local branches.

::: {#def:branches .definition name="Fibres and branches"}
Let $\sigma\in K$ and $T\in\mathcal S$ with $T>\mathcal S^+(\sigma)$. The **fibre** of $T$ at $\sigma$ is
$$
F_\sigma(T)=\mathcal S_\sigma^{-1}(T)=\{\tau\in\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}\mid \mathcal S(\sigma\cup\tau)=T\},
$$
and a **branch** of $T$ at $\sigma$ is a connected component of $F_\sigma(T)$ in the poset topology of $\operatorname{lk}_K(\sigma)$. We write $\pi_0F_\sigma(T)$ for the set of branches of $T$ at $\sigma$.

The **link partition** $\pi_0\mathcal S_\sigma$ is the partition of $\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}$ into the connected components of the fibres $\mathcal S_\sigma^{-1}(T)$, for all $T\in\mathcal S$.
:::

The fibre over $\mathcal S^+(\sigma)$ is the tangential link with $\varnothing$ removed, and its components are the pieces of $\pi_0\mathcal S_\sigma$ over $\mathcal S^+(\sigma)$; for $T>\mathcal S^+(\sigma)$ the pieces of $\pi_0\mathcal S_\sigma$ over $T$ are exactly the branches of $T$ at $\sigma$. For $\sigma=\varnothing$, the fibre $\mathcal S_\varnothing^{-1}(T)$ is the stratum $T$ itself, so $\pi_0F_\varnothing(T)=\pi_0(T)$ is the set of components of $T$, and $\pi_0\mathcal S_\varnothing=\pi_0\mathcal S$ is the partition into components of strata.

The link partition is a partition into connected pieces with a monotone labelling, but it need not satisfy the frontier condition in $\operatorname{lk}_K(\sigma)$, even when $\mathcal S$ does.

::: {#ex:frontier-links .example name="A link partition that violates the frontier condition"}
Let $v$ be a vertex whose link $\operatorname{lk}_K(v)$ is the complex with vertices $a,b,c,d$, edges $ab,ac,bc,ad$, and the triangle $abc$. Label the link by
$$
\mathcal S_v(a)=\mathcal S_v(b)=\mathcal S_v(ab)=T,
\qquad
\mathcal S_v(\text{every other proper simplex})=R,
$$
that is, $va,vb,vab\in T$ and $vc,vd,vac,vbc,vad,vabc\in R$, with $\mathcal S(v)<T<R$. This labelling is monotone. Away from the star of $v$, choose the remaining simplices so that $T$ and $R$ are connected and every simplex of $T$ lies in the closure of $R$; in the star of $v$ this already holds, since $va\subseteq vad$ and $vb,vab\subseteq vabc$. Then $\mathcal S$ can satisfy the frontier condition in $K$. (Near $v$, both $T$ and $R$ have maximal simplices of different dimensions.)

In the link, the fibre over $R$ has two components, $Y_1=\{d,ad\}$ and $Y_2=\{c,ac,bc,abc\}$, and the fibre over $T$ is the single component $X=\{a,b,ab\}$. Now $X\cap\overline{Y_1}=\{a\}\neq\varnothing$, but $b\notin\overline{Y_1}$. So the link partition violates the frontier condition. The coarsest connected refinement $\mathcal S_v^{c}$ splits $X$ into $\{a\}$ and $\{b,ab\}$, according to whether a simplex lies below $Y_1$; the four pieces $\{a\},\{b,ab\},Y_1,Y_2$ form a stratification of the link, with $\{a\}<\{b,ab\}$ although both carry the label $T$.

The fibres themselves always satisfy the frontier condition, since the labelled link is a stratification; here the fibre over $T$ lies in the closure of the fibre over $R$. What fails is the passage from fibres to their components.
:::

::: {#def:linkreg .definition name="Link-regularity"}
A stratification $\mathcal S$ is **link-regular at $\sigma\in K$** if the link partition $\pi_0\mathcal S_\sigma$ satisfies the frontier condition, so that it is a combinatorial stratification of $\operatorname{lk}_K(\sigma)$, and **link-regular** if it is link-regular at every simplex.
:::

By Proposition \ref{prop:csr}, $\mathcal S$ is link-regular at $\sigma$ if and only if $\pi_0\mathcal S_\sigma=\mathcal S_\sigma^{c}$, the coarsest stratification with connected strata refining the link stratification. At $\sigma=\varnothing$, link-regularity says that $\pi_0\mathcal S$ is a stratification, that is, $\mathcal S^{c}=\pi_0\mathcal S$. Example \ref{ex:frontier-links} shows that this is a genuine condition; it is the combinatorial analogue of requiring the slice of a conical neighborhood to be a stratified space. It follows from the local frontier property, introduced next (Theorem \ref{thm:linkreg}).

## Local transport

Fibres can be compared along a stratum. Moving from a simplex to a smaller one in the same stratum carries every simplex of a fibre at the larger simplex to a simplex of the corresponding fibre at the smaller one. Comparing only the components of the fibres is too weak: a fibre can stay connected while its shape changes, as in the pinched example below. We therefore transport whole fibres, and we allow any class of comparison maps that is surjective on components and can be checked component by component. Such a class propagates automatically from a complex to all of its links.

We regard the fibre $F_\sigma(T)$ as a poset under inclusion, with the homology and homotopy type of its order complex. By definition, the branches are the connected components of the fibre, each a subposet with its own shape:
$$
F_\sigma(T)=\coprod_{X\in\pi_0F_\sigma(T)}X .
$$
Only when we pass to the index set $\pi_0F_\sigma(T)$ is the shape of each branch forgotten; counting branches uses this set, but transport must not.

::: {#def:restriction .definition name="Restriction of fibres"}
Let $\sigma\subseteq\sigma'$ be simplices of $K$, and let $T\in\mathcal S$ with $T>\mathcal S^+(\sigma')$. The **restriction map** is
$$
r^T_{\sigma'\sigma}:F_{\sigma'}(T)\longrightarrow F_\sigma(T),
\qquad
\tau\longmapsto(\sigma'\setminus\sigma)\cup\tau,
$$
and $\pi_0r^T_{\sigma'\sigma}:\pi_0F_{\sigma'}(T)\to\pi_0F_\sigma(T)$ is the induced map, sending a branch $X'$ to the branch containing $r^T_{\sigma'\sigma}(X')$, which is unique by Lemma \ref{lem:restriction}(2). When $\mathcal S(\sigma)=\mathcal S(\sigma')$, these maps are called **transport maps**. We write $r_{\sigma'\sigma}$, or simply $r$, when there is no ambiguity.
:::

::: {#lem:restriction .lemma name="Properties of restriction"}
Let $\sigma\subseteq\sigma'$ and $T>\mathcal S^+(\sigma')$, and put $\alpha=\sigma'\setminus\sigma$.

1. $r_{\sigma'\sigma}$ is a well-defined, injective map of posets, whose image is
   $$
   F_\sigma(T)_{>\alpha}=\{\eta\in F_\sigma(T)\mid \alpha\subsetneq\eta\}.
   $$
2. $r_{\sigma'\sigma}$ maps each branch at $\sigma'$ into a single branch at $\sigma$. Hence $\pi_0r_{\sigma'\sigma}$ is well defined, and the preimage of a union of branches at $\sigma$ is a union of branches at $\sigma'$.
3. $r_{\sigma\sigma}=\operatorname{id}$, and $r_{\sigma'\sigma}\circ r_{\sigma''\sigma'}=r_{\sigma''\sigma}$ for $\sigma\subseteq\sigma'\subseteq\sigma''$ with $T>\mathcal S^+(\sigma'')$.
4. A branch of $T$ at $\sigma$ lies in the image of $\pi_0r_{\sigma'\sigma}$ if and only if it contains a coface of $\alpha$.
:::

**Proof.**
(1) Let $\tau\in F_{\sigma'}(T)$ and put $\eta=\alpha\cup\tau$. Then $\eta\cap\sigma=\varnothing$, $\sigma\cup\eta=\sigma'\cup\tau\in K$, and $\mathcal S^+(\sigma\cup\eta)=T$, so $\eta\in F_\sigma(T)$. The map preserves inclusion, and it is injective because $\tau=\eta\setminus\alpha$. Its image consists of the $\eta\in F_\sigma(T)$ containing $\alpha$; such $\eta$ differs from $\alpha$ because $\mathcal S^+(\sigma\cup\alpha)=\mathcal S^+(\sigma')<T$. Conversely every such $\eta$ is $r_{\sigma'\sigma}(\eta\setminus\alpha)$.

(2) A branch $X'$ at $\sigma'$ is connected and $r_{\sigma'\sigma}$ is order-preserving, so $r_{\sigma'\sigma}(X')$ is connected and lies in a single component of $F_\sigma(T)$. Consequently the preimage of a component, and of a union of components, is a union of components.

(3) $(\sigma\setminus\sigma)\cup\tau=\tau$, and $(\sigma'\setminus\sigma)\cup\bigl((\sigma''\setminus\sigma')\cup\tau\bigr)=(\sigma''\setminus\sigma)\cup\tau$.

(4) By (1), the image of $r_{\sigma'\sigma}$ is the set of cofaces of $\alpha$ in $F_\sigma(T)$. Passing to components gives the claim. $\square$

So the restriction identifies the fibre at $\sigma'$ with the part of the fibre at $\sigma$ lying above the tangential simplex $\alpha=\sigma'\setminus\sigma$, that is, the part seen when one looks from $\sigma$ in the direction of $\sigma'$.

The restriction map respects branches. Since $r_{\sigma'\sigma}$ preserves labels, Lemma \ref{lem:restriction}(2), applied to each stratum above $\mathcal S^+(\sigma')$, shows that the preimage of a union of branches at $\sigma$, possibly of different strata, is a union of branches at $\sigma'$, and the restriction maps of the strata above $\mathcal S^+(\sigma')$ can be combined over any set of branches. To compare a branch at different simplices, we regard it as a set of simplices of $K$. For any set $X$ of simplices and any $\rho\in K$, put
$$
F_\rho(X)=\{\tau\in\operatorname{lk}_K(\rho)\setminus\{\varnothing\}\mid \rho\cup\tau\in X\},
$$
which for a stratum $X=T$ is the fibre of Definition \ref{def:branches}, and for a collection $\mathcal X$ of such sets put $F_\rho(\mathcal X)=\bigcup_{X\in\mathcal X}F_\rho(X)$; for instance, $F_\rho(\mathcal U)$ is the union of the fibres of the strata in a set $\mathcal U$.

::: {#def:restriction-over .definition name="Restriction over a set of branches"}
Let $\sigma\subseteq\sigma'$ be simplices of $K$, and let $\mathcal W$ be a set of branches at $\sigma$ of strata above $\mathcal S^+(\sigma')$, regarded as subsets of $K$. The **restriction over $\mathcal W$** is the map
$$
r^{\mathcal W}_{\sigma'\sigma}:F_{\sigma'}(\mathcal W)\longrightarrow F_\sigma(\mathcal W),\qquad \tau\longmapsto(\sigma'\setminus\sigma)\cup\tau .
$$
:::

Here a branch $Y\in\mathcal W$ of $T$, a subposet of $\operatorname{lk}_K(\sigma)$, is regarded as the subset $X=\sigma\ast Y=\{\sigma\cup\eta\mid\eta\in Y\}$ of $T$, so
$$
F_\sigma(\mathcal W)=\bigcup_{Y\in\mathcal W}F_\sigma(\sigma\ast Y)=\bigcup_{Y\in\mathcal W}Y,
$$
the union of the branches in $\mathcal W$. Note that $F_\sigma(\mathcal W)$ is a subposet of $\operatorname{lk}_K(\sigma)$, whereas $\mathcal W$ itself is a set of such subposets.

::: {#lem:restriction-over .lemma name="Restriction over a set of branches"}
Let $\sigma\subseteq\sigma'$ and $\mathcal W$ be as in Definition \ref{def:restriction-over}, and let $r_{\sigma'\sigma}$ act on the simplices of all fibres $F_{\sigma'}(T)$ with $T>\mathcal S^+(\sigma')$.

1. $F_{\sigma'}(\mathcal W)=\bigcup_{Y\in\mathcal W}r_{\sigma'\sigma}^{-1}(Y)=r_{\sigma'\sigma}^{-1}\bigl(F_\sigma(\mathcal W)\bigr)$, and it is the union of the branches at $\sigma'$ whose image lies in a branch of $\mathcal W$. In particular, $r^{\mathcal W}_{\sigma'\sigma}$ is well defined.
2. If $\mathcal W$ is the set of all branches of one stratum $T$, then $F_\rho(\mathcal W)=F_\rho(T)$ for every $\rho$, and $r^{\mathcal W}_{\sigma'\sigma}=r^T_{\sigma'\sigma}$.
3. For $\sigma\subseteq\sigma'\subseteq\sigma''$, let $\mathcal W'$ be the set of branches at $\sigma'$ making up $F_{\sigma'}(\mathcal W)$. Then $F_{\sigma''}(\mathcal W')=F_{\sigma''}(\mathcal W)$ and $r^{\mathcal W}_{\sigma''\sigma}=r^{\mathcal W}_{\sigma'\sigma}\circ r^{\mathcal W'}_{\sigma''\sigma'}$.
:::

**Proof.**
Let $Y\in\mathcal W$ be a branch of $T$, regarded as $X=\sigma\ast Y$.

(1) A simplex $\tau$ of $\operatorname{lk}_K(\sigma')$ lies in $F_{\sigma'}(X)$ exactly when $\sigma'\cup\tau\in X$, that is, when $\sigma'\cup\tau\in T$ and $(\sigma'\setminus\sigma)\cup\tau\in Y$, that is, when $\tau\in F_{\sigma'}(T)$ and $r_{\sigma'\sigma}(\tau)\in Y$. Taking the union over $Y\in\mathcal W$ gives the two equalities, and as $F_\sigma(\mathcal W)=\bigcup_{Y\in\mathcal W}Y$, $r_{\sigma'\sigma}$ maps $F_{\sigma'}(\mathcal W)$ into $F_\sigma(\mathcal W)$. By Lemma \ref{lem:restriction}(2), each $r_{\sigma'\sigma}^{-1}(Y)$ is a union of branches at $\sigma'$.

(2) By (1), with $F_\sigma(T)$ the union of its branches.

(3) By Lemma \ref{lem:restriction}(3), $r_{\sigma''\sigma}=r_{\sigma'\sigma}\circ r_{\sigma''\sigma'}$. By (1), applied to $\mathcal W$ at $\sigma$ and to $\mathcal W'$ at $\sigma'$,
$$
F_{\sigma''}(\mathcal W)=r_{\sigma''\sigma}^{-1}\bigl(F_\sigma(\mathcal W)\bigr)=r_{\sigma''\sigma'}^{-1}\bigl(r_{\sigma'\sigma}^{-1}(F_\sigma(\mathcal W))\bigr)=r_{\sigma''\sigma'}^{-1}\bigl(F_{\sigma'}(\mathcal W')\bigr)=F_{\sigma''}(\mathcal W'),
$$
and the composite has the formula of $r^{\mathcal W}_{\sigma''\sigma}$. $\square$

::: {#def:transport .definition name="Transport classes and local transport"}
A **transport class** is a class $\mathcal E$ of order-preserving maps between finite posets such that

1. every map in $\mathcal E$ is surjective on components, and
2. $\mathcal E$ is local over the target: if $f:P\to Q$ is in $\mathcal E$ and $B\subseteq Q$ is a union of components of $Q$, then the restriction $f^{-1}(B)\to B$ is in $\mathcal E$.

A stratum $S$ has the **local $\mathcal E$-transport property** if the restriction $r^{\mathcal W}_{\sigma'\sigma}$ is in $\mathcal E$ for all $\sigma\subseteq\sigma'$ in $S$ and every set $\mathcal W$ of branches at $\sigma$ of strata above $S$, and the **weak local $\mathcal E$-transport property** if $r^T_{\sigma'\sigma}:F_{\sigma'}(T)\to F_\sigma(T)$ is in $\mathcal E$ for all $\sigma\subseteq\sigma'$ in $S$ and all strata $T>S$. A stratification has either property if every stratum has it. A simplicial complex with a combinatorial stratification with the local $\mathcal E$-transport property is **$\mathcal E$-stratified**.
:::

Taking for $\mathcal W$ the set of all branches of one stratum shows that the local property implies the weak one. By (2), the weak property gives $r^{\mathcal W}_{\sigma'\sigma}\in\mathcal E$ when $\mathcal W$ consists of branches of a single stratum, since $F_\sigma(\mathcal W)$ is then a union of components of the target of $r_{\sigma'\sigma}$. For branches of different strata this fails, because they may be glued to each other.

The weak property compares the fibres of each higher stratum separately. The local property also compares how the fibres of different strata are glued to each other, and it does so branch by branch. Branches are the natural unit: the link of a simplex sees them as strata of its own (Theorem \ref{thm:linkreg}), and in this form the property passes to links (Theorem \ref{thm:hereditary}). At the frontier, branch and homotopy levels below, the two properties agree, and at the homology level it suffices to test unions of whole strata (Proposition \ref{prop:reduction}); for the weak homology property, the gluing can change along a stratum unnoticed (Example \ref{ex:monodromy}).

::: {#def:levels .definition name="The four levels"}
The local $\mathcal E$-transport property is called

1. the **local frontier property** if $\mathcal E$ consists of the maps that are surjective on components;
2. the **local branch transport property** if $\mathcal E$ consists of the maps that are bijective on components;
3. the **local homology transport property** if $\mathcal E$ consists of the integral homology isomorphisms of order complexes;
4. the **local homotopy transport property** if $\mathcal E$ consists of the homotopy equivalences of order complexes.

The weak properties are named in the same way, with the word weak. An $\mathcal E$-stratified complex is accordingly a **branch-stratified**, **homologically stratified** or **homotopically stratified complex** in cases 2, 3 and 4. A class $\mathcal E$ has **left cancellation** if $f,g\circ f\in\mathcal E$ imply $g\in\mathcal E$, and **right cancellation** if $g,g\circ f\in\mathcal E$ imply $f\in\mathcal E$.
:::

Each is a transport class: a map that is surjective or bijective on components, a homology isomorphism or a homotopy equivalence is so over each component of the target separately, since components, homology and homotopy type are determined component by component. Each level implies the previous one, the third because $H_0$ is free on the components. All four classes are closed under composition and have left cancellation; the last three also have right cancellation, while surjections do not. By Lemma \ref{lem:restriction}, the weak local homology (homotopy) transport property says equivalently that for every $\sigma\in S$ and every proper $\alpha$ in the tangential link $\operatorname{lk}^{\parallel}(\sigma)$, the inclusion $F_\sigma(T)_{>\alpha}\hookrightarrow F_\sigma(T)$ is a homology isomorphism (homotopy equivalence).

At the component levels it suffices to look at one stratum $T$ at a time (Proposition \ref{prop:reduction}). The local frontier property is then the frontier condition one level down: the frontier condition says that if one simplex of $S$ is a face of a simplex of $T$, then every simplex of $S$ is, while the local frontier property says that if $\sigma$ sees a branch of $T$, then so does every coface $\sigma'$ of $\sigma$ in $S$, that is, the branch contains the image of a branch at $\sigma'$; no branch is born at a smaller simplex. The local branch transport property says moreover that branches do not merge: the branches of $T$ at $\sigma$, the local branches in the language of singularity theory, are carried bijectively along each stratum. Components are the coarsest levels, homology is the level at which transport can be decided by linear algebra while still seeing the shape of the fibres, and homotopy is the level at which the combinatorics meets stratified topology. The names of the last two levels follow Quinn's homotopically stratified sets [@quinn1988], in which the holink of a stratum, the space of paths leaving it immediately, is required to be a fibration over the stratum: the fibres $F_\sigma(T)$ play the role of the holink, and the local homotopy transport property that of the fibration condition. As for Whitney, topologically and conically stratified spaces, the adjective refers to the condition on how strata fit together and not to the strata themselves.

Since the classes are closed under composition, by functoriality it suffices to check the steps in which $\sigma'$ has exactly one more vertex than $\sigma$. The structural results below hold for every transport class; the stronger classes add statements about the branches, homology or homotopy type of the fibres.

::: {#rem:test .remark name="A combinatorial test"}
By Quillen's fiber lemma [@quillen1978, Prop. 1.6], $r_{\sigma'\sigma}$ is a homotopy equivalence if, for every $\eta\in F_\sigma(T)$, the subposet
$$
\{\tau\in F_{\sigma'}(T)\mid \eta\subseteq(\sigma'\setminus\sigma)\cup\tau\}
$$
is contractible, and by its homological version, $r_{\sigma'\sigma}$ is a homology isomorphism if these subposets are acyclic. Since $\operatorname{lk}_K(\sigma)$ is finite, this is a finite check, and at the level of homology it is a computation of finitely many homology groups.
:::

The condition concerns only strata strictly above $S$. For $T=S$ nothing is required: the tangential link $\operatorname{lk}^\parallel(\sigma)$, as a poset with least element $\varnothing$, is contractible at every simplex. The fibre over $S$ itself, the tangential link without $\varnothing$, records the directions inside $S$, and it depends on the dimension of the simplex rather than on how strata fit together: if $S$ is a subdivided line with an interior vertex $w$ between edges $e_1,e_2\in S$, then $e_1$ has no such piece while $w$ has two. Branching inside a stratum is allowed.

::: {#ex:segment .example name="A segment ending inside a disk"}
Let $D$ be a triangulated disk and let $S=\{u,v,e\}$, with $e=uv$ an interior edge of $D$, be a stratum; all other simplices form a stratum $D'>S$. The fibre $F_e(D')$ consists of the two vertices opposite $e$, while $F_u(D')$ is a single arc of the circle $\operatorname{lk}_K(u)$. Already on components, $\pi_0r_{eu}$ is surjective but not injective, so $S$ has the local frontier property but fails the local branch transport property. Geometrically, the disk is separated by the segment along $e$ but not at its endpoints; $u$ and $v$ must be strata of their own.
:::

::: {#ex:tunnel .example name="A ball, and a ball with a pinched tunnel"}
Let $K$ triangulate a closed $3$-ball, with $S$ the boundary sphere and $B>S$ the interior. For a triangle $t$ of $S$, the fibre $F_t(B)$ is a single vertex. For a vertex $v$ of $S$, the link of $v$ is a disk whose boundary circle lies in $S$, and $F_v(B)$ is the open disk, which is contractible. Every transport map is an equivalence.

Now remove from the ball an open tunnel whose closure meets the boundary sphere in a single vertex $p$, and let $S$ consist of the outer sphere together with the wall of the tunnel. Near $p$, the interior of the solid meets a small sphere around $p$ in an annulus, so $F_p(B)\simeq S^1\times D^1\simeq S^1$. For a triangle $t\ni p$ of the outer sphere, $F_t(B)$ is still a single vertex. Both fibres are connected, so the branches match and the local branch transport property holds, but $r_{tp}$ is not an isomorphism on $H_1$. Hence $S$ fails the local homology transport property.
:::

::: {.remark name="Transport along a stratum and monodromy"}
If $S$ has the local branch transport property, then any two simplices $\sigma,\sigma'$ in the same component of $S$ are joined by a path in $S$, and composing transport maps and their inverses along the path gives a bijection $\pi_0F_\sigma(T)\cong\pi_0F_{\sigma'}(T)$ for every $T>S$; under the local homology transport property, also an isomorphism $H_*(F_\sigma(T))\cong H_*(F_{\sigma'}(T))$. The bijection may depend on the path: transporting around a loop in $S$ can permute the branches. This permutation is the **monodromy** of the branches; it is allowed, not excluded. Monodromy over loops in a lower fibre is also what separates the local homology transport property from its weak version (Example \ref{ex:monodromy}).
:::

In Example \ref{ex:frontier-links}, the local frontier property fails along $va\subseteq vab$ in $T$: $F_{vab}(R)=\{c\}$ is a point, while $F_{va}(R)=\{c,bc,d\}$ has two components.

This failure is what breaks the frontier condition in the link of $v$ in that example. In general, if a branch $Y$ at $\sigma$ meets the star of one simplex $\xi$ of a link piece $X$ but not of another, then along a path in $X$ some restriction map misses the component containing $Y$. So surjectivity on components alone forces link-regularity:

::: {#thm:linkreg .theorem name="The local frontier property implies link-regularity"}
Suppose $\mathcal S$ has the weak local frontier property, that is, every transport map is surjective on components. Then $\mathcal S$ is link-regular at every simplex.
:::

**Proof.**
Let $\sigma\in K$, and let $X,Y\in\pi_0\mathcal S_\sigma$ be pieces over strata $T$ and $R$, and suppose some $\xi_0\in X$ is a face of some $\eta_0\in Y$. We must show that every $\xi\in X$ is a face of some simplex of $Y$.

If $T=R$, then $\xi_0$ and $\eta_0$ are comparable simplices of one fibre, so $X=Y$ and there is nothing to prove. Otherwise $T=\mathcal S(\sigma\cup \xi_0)\leq \mathcal S(\sigma\cup \eta_0)=R$ gives $T<R$.

For $\xi\in X$, let $I(\xi)\subseteq\pi_0F_\sigma(R)$ be the set of branches of $R$ at $\sigma$ that contain a coface of $\xi$. By Lemma \ref{lem:restriction}(4), applied to $\sigma\subseteq\sigma\cup\xi$, $I(\xi)$ is the image of $\pi_0r^R_{\sigma\cup \xi,\sigma}$.

Let $\xi\subseteq \xi'$ be simplices of $X$. Then $\sigma\cup \xi\subseteq\sigma\cup \xi'$ both lie in $T$, and $R>T$, so the transport map $t=\pi_0r^R_{\sigma\cup \xi',\sigma\cup \xi}$ is defined and surjective. By functoriality,
$$
\pi_0r^R_{\sigma\cup \xi',\sigma}=\pi_0r^R_{\sigma\cup \xi,\sigma}\circ t,
$$
so the two restriction maps have the same image, and $I(\xi')=I(\xi)$.

Since $X$ is connected, it is path-connected, and consecutive simplices of a path are comparable. Hence $I$ is constant on $X$. As $Y\in I(\xi_0)$, we get $Y\in I(\xi)$ for every $\xi\in X$, which is the claim.

The link partition consists of connected pieces, so it is a combinatorial stratification of $\operatorname{lk}_K(\sigma)$. $\square$

Taking $\sigma=\varnothing$: under the local frontier property, the partition $\pi_0\mathcal S$ into the components of the strata is a combinatorial stratification, so $\mathcal S^{c}=\pi_0\mathcal S$, and strata may be assumed connected without loss of generality.

So under the local frontier property, every link carries the combinatorial stratification $\pi_0\mathcal S_\sigma$, and one can ask whether it again has the local $\mathcal E$-transport property. A pair of simplices $\xi\subseteq\xi'$ in a link piece corresponds to the pair $\sigma\cup\xi\subseteq\sigma\cup\xi'$ in a stratum of $\mathcal S$, and the branches of the link at $\xi$ are branches of $\mathcal S$ at $\sigma\cup\xi$. So every restriction in the link is a restriction of $\mathcal S$, and the property passes to links:

::: {#thm:hereditary .theorem name="Transport is hereditary"}
Let $\mathcal E$ be a transport class. If $\mathcal S$ has the local $\mathcal E$-transport property, then for every $\sigma\in K$, the link stratification $\pi_0\mathcal S_\sigma$ has the local $\mathcal E$-transport property.
:::

**Proof.**
Write $L=\operatorname{lk}_K(\sigma)$ and $\mathcal P=\pi_0\mathcal S_\sigma$. The local property implies the weak one, and maps in $\mathcal E$ are surjective on components, so $\mathcal S$ has the weak local frontier property, and by Theorem \ref{thm:linkreg} $\mathcal P$ is a combinatorial stratification of $L$. Every piece of $\mathcal P$ lies in one fibre of $\mathcal S_\sigma$; we say that it *lies over* the corresponding stratum of $\mathcal S$. Fix a piece $X\in\mathcal P$ over $T$, simplices $\xi\subseteq\xi'$ of $X$, and a set $\mathcal W_L$ of branches at $\xi$, with respect to $\mathcal P$, of strata of $\mathcal P$ above $X$. Put $\rho=\sigma\cup\xi$ and $\rho'=\sigma\cup\xi'$. We show that the restriction of $\mathcal P$ over $\mathcal W_L$ along $\xi\subseteq\xi'$ lies in $\mathcal E$, in three steps.

*Step 0: the strata involved.* Since $\xi,\xi'\in X$, we have $\mathcal S(\rho)=\mathcal S(\rho')=T$, so $\rho\subseteq\rho'$ is a pair of simplices of the stratum $T$. If a piece $Y\in\mathcal P$ with $X<Y$ lies over $R$, then $T\leq R$, since $X$ lies in the closure of $Y$ and $\mathcal S_\sigma$ is monotone, and $T\neq R$, because two simplices of one fibre with one a face of the other lie in the same component. Hence $R>T$.

*Step 1: link branches are branches of $\mathcal S$.* By Propositions \ref{prop:composition} and \ref{prop:link-hered}, $\operatorname{lk}_L(\xi)=\operatorname{lk}_K(\rho)$, and a proper simplex $\eta$ of it has $\mathcal P$-label $Y$ exactly when $\xi\cup\eta\in Y$. Such an $\eta$ satisfies $\sigma\cup\xi\cup\eta\in R$, as $Y\subseteq F_\sigma(R)$, that is, $\eta\in F_\rho(R)$; and for $\eta\in F_\rho(R)$, the simplex $\xi\cup\eta$ is $r^R_{\rho\sigma}(\eta)$. Hence the fibre of $Y$ at $\xi$ with respect to $\mathcal P$ is
$$
F^{\mathcal P}_\xi(Y)=(r^R_{\rho\sigma})^{-1}(Y)\subseteq F_\rho(R),
$$
and likewise $F^{\mathcal P}_{\xi'}(Y)=(r^R_{\rho'\sigma})^{-1}(Y)$. Since $Y$ is a component of $F_\sigma(R)$ and $r^R_{\rho\sigma}$ is order-preserving, $F^{\mathcal P}_\xi(Y)$ is a union of components of $F_\rho(R)$, so its components, the branches of $Y$ at $\xi$, are branches of $R$ at $\rho$. Conversely, $F_\rho(R)=\bigsqcup_Y(r^R_{\rho\sigma})^{-1}(Y)$ over the branches $Y$ of $R$ at $\sigma$, so every branch of $R$ at $\rho$ is a branch of exactly one $Y$ at $\xi$. Thus $\pi_0\mathcal P_\xi$ and $\pi_0\mathcal S_\rho$, both partitions of $\operatorname{lk}_L(\xi)=\operatorname{lk}_K(\rho)$, have the same pieces above $X$, and $\mathcal W_L$, as a set of posets, is a set $\mathcal W$ of branches of $\mathcal S$ at $\rho$ of strata above $T$; so $F^{\mathcal P}_\xi(\mathcal W_L)=F_\rho(\mathcal W)$, both being the union of the same posets.

*Step 2: the restriction in the link is a restriction of $\mathcal S$.* By Definition \ref{def:restriction-over}, applied to $\mathcal P$, the restriction of $\mathcal P$ over $\mathcal W_L$ along $\xi\subseteq\xi'$ is the map
$$
F^{\mathcal P}_{\xi'}(\mathcal W_L)\longrightarrow F^{\mathcal P}_\xi(\mathcal W_L),\qquad \eta'\longmapsto(\xi'\setminus\xi)\cup\eta',
$$
and the restriction of $\mathcal S$ over $\mathcal W$ is $r^{\mathcal W}_{\rho'\rho}:F_{\rho'}(\mathcal W)\to F_\rho(\mathcal W)$, $\eta'\mapsto(\rho'\setminus\rho)\cup\eta'$. The two formulas agree, since $\rho'\setminus\rho=\xi'\setminus\xi$, and the two targets agree by Step 1. It remains to show $F^{\mathcal P}_{\xi'}(\mathcal W_L)=F_{\rho'}(\mathcal W)$. Let $\mathcal Y$ be the set of pieces $Y\in\mathcal P$ of the branches in $\mathcal W_L$. By Lemma \ref{lem:restriction-over}(1), applied to $\mathcal P$ and to $\mathcal S$,
$$
F^{\mathcal P}_{\xi'}(\mathcal W_L)=\Bigl\{\eta'\in\bigcup_{Y\in\mathcal Y}F^{\mathcal P}_{\xi'}(Y)\Bigm| (\xi'\setminus\xi)\cup\eta'\in F^{\mathcal P}_\xi(\mathcal W_L)\Bigr\},
$$
$$
F_{\rho'}(\mathcal W)=\bigl\{\eta'\in F_{\rho'}(R),\ R>T\bigm| r^R_{\rho'\rho}(\eta')\in F_\rho(\mathcal W)\bigr\}.
$$

($\subseteq$) Let $\eta'\in F^{\mathcal P}_{\xi'}(\mathcal W_L)$, with $\eta'\in F^{\mathcal P}_{\xi'}(Y)$ and $Y$ lying over $R$. By Step 1 at $\xi'$, $F^{\mathcal P}_{\xi'}(Y)=(r^R_{\rho'\sigma})^{-1}(Y)\subseteq F_{\rho'}(R)$, so $\eta'\in F_{\rho'}(R)$, and $r^R_{\rho'\rho}(\eta')=(\xi'\setminus\xi)\cup\eta'\in F_\rho(\mathcal W)$. Hence $\eta'\in F_{\rho'}(\mathcal W)$.

($\supseteq$) Let $\eta'\in F_{\rho'}(R)$ with $r^R_{\rho'\rho}(\eta')\in F_\rho(\mathcal W)$. Then $r^R_{\rho'\rho}(\eta')$ lies in a branch of $\mathcal W_L$, which is a branch of some $Y\in\mathcal Y$ at $\xi$, so $r^R_{\rho'\rho}(\eta')\in F^{\mathcal P}_\xi(Y)=(r^R_{\rho\sigma})^{-1}(Y)$ by Step 1. By Lemma \ref{lem:restriction}(3),
$$
r^R_{\rho'\sigma}(\eta')=r^R_{\rho\sigma}\bigl(r^R_{\rho'\rho}(\eta')\bigr)\in Y,
$$
so $\eta'\in(r^R_{\rho'\sigma})^{-1}(Y)=F^{\mathcal P}_{\xi'}(Y)$, and $(\xi'\setminus\xi)\cup\eta'=r^R_{\rho'\rho}(\eta')\in F^{\mathcal P}_\xi(\mathcal W_L)$. Hence $\eta'\in F^{\mathcal P}_{\xi'}(\mathcal W_L)$.

So the restriction of $\mathcal P$ over $\mathcal W_L$ is $r^{\mathcal W}_{\rho'\rho}$.

*Step 3: conclusion.* By Steps 0 and 1, $\rho\subseteq\rho'$ lie in $T$ and $\mathcal W$ is a set of branches at $\rho$ of strata above $T$, so $r^{\mathcal W}_{\rho'\rho}\in\mathcal E$ by the local $\mathcal E$-transport property of $T$. $\square$

If $\mathcal W_L$ consists of branches of a single stratum $Y$ of $\mathcal P$, then $\mathcal W$ consists of branches of the single stratum $R$, so the same proof, with locality over the target, shows that the weak local $\mathcal E$-transport property is hereditary as well. In particular, the local frontier property is hereditary, and with it link-regularity.

Consequently, the local theory applies recursively: the link of every simplex carries a combinatorial stratification with the same local $\mathcal E$-transport property, and so does the link of every simplex in that link.

The local property asks for a condition on every set of branches, which is many more maps to check than the weak property, one per stratum. In practice this is rarely needed. At the frontier and branch levels, and at the homotopy level, the branches of different strata can be added one stratum at a time, and the weak property controls each step. At the homology level the gluing can carry homology across strata, but a chain of comparable simplices meets at most one branch of each stratum, so it suffices to test unions of whole strata:

::: {#prop:reduction .proposition name="Reduction to whole strata"}
Let $\mathcal S$ be a combinatorial stratification.

1. At the frontier, branch and homotopy levels, $\mathcal S$ has the local $\mathcal E$-transport property if and only if it has the weak one.
2. $\mathcal S$ has the local homology transport property if and only if, for every stratum $S$, all $\sigma\subseteq\sigma'$ in $S$ and every set $\mathcal U$ of strata above $S$, the restriction $r_{\sigma'\sigma}:F_{\sigma'}(\mathcal U)\to F_\sigma(\mathcal U)$ is a homology isomorphism.
:::

**Proof.**
If $\mathcal W$ is the set of all branches of the strata in $\mathcal U$, then $F_\sigma(\mathcal W)=F_\sigma(\mathcal U)$ and $F_{\sigma'}(\mathcal W)=F_{\sigma'}(\mathcal U)$, since restriction preserves labels. This gives "only if" in both parts. For "if", fix $S$, $\sigma\subsetneq\sigma'$ in $S$ with $\alpha=\sigma'\setminus\sigma$, and a set $\mathcal W$ of branches at $\sigma$ of strata above $S$; write $P=F_\sigma(\mathcal W)$, $P'=F_{\sigma'}(\mathcal W)$ and $r=r^{\mathcal W}_{\sigma'\sigma}$. Recall that $P'$ is a union of branches at $\sigma'$, each mapped into a branch in $\mathcal W$.

*Frontier level.* Every component of $P$ contains a branch $Y\in \mathcal W$, which contains $r(Y')$ for a branch $Y'$ at $\sigma'$ by the weak property, and $Y'\subseteq P'$. So $r$ is surjective on components.

*Branch level.* By the frontier level, $r$ is surjective on components. By the weak property, every branch $Y\in \mathcal W$ contains the image of exactly one branch $Y'$ at $\sigma'$, and $Y'\subseteq P'$. Suppose two components $X'_1\neq X'_2$ of $P'$ map into one component $X$ of $P$. Colour each branch $Y\in \mathcal W$ in $X$ by the component of $P'$ containing $Y'$. Both $X'_1$ and $X'_2$ occur as colours, since each contains a branch $Y'$ at $\sigma'$, which is the branch belonging to the branch of $\mathcal W$ containing $r(Y')$. As $X$ is connected, there are branches $Y,Z\in \mathcal W$ in $X$ of different colours with a simplex of $Y$ a face of a simplex of $Z$. By Theorem \ref{thm:linkreg}, $\pi_0\mathcal S_\sigma$ satisfies the frontier condition, so every simplex of $Y$ is a face of a simplex of $Z$. Take $\eta=\alpha\cup\eta'$ with $\eta'\in Y'$, and $\zeta\in Z$ with $\eta\subseteq\zeta$. Then $\zeta=\alpha\cup\zeta'$ with $\zeta'\in P'$, and the branch of $\zeta'$ maps into $Z$, so it is $Z'$. As $\eta'\subseteq\zeta'$, the branches $Y'$ and $Z'$ lie in the same component of $P'$, a contradiction.

*Homotopy level.* Homotopy notions refer to order complexes; all posets involved are finite, as $K$ is locally finite. We prove by induction on $n$:

> $C(n)$: for every stratum $R$, all $\rho\subsetneq\rho'$ in $R$, and every set $\mathcal W$ of branches at $\rho$ of at most $n$ strata above $R$, the restriction $r^{\mathcal W}_{\rho'\rho}$ is a homotopy equivalence.

For $n\leq 1$, $F_\rho(\mathcal W)$ is a union of components of a single fibre $F_\rho(T)$, or empty, so $C(n)$ follows from the weak property and locality over the target. Let $n\geq 2$, let $\mathcal W$ consist of branches of the strata of a set $\mathcal U$ with $|\mathcal U|=n$, choose $T_k$ minimal in $\mathcal U$, let $\mathcal W_k\subseteq \mathcal W$ consist of the branches of $T_k$, fix $\rho\subsetneq\rho'$ in $R$ with $\alpha=\rho'\setminus\rho$, and write
$$
P=F_\rho(\mathcal W),\qquad A=F_\rho(\mathcal W_k),\qquad B=F_\rho(\mathcal W\setminus \mathcal W_k),
$$
and $P',A',B'$ for their preimages at $\rho'$. Call the stratum containing $\rho\cup\xi$ the label of $\xi\in P$; labels increase along $P$. If $\xi\subseteq a$ with $\xi\in P$ and $a\in A$, the label of $\xi$ lies in $\mathcal U$ and below $T_k$, so it is $T_k$, and $\xi$ lies in the branch of $a$. So $A$ is a down-set of $P$ and $B=P\setminus A$ an up-set, and every chain $c$ of $P$ splits as $c=c_A\sqcup c_B$ with $c_A<c_B$. The map $r=r^{\mathcal W}_{\rho'\rho}$, $\xi\mapsto\alpha\cup\xi$, is an order embedding preserving labels, and it maps $A'$ to $A$ and $B'$ to $B$.

We first cut $P$ into $A$, $B$ and a middle part. Let $G$ be the poset of chains $c$ of $P$ with $c_A\neq\varnothing\neq c_B$, ordered by inclusion, and let $M=\bigcup_{c\in G}|c_A|\times|c_B|\subseteq\Delta(A)\times\Delta(B)$. A point of $\Delta(P)$ on a chain $c$ is a convex combination $(1-t)x+ty$ with $x\in|c_A|$, $y\in|c_B|$, $t\in[0,1]$, unique for $0<t<1$; so $(x,y,t)\mapsto(1-t)x+ty$ identifies $\Delta(P)$ with the double mapping cylinder of the two projections $\Delta(A)\leftarrow M\rightarrow\Delta(B)$, that is, with their homotopy pushout. Two cells $|c_A|\times|c_B|$ and $|d_A|\times|d_B|$ meet in the cell of $c\cap d$, or not at all, so $M$ is a polyhedral complex with face poset $G$, and sending a chain $c$ to the pair of barycenters of $|c_A|$ and $|c_B|$ gives a homeomorphism $\Delta(G)\cong M$. All of this is natural in $r$. By the gluing lemma for double mapping cylinders [@brown2006, 7.5.7], $r:P'\to P$ is a homotopy equivalence once it is one on $A'\to A$, on $B'\to B$, and on $G'\to G$. The first two hold by $C(1)$ and $C(n-1)$.

For the middle part, let
$$
Z=\{(a,b)\in A\times B: a<b\},\qquad (a,b)\leq(a_1,b_1)\iff a_1\leq a\text{ and }b\leq b_1 .
$$
The map $q:G\to Z$, $c\mapsto(\min c_A,\max c_B)$, is monotone. For $(a,b)\in Z$, the subposet $q/(a,b)=\{c: q(c)\leq(a,b)\}$ consists of the chains with $c_A\geq a$ and $c_B\leq b$; for such $c$ the set $c\cup\{a,b\}$ is again such a chain, and $c\subseteq c\cup\{a,b\}\supseteq\{a,b\}$ contracts $q/(a,b)$. By Quillen's fiber lemma [@quillen1978, Prop. 1.6] $q$ is a homotopy equivalence, and it commutes with $r$, since $r$ preserves minima and maxima. It remains to show that $r:Z'\to Z$ is a homotopy equivalence.

Consider $p:Z\to A^{\mathrm{op}}$, $(a,b)\mapsto a$. Its fibre $p/a=\{(a_1,b)\in Z: a_1\geq a\}$ retracts onto $\{a\}\times B_{>a}$ by $(a_1,b)\mapsto(a,b)\geq(a_1,b)$, and $b\mapsto b\setminus a$ identifies
$$
B_{>a}=\{b\in B: b>a\}\;\cong\;r_{\rho\cup a,\,\rho}^{-1}(B)=F_{\rho\cup a}(\mathcal W_a),
$$
where $\mathcal W_a$ is the set of branches at $\rho\cup a$ mapped into $B$; they belong to strata of $\mathcal U\setminus\{T_k\}$ above $T_k$. For $a_2\leq a$ in $A$, the inclusion $p/a\subseteq p/a_2$ corresponds, up to the homotopy $(a,b)\geq(a_2,b)$, to the inclusion $B_{>a}\subseteq B_{>a_2}$, which under these identifications is the restriction $r^{\mathcal W_{a_2}}_{\rho\cup a,\,\rho\cup a_2}$, by Lemma \ref{lem:restriction}(3). Both $\rho\cup a_2\subseteq\rho\cup a$ lie in $T_k$, so this is a homotopy equivalence by $C(n-1)$. By Quillen's Theorem B [@quillen1973, §1, Theorem B], $p/a$ is then the homotopy fibre of $p$ over $a$, for every $a$. The same holds for $p':Z'\to A'^{\mathrm{op}}$, and $r$ covers the homotopy equivalence $r:A'^{\mathrm{op}}\to A^{\mathrm{op}}$. On fibres, $r$ sends $B'_{>a'}\cong F_{\rho'\cup a'}(\mathcal W'_{a'})$ to $B_{>\alpha\cup a'}\cong F_{\rho\cup\alpha\cup a'}(\mathcal W_{\alpha\cup a'})$, by $b'\mapsto\alpha\cup b'$, so that $b'\setminus a'=(\alpha\cup b')\setminus(\alpha\cup a')$: as $\rho'\cup a'=\rho\cup\alpha\cup a'$ and, by Lemma \ref{lem:restriction}(3), $\mathcal W'_{a'}=\mathcal W_{\alpha\cup a'}$, it is the identity of one and the same poset. A map over a homotopy equivalence of bases that is a homotopy equivalence on the homotopy fibres over every point is a weak equivalence, by the long exact sequences of homotopy groups at every basepoint and the five lemma; by Whitehead's theorem $r:Z'\to Z$ is a homotopy equivalence. This proves $C(n)$, and the case $R=S$, $\rho=\sigma$, $\rho'=\sigma'$ is the claim.

*Homology level.* Call a stratum $T$ *partial* for $\mathcal W$ if $\mathcal W$ contains some, but not all, branches of $T$ at $\sigma$. We induct on the number of partial strata. If there is none, $F_\sigma(\mathcal W)=F_\sigma(\mathcal U)$ for the set $\mathcal U$ of strata of the branches in $\mathcal W$, and the claim is the hypothesis. Otherwise let $T$ be partial, let $\mathcal W_T\subseteq \mathcal W$ consist of its branches, $\mathcal W_T^c$ of its other branches, and put $G=F_\sigma(\mathcal W\setminus \mathcal W_T)$. Two simplices with the same label in a chain of $F_\sigma(\mathcal U)$ are comparable and so lie in one branch; hence every chain meets at most one branch of $T$, and
$$
\Delta\bigl(G\cup F_\sigma(T)\bigr)=\Delta(P)\cup_{\Delta(G)}\Delta\bigl(G\cup F_\sigma(\mathcal W^c_T)\bigr),\qquad \Delta(P)\cap\Delta\bigl(G\cup F_\sigma(\mathcal W^c_T)\bigr)=\Delta(G).
$$
So $H_*(G\cup F_\sigma(T),G)\cong H_*(P,G)\oplus H_*(G\cup F_\sigma(\mathcal W^c_T),G)$, and likewise at $\sigma'$ for the preimages, naturally in $r$. The sets $\mathcal W\setminus \mathcal W_T$ and $(\mathcal W\setminus \mathcal W_T)\cup\{\text{all branches of }T\}$ have fewer partial strata, so by induction $r$ is a homology isomorphism on $G$ and on $G\cup F_\sigma(T)$, hence, by the five lemma, on the relative groups of the pair $(G\cup F_\sigma(T),G)$. A direct sum of maps is an isomorphism only if each summand is, so $r$ is an isomorphism on $H_*(P,G)$, and by the five lemma on $H_*(P)$. $\square$

For the weak homology property, the argument of the homotopy level breaks down only in its last step, which compares the homology fibrations $p'$ and $p$ over $A'\to A$, and the weak property does not imply the local one (Example \ref{ex:monodromy}).

## Geometric interpretation

We now return to the realization and read the transport properties there: the fibres are local links, and the transport maps compare local links at nearby points. For $\sigma\in K$, the **open star** of $\sigma$ is
$$
\operatorname{st}^\circ(\sigma)=|U_\sigma|^\circ=\bigcup_{\tau\supseteq\sigma}\operatorname{int}\tau,
$$
the smallest open neighborhood $U_\sigma$ realized in $|K|$. For a space $L$, let $C^\circ(L)=L\times[0,1)/L\times\{0\}$ be the open cone, with cone point $*$.

::: {#lem:open-star .lemma name="The open star of a simplex"}
There is a homeomorphism
$$
\phi_\sigma:\operatorname{st}^\circ(\sigma)\xrightarrow{\;\cong\;}\operatorname{int}\sigma\times C^\circ\bigl(|\operatorname{lk}_K(\sigma)|\bigr)
$$
such that $\phi_\sigma(\operatorname{int}\sigma)=\operatorname{int}\sigma\times\{*\}$, and for proper $\tau\in\operatorname{lk}_K(\sigma)$,
$$
\phi_\sigma\bigl(\operatorname{int}(\sigma\cup\tau)\bigr)=\operatorname{int}\sigma\times\bigl(\operatorname{int}\tau\times(0,1)\bigr).
$$
In particular, the stratum of a point $\phi_\sigma^{-1}(x,[y,t])$ with $y\in\operatorname{int}\tau$ and $t>0$ is $\mathcal S_\sigma(\tau)$.
:::

**Proof.**
Each point $z\in\operatorname{int}(\sigma\cup\tau)$ has barycentric coordinates supported exactly on the vertices of $\sigma\cup\tau$. Let $t\in(0,1)$ be the total weight on the vertices of $\tau$. Then
$$
z=(1-t)\,x+t\,y,
$$
with $x\in\operatorname{int}\sigma$ and $y\in\operatorname{int}\tau$ obtained by normalizing the coordinates on $\sigma$ and on $\tau$; for $z\in\operatorname{int}\sigma$ put $t=0$. Set $\phi_\sigma(z)=(x,[y,t])$. The inverse is $(x,[y,t])\mapsto(1-t)x+ty$, which is well defined at $t=0$. Both maps are continuous on each closed simplex of the star, and since $\operatorname{lk}_K(\sigma)$ is finite, they are continuous. $\square$

This splits directions along the simplex $\sigma$ from directions off $\sigma$; the link decomposition $\operatorname{lk}_{\operatorname{sd}K}(\sigma)\cong\operatorname{sd}(\partial\sigma)*\operatorname{sd}(\operatorname{lk}_K(\sigma))$ is the same splitting in the barycentric subdivision. It is attached to the simplex, not to its stratum: the cone may still meet $\mathcal S(\sigma)$, along the tangential link $\operatorname{lk}^{\parallel}(\sigma)$, because the stratum can continue in directions off $\sigma$.

In particular, $\mathcal S(\sigma)\cap\operatorname{st}^\circ(\sigma)$ is the union of $\operatorname{int}\sigma$ and the open simplices $\operatorname{int}(\sigma\cup\tau)$ with $\tau\in\operatorname{lk}^{\parallel}(\sigma)$ proper, so it equals $\operatorname{int}\sigma$ exactly when $\sigma$ is a maximal simplex of its stratum. For example, if $v$ is a vertex in the interior of a disk stratum $S$, the lemma gives $\{v\}\times C^\circ(\text{circle})$ with the whole circle labelled $S$; the stratum fills the cone rather than only its vertex.

For a labelled complex $L$ and a label $T$, we write $|L|_T$ for the union of the open simplices of $L$ labelled $T$; under a subdivision labelled by carriers, $|L|_T$ is the same subspace of $|L|$. Similarly, $|T|^\circ\subseteq|K|$ is the union of the open simplices of a stratum $T$. The following lemma compares stars of different sizes.

::: {#lem:small-stars .lemma name="Small stars"}
Let $L$ be a finite labelled complex, $\alpha\in L$ proper, $x\in\operatorname{int}\alpha$, and $L'$ a subdivision of $L$, labelled by carriers, in which $x$ is a vertex. Then for every label $T$ the inclusion $\operatorname{st}^\circ_{L'}(x)\cap|L|_T\subseteq\operatorname{st}^\circ_L(\alpha)\cap|L|_T$ is a homotopy equivalence.
:::

**Proof.**
By Lemma \ref{lem:open-star}, applied in $L$, $\operatorname{st}^\circ_L(\alpha)\cong\operatorname{int}\alpha\times C^\circ(|\operatorname{lk}_L\alpha|)$, and its part labelled $T$ corresponds to $\operatorname{int}\alpha\times|\operatorname{lk}_L\alpha|_T\times(0,1)$. For a ball $B\subseteq\operatorname{int}\alpha$ around $x$ and $0<\delta\leq1$, let $W(B,\delta)$ be the part with first coordinate in $B$ and cone coordinate below $\delta$; these sets form a basis of neighborhoods of $x$, and the inclusions among their parts labelled $T$ are homotopy equivalences, all of them being products of $|\operatorname{lk}_L\alpha|_T$ with contractible factors. Likewise $\operatorname{st}^\circ_{L'}(x)\cong C^\circ(|\operatorname{lk}_{L'}x|)$, and labels are constant along the open rays from $x$, since each such ray lies in the interior of one simplex of $L'$; so the stars of $x$ in the iterated derived subdivisions of $L'$ form a basis of neighborhoods of $x$, and radial projection shows that the inclusions among their parts labelled $T$ are homotopy equivalences. Choose such a star $V_1$ of $x$ and a set $W=W(B,\delta)$ with $V_1\subseteq W\subseteq\operatorname{st}^\circ_{L'}(x)$. Restricted to label $T$, this gives inclusions
$$
V_1\subseteq W\subseteq V_2=\operatorname{st}^\circ_{L'}(x)\subseteq W'=\operatorname{st}^\circ_L(\alpha),
$$
in which $V_1\to V_2$ and $W\to W'$ are homotopy equivalences. On homotopy groups at every basepoint, $W\to V_2$ is therefore surjective, since $V_1\to V_2$ is, and injective, since $W\to W'$ is; hence $V_2\to W'$ is a weak equivalence, and a homotopy equivalence, as these are open subsets of polyhedra. $\square$

::: {#prop:local-links .proposition name="Fibres are local links"}
Let $\sigma\in K$ be proper, $S=\mathcal S(\sigma)$ and $T>S$. The **local link** of $T$ at $\sigma$ is $\operatorname{st}^\circ(\sigma)\cap|T|^\circ$.

1. The map $\tau\mapsto\sigma\cup\tau$ is an isomorphism of posets $F_\sigma(T)\cong U_\sigma\cap T$, and $|F_\sigma(T)|$ is homotopy equivalent to the local link, which is homeomorphic to $\operatorname{int}\sigma\times|\operatorname{lk}_K(\sigma)|_T\times(0,1)$.
2. For $\sigma\subseteq\sigma'$ in $S$, under the isomorphisms of (1), $r^T_{\sigma'\sigma}$ is the inclusion $U_{\sigma'}\cap T\subseteq U_\sigma\cap T$. Hence $r^T_{\sigma'\sigma}$ is surjective or bijective on components, a homology isomorphism, or a homotopy equivalence if and only if the inclusion of local links
$$
\operatorname{st}^\circ(\sigma')\cap|T|^\circ\subseteq\operatorname{st}^\circ(\sigma)\cap|T|^\circ
$$
is.
3. For $x\in\operatorname{int}\sigma$ and a subdivision $K'$ of the closed star of $\sigma$, labelled by carriers, in which $x$ is a vertex, the inclusion $\operatorname{st}^\circ_{K'}(x)\cap|T|^\circ\subseteq\operatorname{st}^\circ(\sigma)\cap|T|^\circ$ is a homotopy equivalence.
:::

**Proof.**
(1) A simplex $\tau$ lies in $F_\sigma(T)$ exactly when $\sigma\cup\tau\in T$, and $\tau\mapsto\sigma\cup\tau$ is an isomorphism of $\operatorname{lk}_K(\sigma)$ onto $U_\sigma$; so it restricts to $F_\sigma(T)\cong U_\sigma\cap T$. The set $U_\sigma\cap T$ is locally closed, as $U_\sigma$ is open and $T$ is locally closed (Corollary \ref{cor:lc}), and $|U_\sigma\cap T|^\circ=\operatorname{st}^\circ(\sigma)\cap|T|^\circ$. By Proposition \ref{prop:retract}, this space deformation retracts onto $|\operatorname{sd}(U_\sigma\cap T)|\cong|F_\sigma(T)|$. The homeomorphism is the restriction of $\phi_\sigma$ from Lemma \ref{lem:open-star}, which maps $\operatorname{int}(\sigma\cup\tau)$ onto $\operatorname{int}\sigma\times\operatorname{int}\tau\times(0,1)$.

(2) For $\tau'\in F_{\sigma'}(T)$, $\sigma\cup r^T_{\sigma'\sigma}(\tau')=\sigma\cup(\sigma'\setminus\sigma)\cup\tau'=\sigma'\cup\tau'$, so the isomorphisms of (1) at $\sigma'$ and at $\sigma$ turn $r^T_{\sigma'\sigma}$ into the inclusion $A'=U_{\sigma'}\cap T\subseteq A=U_\sigma\cap T$. The square of inclusions
$$
\begin{array}{ccc}
|\operatorname{sd}A'| & \subseteq & |\operatorname{sd}A|\\
\cap & & \cap\\
|A'|^\circ & \subseteq & |A|^\circ
\end{array}
$$
commutes, and its vertical maps are homotopy equivalences by Proposition \ref{prop:retract}. So the two horizontal maps induce the same maps on components and on homology, up to these identifications, and one is a homotopy equivalence if and only if the other is.

(3) Apply Lemma \ref{lem:small-stars} to the closed star $L$ of $\sigma$, labelled by $\mathcal S$, with $\alpha=\sigma$: here $\operatorname{st}^\circ_L(\sigma)=\operatorname{st}^\circ(\sigma)$ and $\operatorname{st}^\circ_L(\sigma)\cap|L|_T=\operatorname{st}^\circ(\sigma)\cap|T|^\circ$. $\square$

Items (1) and (2) hold with the same proof for a set $\mathcal W$ of branches at $\sigma$ of strata above $S$, with $X=\bigcup_{Y\in\mathcal W}\sigma\ast Y$ in place of $T$, whenever $X$ is locally closed: for instance for the branches of one stratum, or for all branches of an up-set of strata. The components of the local link of $T$ are the **sheets** of $T$ at $\sigma$; by (1), they correspond to the branches of $T$ at $\sigma$.

So the fibre $F_\sigma(T)$ is, up to homotopy, the part of $T$ seen from a point $x\in\operatorname{int}\sigma$ in a small punctured neighborhood, and by (3) its homotopy type depends only on $x$, not on the triangulation near $x$. Since $\operatorname{st}^\circ(\sigma')\subseteq\operatorname{st}^\circ(\sigma)$, a transport map compares the local links at points of $\operatorname{int}\sigma'$ and of $\operatorname{int}\sigma$ through the inclusion of their neighborhoods, and the levels of Definition \ref{def:levels} become conditions on how the local links of $T$ vary along $S$:

- at the frontier level, every sheet of $T$ at $\sigma$ continues to every coface $\sigma'$ in $S$: it meets the smaller neighborhood $\operatorname{st}^\circ(\sigma')$;
- at the branch level, the sheets of $T$ are locally constant along $S$;
- at the homology and homotopy levels, so are the homology and the homotopy type of the local link.

The local properties ask the same for every union of sheets, possibly of different strata above $S$. As any two simplices of a connected stratum are joined by a path of comparable simplices (Lemma \ref{lem:pathconn}), these local comparisons propagate along the whole stratum.

## Comparison with topological stratifications

The names *homologically* and *homotopically stratified* are justified by comparison with the topological notions. We identify the fibres with the homotopy links of Quinn and with local homology groups, and then compare the conditions.

For strata $S<T$, write $X_{ST}=|S|^\circ\cup|T|^\circ\subseteq|K|$. Following Quinn [@quinn1988], the **homotopy link** $\operatorname{holink}(X_{ST},|S|^\circ)$ is the space, with the compact-open topology, of paths $\omega:[0,1]\to X_{ST}$ with $\omega(0)\in|S|^\circ$ and $\omega(t)\in|T|^\circ$ for $t>0$, and the **evaluation** $\omega\mapsto\omega(0)$ maps it to $|S|^\circ$. Its fibre over $x$ is the **local homotopy link** $\operatorname{holink}_x(S,T)$. Its path components are the germs of exit paths from $x$ into $T$, up to homotopy through such paths, which are the morphisms from $x$ into $T$ in the exit-path category of Treumann and Woolf [@treumann2009; @woolf2009].

::: {#prop:holink .proposition name="Local homotopy links are fibres"}
Let $\sigma\in K$ be proper, $S=\mathcal S(\sigma)$, $T>S$ and $x\in\operatorname{int}\sigma$. Then $\operatorname{holink}_x(S,T)$ is homotopy equivalent to $|F_\sigma(T)|$. In particular, the path components of $\operatorname{holink}_x(S,T)$ correspond to the branches of $T$ at $\sigma$.
:::

**Proof.**
Let $W=\operatorname{st}^\circ(\sigma)$, $H=\operatorname{holink}_x(S,T)$, and let $H_W\subseteq H$ be the subspace of paths that stay in $W$.

*Step 1: $H_W\subseteq H$ is a homotopy equivalence.* Fix a metric on $|K|$ and $\delta>0$ with the $\delta$-ball around $x$ in $W$. The function $\varepsilon(\omega)=\sup\{e\in(0,1]\mid\omega([0,e])\text{ lies in the }\delta\text{-ball}\}$ is positive and lower semicontinuous on the metrizable space $H$, so it has a continuous positive minorant $\varepsilon'$. The homotopy $\omega\mapsto\bigl(t\mapsto\omega\bigl(t(1-s+s\,\varepsilon'(\omega))\bigr)\bigr)$, $s\in[0,1]$, stays in $H$, preserves $H_W$, and ends in $H_W$, so it is a deformation of $H$ into $H_W$ preserving $H_W$.

*Step 2: reduction to a cone.* By Lemma \ref{lem:open-star}, $W\cong\operatorname{int}\sigma\times C^\circ(L)$ with $L=|\operatorname{lk}_K(\sigma)|$, the point $x$ corresponds to $(x_0,*)$, and the stratum of $(a,[y,r])$ with $r>0$ is the label of $y$. Write a path in $H_W$ as $\omega(t)=(a(t),c(t))$. The straight-line homotopy from $a(t)$ to $x_0$ in the convex set $\operatorname{int}\sigma$ does not change $c$, hence stays in $H_W$, and deforms $H_W$ onto the space $P$ of paths $c:[0,1]\to C^\circ(L)$ with $c(0)=*$ and $c(t)\in|L|_T\times(0,1)$ for $t>0$.

*Step 3: $P\simeq|L|_T$.* Write $c(t)=[y(t),r(t)]$ for $t>0$. Let $e:P\to|L|_T$, $c\mapsto y(1)$, and $j:|L|_T\to P$, $j(y)(t)=[y,t/2]$. Then $e\circ j=\mathrm{id}$, and
$$
G_s(c)(t)=\bigl[\,y(\max(t,s)),\ (1-s)\,r(t)+s\,t/2\,\bigr],\qquad s\in[0,1],
$$
is a homotopy in $P$ from $c$ to $j(e(c))$; it is continuous at $t=0$, since the radius tends to $0$ there and $L$ is compact.

*Step 4.* By Proposition \ref{prop:local-links}(1), $|L|_T\simeq\operatorname{int}\sigma\times|L|_T\times(0,1)\simeq|F_\sigma(T)|$. $\square$

The same proof applies to paths that leave $|S|^\circ$ into the union $|\mathcal U|^\circ$ of a set $\mathcal U$ of strata above $S$, and gives $|F_\sigma(\mathcal U)|$ when the simplices of $U_\sigma$ in these strata form a locally closed set, as for an up-set $\mathcal U$.

::: {#cor:quinn .corollary name="Quinn's fibration condition"}
Let $S<T$ be strata, with $|S|^\circ$ connected. If the evaluation $\operatorname{holink}(X_{ST},|S|^\circ)\to|S|^\circ$ is a fibration, then $|F_\sigma(T)|\simeq|F_{\sigma'}(T)|$ for all $\sigma,\sigma'\in S$.
:::

**Proof.**
The fibres of a fibration over a path-connected base are homotopy equivalent; apply Proposition \ref{prop:holink}. $\square$

So Quinn's condition, imposed on one pair of strata at a time, gives the fibres of the weak homotopy transport property up to homotopy; the transport property asks in addition that these equivalences be realized by the restriction maps. In the other direction, we show that tameness, the other half of Quinn's definition, always holds, and that weak homotopy transport for the pair $S<T$ makes the projection of a neighborhood of $|S|^\circ$ onto $|S|^\circ$ a quasifibration with the local homotopy links as fibres.

We use the barycentric subdivision. Let $C=\overline S$, a subcomplex of $K$. A point $p\in|K|$ lies in the open simplex of $\operatorname{sd}K$ of a unique chain $c$ of simplices of $K$, with positive barycentric weights on the elements of $c$, and $p\in\operatorname{int}(\max c)$. As $C$ is closed under faces, $c$ is a chain $c_C$ in $C$ followed by a chain $c_{\mathrm{out}}$ of simplices not in $C$. Let $s(p)$ be the total weight on $c_{\mathrm{out}}$. If $s(p)<1$, then $p=(1-s)\pi(p)+s\,q(p)$, where $\pi(p)$ and $q(p)$ are the normalized parts of $p$ on $c_C$ and on $c_{\mathrm{out}}$; these are continuous where defined, by local finiteness. A simplex $\rho\supseteq\tau$ with $\tau\in S$ lies in $C$ if and only if $\mathcal S(\rho)=S$: if $\rho\in C$, then $S\leq\mathcal S(\rho)\leq S$. Hence, for $\tau\in S$, the simplices of $c_{\mathrm{out}}$ in a chain with $\max c_C=\tau$ range over the set $Q_\tau$ of simplices $\rho\supsetneq\tau$ with $\mathcal S(\rho)>S$. Put
$$
N=\{p\in X_{ST}\mid c_C\neq\varnothing,\ \max c_C\in S,\ s(p)<1\}.
$$

::: {#prop:tame .proposition name="Tameness and the neighborhood projection"}
Let $S<T$ be strata.

1. $N$ is an open neighborhood of $|S|^\circ$ in $X_{ST}$, and $h_t(p)=(1-(1-t)s)\,\pi(p)+(1-t)s\,q(p)$, that is, $s\mapsto(1-t)s$ with $\pi$ and $q$ fixed, is a deformation of $N$ into $|S|^\circ$ that fixes $|S|^\circ$ and keeps $N\setminus|S|^\circ$ in $|T|^\circ$ for $t<1$. So $|S|^\circ$ is tame in $X_{ST}$ in the sense of Quinn [@quinn1988].
2. The map $\pi:N\setminus|S|^\circ\to|S|^\circ$ has fibre over $b\in\operatorname{int}\tau$ homotopy equivalent to $|F_\tau(T)|$, and hence to $\operatorname{holink}_b(S,T)$.
3. If $r^T_{\sigma'\sigma}$ is a homotopy equivalence for all $\sigma\subseteq\sigma'$ in $S$, then $\pi:N\setminus|S|^\circ\to|S|^\circ$ is a quasifibration.
4. Under the hypothesis of (3), the evaluation $\operatorname{holink}(X_{ST},|S|^\circ)\to|S|^\circ$ is a quasifibration.
:::

**Proof.**
(1) If $p\in N$ has chain $c$, nearby points have chains $c'\supseteq c$, so $c'_C\supseteq c_C$, and $\max c'_C$ is a coface of $\max c_C\in S$ lying in $C$, hence in $S$; so $N$ is open in $X_{ST}$. A point of $|S|^\circ$ lies in $\operatorname{int}\tau$ with $\tau\in S\subseteq C$, so its chain lies in $C$, $s=0$, and it lies in $N$ and is fixed by $h_t$. For $p\in N\cap|T|^\circ$ and $t<1$, $h_t(p)$ has the same chain $c$, so it stays in $\operatorname{int}(\max c)\subseteq|T|^\circ$, and $h_1(p)=\pi(p)\in\operatorname{int}(\max c_C)\subseteq|S|^\circ$.

(2) Let $b\in\operatorname{int}\tau$, with chain $c_0$, $\max c_0=\tau$. The fibre $\pi^{-1}(b)$ consists of the points $(1-s)b+s\,q$ with $0<s<1$ and $q$ in the open simplex of a chain in $Q_\tau$ whose maximum lies in $T$, so $\pi^{-1}(b)\cong(0,1)\times\Phi_\tau$, where $\Phi_\tau\subseteq|\operatorname{sd}Q_\tau|$ is the union of these open simplices. In such a chain the elements in $T$ form a final segment, since a simplex between two simplices of $T$ lies in $T$. So every point of $\Phi_\tau$ is $(1-u)q'+u\,q''$ with $q''\in|\operatorname{sd}(Q_\tau\cap T)|$ and $0<u\leq1$, and $u\mapsto1$ deformation retracts $\Phi_\tau$ onto $|\operatorname{sd}(Q_\tau\cap T)|=|\operatorname{sd}(U_\tau\cap T)|\cong|\operatorname{sd}F_\tau(T)|$, naturally for the inclusions $Q_{\tau'}\subseteq Q_\tau$ when $\tau\subseteq\tau'$. By Proposition \ref{prop:holink}, this is also the homotopy type of $\operatorname{holink}_b(S,T)$.

(3) We use the criterion of Dold and Thom in the form of [@hatcher2002, Lemma 4K.3]: a subset $V\subseteq|S|^\circ$ is *distinguished* if $\pi$ is a quasifibration over $V$. Let $B_k\subseteq|S|^\circ$ be the union of the open simplices of $S$ of dimension at most $k$; it is closed in $|S|^\circ$, and $B_k\setminus B_{k-1}$ is the disjoint union of the open $k$-simplices of $S$. Over $\operatorname{int}\tau$, the description in (2) gives $\pi^{-1}(\operatorname{int}\tau)\cong\operatorname{int}\tau\times(0,1)\times\Phi_\tau$ over $\operatorname{int}\tau$, a product; so every open subset of $B_k\setminus B_{k-1}$ is distinguished. Let $\hat C$ be the subcomplex of faces of simplices of $S$ of dimension at most $k-1$, and split the weights of a point $p$ of $\pi^{-1}(B_k)$ as $(\alpha,\beta,s)$ on the parts of its chain in $\hat C$, in $C\setminus\hat C$, and outside $C$. Let $U\subseteq B_k$ be the set of points whose chain meets $\hat C$ with maximum in $S$, an open neighborhood of $B_{k-1}$ in $B_k$ as in (1), and let $D_t$ scale $\beta$ by $1-t$ against $\alpha$, keeping $\alpha+\beta$, and $H_t$ do the same on $\pi^{-1}(U)$, keeping $s$. Then $D_t$ deforms $U$ into $B_{k-1}$ fixing $B_{k-1}$, $H_t$ covers $D_t$, keeps points of $|T|^\circ$ in $|T|^\circ$, since $s>0$ and the chain keeps its maximum, and fixes $\pi^{-1}(B_{k-1})$. For $b\in U$ with $D_1(b)\in\operatorname{int}\tau_0$ and $b\in\operatorname{int}\tau'$, $\tau_0\subseteq\tau'$ in $S$, the map $H_1:\pi^{-1}(b)\to\pi^{-1}(D_1b)$ is $(1-s)b+s\,q\mapsto(1-s)D_1(b)+s\,q$, that is, $(0,1)\times\Phi_{\tau'}\subseteq(0,1)\times\Phi_{\tau_0}$, which by (2) and Proposition \ref{prop:local-links}(2) is the realization of $r^T_{\tau'\tau_0}$ up to homotopy equivalence, a homotopy equivalence by hypothesis. By induction on $k$, $B_{k-1}$ is distinguished; by the deformation part of the lemma, so is $U$; as $U$ and $B_k\setminus B_{k-1}$ are open in $B_k$ with distinguished intersection, $B_k$ is distinguished; and as every compact subset of $|S|^\circ$ lies in some $B_k$, $|S|^\circ$ is distinguished.

(4) Write $E=N\setminus|S|^\circ$, $H=\operatorname{holink}(X_{ST},|S|^\circ)$ and $\operatorname{ev}:H\to|S|^\circ$ for the evaluation. Define $\Psi:E\to H$ by $\Psi(p)(u)=h_{1-u}(p)$; by (1), $\Psi(p)$ starts at $h_1(p)=\pi(p)$ and lies in $|T|^\circ$ for $u>0$, so $\operatorname{ev}\circ\Psi=\pi$.

*$\Psi$ is a homotopy equivalence.* As in the proof of Proposition \ref{prop:holink}, there is a continuous $\varepsilon:H\to(0,1]$ with $\omega([0,\varepsilon(\omega)])\subseteq N$, since $N$ is an open neighborhood of $\omega(0)$; let $e(\omega)=\omega(\varepsilon(\omega))\in E$. Then $e\circ\Psi(p)=h_{1-\varepsilon}(p)$ is homotopic to $p$ in $E$ through $h_{\lambda(1-\varepsilon)}(p)$, $\lambda\in[0,1]$. Conversely, for $0<s\leq1$ let $\Theta_s(\omega)$ be the path that runs through $h_{1-t/s}\bigl(\omega(s\varepsilon)\bigr)$ for $t\in[0,s]$, from $\pi(\omega(s\varepsilon))$ to $\omega(s\varepsilon)$, and then through $\omega$ from $s\varepsilon$ to $1$, linearly reparametrized on $[s,1]$; and let $\Theta_0(\omega)=\omega$. Each $\Theta_s(\omega)$ lies in $H$, $\Theta_1=\Psi\circ e$ after shrinking the tail of $\omega$ back along itself in $|T|^\circ$, and $\Theta$ is continuous at $s=0$, since the first part has diameter at most that of the segment from $\omega(s\varepsilon)$ to $\pi(\omega(s\varepsilon))$, which tends to $0$. So $\Psi\circ e\simeq\mathrm{id}_H$.

*$\Psi$ is a homotopy equivalence on fibres.* Let $b\in\operatorname{int}\tau$ and $W=\operatorname{st}^\circ(\tau)$. The paths $\Psi(p)$, $p\in\pi^{-1}(b)$, stay in $W$, and the endpoint map $H_W\to W\cap|T|^\circ$ on the paths in $H$ over $b$ that stay in $W$ is a homotopy equivalence, by Steps 2 and 3 of the proof of Proposition \ref{prop:holink}; by Step 1 there, $H_W$ is homotopy equivalent to $\operatorname{ev}^{-1}(b)$. The composite of $\Psi$ with the endpoint map is the inclusion $\pi^{-1}(b)\subseteq W\cap|T|^\circ$, which is a homotopy equivalence: by (2), $\pi^{-1}(b)$ deformation retracts onto the slice $\{(1-s_0)b+s_0q\mid q\in|\operatorname{sd}(U_\tau\cap T)|\}$, which is homotopic in $W\cap|T|^\circ$, letting $s_0\to1$, to $|\operatorname{sd}(U_\tau\cap T)|\subseteq|U_\tau\cap T|^\circ=W\cap|T|^\circ$, a homotopy equivalence by Proposition \ref{prop:retract}.

Since $\operatorname{ev}\circ\Psi=\pi$, $\Psi$ maps the pair $(E,\pi^{-1}(b))$ to $(H,\operatorname{ev}^{-1}(b))$, and by the two facts above and the five lemma it induces isomorphisms of relative homotopy groups. As $\pi$ is a quasifibration by (3), $\pi_*(H,\operatorname{ev}^{-1}(b))\cong\pi_*(E,\pi^{-1}(b))\cong\pi_*(|S|^\circ,b)$, compatibly with $\operatorname{ev}$, so $\operatorname{ev}$ is a quasifibration. $\square$

So, for each pair of strata, the weak homotopy transport property gives Quinn's tameness and the quasifibration form of his fibration condition: the evaluation of the homotopy link is a quasifibration. Quinn asks for a Hurewicz fibration; the two agree up to weak equivalence, and whether the evaluation is a Hurewicz fibration we leave open. By Proposition \ref{prop:reduction}, the local homotopy transport property is no stronger than the weak one, in accordance with the fact that Quinn's conditions concern pairs of strata; the stratified homotopy links of Hughes [@hughes1999] likewise split stratum by stratum.

For homology, let $\mathcal U$ be a set of strata above $S$, and $X_{S\mathcal U}=|S|^\circ\cup|\mathcal U|^\circ$. For proper $\sigma\in S$, the **local homology of $X_{S\mathcal U}$ normal to $S$ at $\sigma$** is
$$
H_*^{S}(X_{S\mathcal U};\sigma)=H_*\bigl(\operatorname{st}^\circ(\sigma)\cap X_{S\mathcal U},\ \operatorname{st}^\circ(\sigma)\cap|\mathcal U|^\circ\bigr),
$$
and for $\sigma\subseteq\sigma'$ in $S$ the inclusion $\operatorname{st}^\circ(\sigma')\subseteq\operatorname{st}^\circ(\sigma)$ induces a map $H_*^{S}(X_{S\mathcal U};\sigma')\to H_*^{S}(X_{S\mathcal U};\sigma)$.

::: {#prop:local-homology .proposition name="Fibres and local homology"}
Let $\mathcal U$ be a set of strata above $S$ such that, for every $\sigma\in S$, the simplices of $U_\sigma$ in the strata of $\mathcal U$ form a locally closed set. Then $H_*^{S}(X_{S\mathcal U};\sigma)\cong\tilde H_{*-1}(|F_\sigma(\mathcal U)|)$, naturally in $\sigma$: under these isomorphisms, the map induced by $\sigma\subseteq\sigma'$ is induced by $r_{\sigma'\sigma}:F_{\sigma'}(\mathcal U)\to F_\sigma(\mathcal U)$. Here $\tilde H_{-1}(\varnothing)=\mathbb Z$.
:::

**Proof.**
By Lemma \ref{lem:open-star}, $\operatorname{st}^\circ(\sigma)\cap X_{S\mathcal U}\cong\operatorname{int}\sigma\times C^\circ(A)$, where $A\subseteq|\operatorname{lk}_K(\sigma)|$ is the union of the open simplices labelled $S$ or by a stratum of $\mathcal U$, since labels are constant along the open rays of the cone. This space is contractible, by the radial contraction to $\operatorname{int}\sigma\times\{*\}$ followed by a contraction of $\operatorname{int}\sigma$, and the same holds at $\sigma'$. So the connecting homomorphisms of the pairs are isomorphisms $H_*^{S}(X_{S\mathcal U};\sigma)\cong\tilde H_{*-1}(\operatorname{st}^\circ(\sigma)\cap|\mathcal U|^\circ)$, natural for the inclusion of pairs at $\sigma'$ into the pair at $\sigma$. By Proposition \ref{prop:local-links}(1) and (2), applied to the locally closed set of simplices of $U_\sigma$ in the strata of $\mathcal U$, the inclusion $\operatorname{st}^\circ(\sigma')\cap|\mathcal U|^\circ\subseteq\operatorname{st}^\circ(\sigma)\cap|\mathcal U|^\circ$ corresponds to $r_{\sigma'\sigma}$ up to homotopy equivalence. $\square$

So the weak local homology transport property says exactly that, for each $T>S$, the local homology of $X_{ST}$ normal to $S$ is locally constant along $S$ as a sheaf, that is, through the restriction maps; and the local property asks the same for $X_{S\mathcal U}$ for every set $\mathcal U$ of strata above $S$ (Proposition \ref{prop:reduction}), at least when the relevant sets are locally closed.

We now compare the levels with the literature.

1. *Branch level and exit paths.* By Proposition \ref{prop:holink}, the branches of $T$ at $\sigma$ are the local exit paths from a point of $\operatorname{int}\sigma$ into $T$, up to homotopy, and a branch of $T$ adjacent to a branch of $U$ records a factorization of exit paths through $U$. So the local branch transport property says that these local exit-path sets, with their compositions, are locally constant along $S$, as they are in the exit-path category of a conically stratified space [@treumann2009; @woolf2009]. By Proposition \ref{prop:reduction}, this already follows from the weak property.
2. *Homotopy level.* Quinn's homotopically stratified sets [@quinn1988] are defined by two conditions on each pair of strata: tameness, which always holds here (Proposition \ref{prop:tame}(1)), and a fibration condition on the homotopy links. By Corollary \ref{cor:quinn} and Proposition \ref{prop:tame}(3), the weak local homotopy transport property is close to the fibration condition from both sides: Quinn's condition makes the fibres equivalent along each stratum, and transport makes the evaluation of the homotopy link a quasifibration (Proposition \ref{prop:tame}(4)), that is, Quinn's condition up to weak equivalence. This is why we call such complexes homotopically stratified; whether the evaluation is even a Hurewicz fibration, and hence satisfies Quinn's condition exactly, is open.
3. *Homology level.* Rourke–Sanderson [@rourkesanderson1999, §5, §7] call a filtered PL space $X_0\subseteq\dots\subseteq X_n=X$ an $h$-stratification if the local homology $h_*(X,X\setminus x)$ is locally constant on each $X_j\setminus X_{j-1}$, where local constancy means that the map $h_*(X,X\setminus x)\cong h_*(X,X\setminus\operatorname{st}(x))\to h_*(X,X\setminus y)$, induced by the inclusion of a small star, is an isomorphism for $y$ near $x$ in the stratum. This is the same kind of comparison as ours, through the inclusion of star neighborhoods, but for the absolute local homology of the whole space. Their stronger variants test more subspaces: a *very strong* $h$-stratification asks the same for $h_*(X_k,X_k\setminus x)$ for all $k\geq j$, and the canonical filtration of Goresky–MacPherson [@goreskymacpherson1983] asks it for $X_j$ and for the complement $X\setminus X_j$, whose local homology is $h_{*-1}(\operatorname{lk}(x,X)\setminus\operatorname{lk}(x,X_j))$. The last group is, by Proposition \ref{prop:local-homology}, the homology of the fibre of the union of all strata above $X_j$. The homology transport properties ask the same local constancy for each higher stratum separately (weak property) and for every union of higher strata (local property), not only for the unions cut out by a filtration. Nanda [@nanda2020] and Asai–Shah [@asaishah] likewise work with the whole link. The local version sees how the strata are glued to each other: Example \ref{ex:monodromy} satisfies the weak homology property but not the local one.
4. *Conical stratifications.* A conically stratified space [@lurieHA, A.5] has all of the above at the homotopy level: its local exit-path $\infty$-category is that of the link, locally constant along the stratum. Combinatorially, conical structures imply local homotopy transport (Theorem \ref{thm:conical-transport}), but not conversely (Example \ref{ex:no-conical}).

## Conical structure

The transport properties control the fibres up to homology or homotopy. A conical structure asks for more: the link of a simplex should split, as a labelled complex, into the directions along the stratum and a normal part, up to subdivision. We use the standard notions of piecewise linear topology, applied to labelled complexes.

The conical structure is not needed for the transport properties. It makes the realization a conically stratified space (Theorem \ref{thm:conical-realization}), and it is strictly stronger than the transport properties (Example \ref{ex:no-conical}).

Let $A$ be a finite complex whose proper simplices all carry one label $S$, and let $N$ be a finite labelled complex whose labels are strata strictly above $S$. The **join** $A*N$ has the simplices $\alpha\sqcup\beta$ with $\alpha\in A$, $\beta\in N$, labelled by the label of $\beta$ if $\beta\neq\varnothing$ and by $S$ if $\beta=\varnothing$. Here the vertex sets of $A$ and $N$ are taken disjoint, and $A=A*\{\varnothing\}$ and $N=\{\varnothing\}*N$ are subcomplexes. We write $g$ for the labelling of $N$ and $\ell$ for that of $A*N$.

::: {#lem:join .lemma name="Join of labelled complexes"}
Let $A$, $N$ and $A*N$ be as above.

1. The labelling $\ell$ of $A*N$ is order-preserving.
2. For a proper $\alpha\in A$, the labelled link of $\alpha$ in $A*N$ is the join $\operatorname{lk}_A(\alpha)*N$ in the sense above. In particular, the tangential link of $\alpha$ is $\operatorname{lk}_A(\alpha)$.
:::

**Proof.**
(1) If $\alpha\sqcup\beta\subseteq\alpha'\sqcup\beta'$, then $\beta\subseteq\beta'$. If $\beta=\varnothing$, the label $S$ is below every label. Otherwise $g(\beta)\leq g(\beta')$.

(2) A simplex $\rho\sqcup\beta$ is disjoint from $\alpha$ with union in $A*N$ exactly when $\rho\in\operatorname{lk}_A(\alpha)$ and $\beta\in N$. Its label in the labelled link is $\ell\bigl((\alpha\cup\rho)\sqcup\beta\bigr)$, which is $S$ if $\beta=\varnothing$ and $g(\beta)$ otherwise. As all labels of $N$ lie strictly above $S$, the simplices labelled $S$ are those with $\beta=\varnothing$, which form $\operatorname{lk}_A(\alpha)$. $\square$

So in a join, the simplices of the tangential factor $A$ see the normal factor $N$ unchanged: by (2), the normal part of the link of $\alpha\in A$ is $\operatorname{lk}_A(\alpha)*N$ with its $N$-labels, and its fibre over $T$ is $\{\rho\sqcup\beta\mid g(\beta)=T\}=\operatorname{lk}_A(\alpha)*g^{-1}(T)$ with $\rho$ arbitrary.

A **subdivision** of a finite complex $L$ is a finite complex $L'$ with a homeomorphism $|L'|\to|L|$ that maps each simplex of $L'$ linearly into a simplex of $L$. The **carrier** of $\rho\in L'$ is the smallest simplex of $L$ containing the image of $\rho$. If $L$ is labelled, $L'$ is labelled by the labels of carriers; this labelling is order-preserving, because carriers are monotone. Two labelled complexes are **labelled PL isomorphic** if they have subdivisions that are isomorphic by a label-preserving simplicial isomorphism. By the theorem of Alexander and Newman [@alexander1930; @newman1926], PL isomorphism is generated by stellar subdivisions and their inverses, so it is a combinatorial relation.

::: {#def:conical .definition name="Conical structure"}
Let $\sigma\in K$ be proper and $S=\mathcal S(\sigma)$. A **conical structure** at $\sigma$ is a finite labelled complex $N_\sigma$ whose labels are strata strictly above $S$, the **normal link** $\operatorname{lk}^{\perp}(\sigma)=N_\sigma$, together with a labelled PL isomorphism
$$
h_\sigma:\operatorname{lk}_K(\sigma)\;\cong\;\operatorname{lk}^{\parallel}(\sigma)*N_\sigma
$$
that is the identity on $\operatorname{lk}^{\parallel}(\sigma)$. We say that $\mathcal S$ has **conical structures** if there is a conical structure at every proper simplex.
:::

Here $\operatorname{lk}_K(\sigma)$ is labelled by $\mathcal S_\sigma$, and $\operatorname{lk}^{\parallel}(\sigma)$ carries the label $S$, as it does in $\operatorname{lk}_K(\sigma)$ by Corollary \ref{cor:tangential}. That $h_\sigma$ is the identity on $\operatorname{lk}^{\parallel}(\sigma)$ means that the subdivisions of the two sides induce the same subdivision of $\operatorname{lk}^{\parallel}(\sigma)$, and the isomorphism restricts to the identity on it.

At a maximal simplex of its stratum, $\operatorname{lk}^{\parallel}(\sigma)=\{\varnothing\}$, and $N_\sigma=\operatorname{lk}_K(\sigma)$ with $h_\sigma$ the identity is a conical structure; so the condition concerns only the non-maximal simplices of each stratum. In Example \ref{ex:tunnel}, the link of a boundary vertex is a disk, its tangential link is the boundary circle, and the disk is PL isomorphic to the cone on that circle, that is, to the join with a single vertex labelled $B$. In the pinched example, the link of $p$ is an annulus labelled $B$ in its interior, whose two boundary circles (from the outer sphere and from the wall) form the tangential link. There is no conical structure at $p$: as in the example below, the open star of a boundary point forces $|N_p|$ to be a single point, and the join of two circles with a point is two disks glued at a point, not an annulus.

::: {.proposition name="Conical structure is hereditary"}
Let $\sigma\in K$ and let $\tau$ be a proper simplex of $\operatorname{lk}_K(\sigma)$. A conical structure of $\mathcal S$ at $\sigma\cup\tau$ is the same as a conical structure of the link stratification $\mathcal S_\sigma$ at $\tau$, with the same normal link. In particular, if $\mathcal S$ has conical structures, then so does $\mathcal S_\sigma$ for every $\sigma\in K$, and so does every iterated link stratification.
:::

**Proof.**
By Proposition \ref{prop:link-hered}, $\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(\tau)=\operatorname{lk}_K(\sigma\cup\tau)$, and the labelled link of $\tau$ in $\mathcal S_\sigma$ is $\mathcal S_{\sigma\cup\tau}$. Since $\mathcal S_\sigma$ is a combinatorial stratification of the link, Corollary \ref{cor:tangential} applies to it: the tangential link of $\tau$ with respect to $\mathcal S_\sigma$ consists of $\varnothing$ and the proper $\rho$ with $\mathcal S_\sigma(\tau\cup\rho)=\mathcal S_\sigma(\tau)$, that is, $\mathcal S(\sigma\cup\tau\cup\rho)=\mathcal S(\sigma\cup\tau)$. By the same lemma for $\mathcal S$, this is $\operatorname{lk}^{\parallel}(\sigma\cup\tau)$, with the same label. So both definitions ask for a labelled PL isomorphism between the same labelled complexes, $\operatorname{lk}_K(\sigma\cup\tau)$ and $\operatorname{lk}^{\parallel}(\sigma\cup\tau)*N$, fixing the same subcomplex, with $N$ labelled by strata strictly above $\mathcal S(\sigma\cup\tau)$. For $\sigma=\varnothing$ the statement is trivial, and iterating gives the last claim. $\square$

The statement concerns the link stratification $\mathcal S_\sigma$, whose strata are the fibres of $\mathcal S_\sigma$, not the link partition $\pi_0\mathcal S_\sigma$ into branches, whose labels are finer.

A conical structure determines the fibres up to homotopy and makes the transport maps homotopy equivalences (Proposition \ref{prop:normal-links} and Theorem \ref{thm:conical-transport} below). In the other direction, no transport property gives conical structures: the following example has the local homotopy transport property, the strongest of them, but no conical structure at one vertex.

::: {#ex:no-conical .example name="Local homotopy transport does not give a conical structure"}
Let $K$ triangulate the closed half-plane $H=\mathbb R\times[0,\infty)$, with $S$ the boundary line and $T$ the open half-plane, so that $T>S$. Choose a vertex $v$ on the line, a triangle $vqy$ of $T$ with $q,y$ in the open half-plane, and attach a solid tetrahedron $vqyz$ along this triangle, with a new vertex $z$; all simplices of the tetrahedron not in $H$ are put into $T$. This is a combinatorial stratification.

The local homotopy transport property holds, and hence the local homology transport property. Away from $v$ nothing changed. At $v$, the fibre $F_v(T)$ is the arc of the link of $v$ in $H$ with its endpoints removed, together with the triangle $qyz$ attached along the edge $qy$; it is contractible. For an edge $e=vx$ of $S$, $F_e(T)$ is a single vertex, and the transport map $F_e(T)\to F_v(T)$ is a map from a point to a contractible poset, hence a homotopy equivalence.

But there is no conical structure at $v$. Here $\operatorname{lk}^{\parallel}(v)=\{x,x'\}$ consists of the two neighbours of $v$ on the line. Suppose $\operatorname{lk}_K(v)\cong\{x,x'\}*N$ by a labelled PL isomorphism fixing $x$. In $|\operatorname{lk}_K(v)|$, the open star of $x$ is a half-open arc, while in the join it is the open cone $C^\circ(|N|)$. Hence $|N|\times(0,1)$ is homeomorphic to an open interval, so $|N|$ is a single point and the join is an arc. But $|\operatorname{lk}_K(v)|$ contains the triangle $qyz$, and a polyhedron containing a $2$-simplex is not homeomorphic to an arc. The fin $qyz$ is seen from $v$ but from no edge of $S$.
:::

The local homotopy transport property is the homotopy version of a conical structure, and the local homology transport property its homology version. In a join, the tangential factor carries no homotopy information: the fibre of $T$ in $\operatorname{lk}^{\parallel}(\sigma)*N_\sigma$ at the cone point is the poset of simplices $\rho\sqcup\beta$ with $\rho\in\operatorname{lk}^{\parallel}(\sigma)$, including $\rho=\varnothing$, and $\beta\in N_\sigma^{-1}(T)$, that is, the product $\operatorname{lk}^{\parallel}(\sigma)\times N_\sigma^{-1}(T)$. The first factor has the least element $\varnothing$, so the fibre is homotopy equivalent to $N_\sigma^{-1}(T)$. Read up to homotopy, a conical structure therefore only says that each fibre looks like a normal fibre, compatibly along the stratum.

::: {#rem:hconical .remark name="Homotopy conical structures"}
Call a **homotopy conical structure** along a stratum $S$ a family of spaces $N_\sigma(T)$, for $\sigma\in S$ and $T>S$, with homotopy equivalences $h_\sigma:N_\sigma(T)\to|F_\sigma(T)|$ and $n_{\sigma'\sigma}:N_{\sigma'}(T)\to N_\sigma(T)$ for $\sigma\subseteq\sigma'$ in $S$, such that $|r_{\sigma'\sigma}|\circ h_{\sigma'}\simeq h_\sigma\circ n_{\sigma'\sigma}$. By two-out-of-three, $S$ has one if and only if it has the local homotopy transport property: conversely, take $N_\sigma(T)=|F_\sigma(T)|$, $h_\sigma=\operatorname{id}$ and $n_{\sigma'\sigma}=|r_{\sigma'\sigma}|$. The same holds for homology. The compatibility is essential. Asking only that each $F_\sigma(T)$ be homotopy equivalent to a fixed space does not give the local homotopy transport property, since $r_{\sigma'\sigma}$ may fail to be a homotopy equivalence between spaces of the same homotopy type. Nor can the normal fibres be taken constant with $n_{\sigma'\sigma}=\operatorname{id}$ in general: the maps $n_{\sigma'\sigma}$ carry the monodromy, and a constant choice would make it trivial, as for the core circle of a Möbius band, around which the two branches of the complement are exchanged.
:::

<!-- rewrite3 TODO (open, optional): a criterion for conical structures in terms of the restriction maps, e.g. collapsible inclusions. -->

::: {#def:conically-stratified .definition name="Conically stratified space"}
A space $X$ partitioned into strata indexed by a poset is **conically stratified** if for every stratum $S$ and every $x\in S$ there are an open neighborhood $U$ of $x$, a space $Z$, a space $Y$ stratified by strata strictly above $S$, and a stratum-preserving homeomorphism
$$
Z\times C^\circ(Y)\xrightarrow{\;\cong\;}U
$$
carrying $Z\times\{*\}$ onto $U\cap S$ [@lurieHA, Def. A.5.5]. In the classical definition, $Z=\mathbb R^d$, which forces $S$ to be a $d$-manifold near $x$.
:::

The combinatorial conical structure of the previous section realizes to a product decomposition of the open star, which puts all directions along the stratum into the first factor and only directions into strictly higher strata into the cone. We first record that cones turn joins into products.

::: {#lem:cone-join .lemma name="Cone on a join"}
Let $A$ and $B$ be compact spaces. The map
$$
\Phi:C^\circ(A*B)\longrightarrow C^\circ(A)\times C^\circ(B),
\qquad
\bigl[(1-s)a+sb,\;r\bigr]\longmapsto\Bigl(\bigl[a,\tfrac{r(1-s)}{m}\bigr],\bigl[b,\tfrac{rs}{m}\bigr]\Bigr),
\quad m=\max(1-s,s),
$$
is a homeomorphism. It sends the cone point to $(*,*)$, the points with $s=0$ to $C^\circ(A)\times\{*\}$, and the points with $s>0$, $r>0$ to $C^\circ(A)\times\bigl(C^\circ(B)\setminus\{*\}\bigr)$, preserving the $B$-coordinate $b$.
:::

**Proof.**
Write $u=r(1-s)/m$ and $v=rs/m$. Then $\max(u,v)=r$ and, for $r>0$, $s=v/(u+v)$, so $(r,s)\mapsto(u,v)$ is a bijection from $(0,1)\times[0,1]$ onto $[0,1)^2\setminus\{(0,0)\}$, sending $r\to0$ to $(u,v)\to(0,0)$. The map is compatible with the identifications: for $s=0$ the coordinate $b$ is forgotten in $A*B$ and $v=0$ forgets it in $C^\circ(B)$; for $s=1$ the same holds for $a$ and $u=0$; for $r=0$ both sides are cone points. Hence $\Phi$ is a well-defined bijection with inverse $\bigl([a,u],[b,v]\bigr)\mapsto\bigl[(1-s)a+sb,r\bigr]$, $r=\max(u,v)$, $s=v/(u+v)$. Both maps are continuous, since they are induced by continuous maps of compact spaces before the identifications, and the quotient topologies are the usual ones for compact Hausdorff spaces. $\square$

::: {#prop:realization .proposition name="Realization of a conical structure"}
Let $\sigma\in K$ be proper with $S=\mathcal S(\sigma)$, and suppose there is a conical structure at $\sigma$. Then there is a stratum-preserving homeomorphism
$$
\operatorname{st}^\circ(\sigma)\;\cong\;Z_\sigma\times C^\circ(|N_\sigma|),
\qquad
Z_\sigma=S\cap\operatorname{st}^\circ(\sigma)\cong\operatorname{int}\sigma\times C^\circ\bigl(|\operatorname{lk}^{\parallel}(\sigma)|\bigr),
$$
carrying $Z_\sigma\times\{*\}$ onto $Z_\sigma$, where a point of $|N_\sigma|$ in the interior of a simplex carries the label of that simplex.
:::

**Proof.**
The realization of $h_\sigma$ is a homeomorphism $|h_\sigma|:|\operatorname{lk}_K(\sigma)|\to|\operatorname{lk}^{\parallel}(\sigma)|*|N_\sigma|$, the identity on $|\operatorname{lk}^{\parallel}(\sigma)|$, and it preserves labels, where a point carries the label of the simplex in whose interior it lies: subdivision labels are labels of carriers. In the join $|\operatorname{lk}^{\parallel}(\sigma)|*|N_\sigma|$, a point $(1-s)a+sb$ has the label of $b$ if $s>0$ and the label $S$ if $s=0$.

By Lemma \ref{lem:open-star}, $\phi_\sigma:\operatorname{st}^\circ(\sigma)\cong\operatorname{int}\sigma\times C^\circ(|\operatorname{lk}_K(\sigma)|)$, and the stratum of $(x',[y,t])$ is $S$ if $t=0$ and the label of $y$ if $t>0$. Applying $C^\circ(|h_\sigma|)$ in the second factor and then Lemma \ref{lem:cone-join} with $A=|\operatorname{lk}^{\parallel}(\sigma)|$, $B=|N_\sigma|$, we obtain
$$
\operatorname{st}^\circ(\sigma)\;\cong\;\operatorname{int}\sigma\times C^\circ(A)\times C^\circ(B).
$$
A point $(x',[a,u],[b,v])$ with $v>0$ comes from a join point with $s>0$, and its stratum is the label of $b$, strictly above $S$. A point with $v=0$ comes from $s=0$ or from the cone point, and its stratum is $S$. Hence the points of $S$ are exactly those with $v=0$, which form $\operatorname{int}\sigma\times C^\circ(A)\times\{*\}$, and this set corresponds to $Z_\sigma$ under $\phi_\sigma$, because $|h_\sigma|$ is the identity on $A$. $\square$

If $S$ is a PL $d$-manifold near $\sigma$, then $|\operatorname{lk}^{\parallel}(\sigma)|$ is a sphere of dimension $d-\dim\sigma-1$, and since $C^\circ(S^{k-1})\cong\mathbb R^k$,
$$
\operatorname{st}^\circ(\sigma)\;\cong\;\mathbb R^{d}\times C^\circ(|N_\sigma|),
$$
the classical chart of a conically stratified space. In general $Z_\sigma$ need not be a ball, since branching strata are allowed.

The transport properties alone already give a normal fibre up to homotopy, without a conical structure.

::: {#cor:normal-fibres .corollary name="Normal fibres"}
Suppose $S$ has the local homology transport property, let $\sigma\in S$, and let $\sigma_{\max}\supseteq\sigma$ be a maximal simplex of $S$. Then for every $T>S$,
$$
H_*(F_\sigma(T))\cong H_*(F_{\sigma_{\max}}(T)),
$$
and under the local homotopy transport property, $F_\sigma(T)\simeq F_{\sigma_{\max}}(T)$.
:::

**Proof.**
Apply Definition \ref{def:transport} to $\sigma\subseteq\sigma_{\max}$. $\square$

At $\sigma_{\max}$ the tangential link is $\{\varnothing\}$, so every simplex of $\operatorname{lk}_K(\sigma_{\max})$ carries a label strictly above $S$, and $F_{\sigma_{\max}}(T)$ is purely normal.

Geometrically, under the local homotopy transport property, the fibre at $\sigma$ is "normal fibre $\times$ tangential disk" up to homotopy, where the tangential disk is spanned by the directions of $\sigma_{\max}\setminus\sigma$. The normal fibres at two maximal simplices of $S$ are related through a zigzag of transport maps along a path in $S$, so they are homotopy equivalent. A genuine product decomposition, rather than one up to homotopy, would require $S$ to be a manifold near $\sigma$; we do not assume this.

::: {#prop:normal-links .proposition name="Normal links and fibres"}
If there is a conical structure at $\sigma$, then for every $T>S$, the union of the open simplices of $N_\sigma$ labelled $T$ is homotopy equivalent to the fibre $F_\sigma(T)$.
:::

**Proof.**
Under $|h_\sigma|$, the points of $|\operatorname{lk}_K(\sigma)|$ with label $T$ are the points $(1-s)a+s\,y$ of the join with $s>0$ and $y$ in the part $L_T$ of $|N_\sigma|$ labelled $T$. This set is $|\operatorname{lk}^{\parallel}(\sigma)|*L_T$ minus $|\operatorname{lk}^{\parallel}(\sigma)|$, which deformation retracts onto $L_T$ by pushing $s$ to $1$. On the other hand, the points of $|\operatorname{lk}_K(\sigma)|$ with label $T$ form the union of the open simplices of $F_\sigma(T)$, which deformation retracts onto the order complex of $F_\sigma(T)$ by Proposition \ref{prop:retract}, since $F_\sigma(T)$ is locally closed in $\operatorname{lk}_K(\sigma)$. $\square$


A conical structure at $\sigma$ alone already makes every transport map out of $\sigma$ along $S$ a homotopy equivalence.

::: {#thm:conical-transport .theorem name="Conical structures give local homotopy transport"}
Let $\sigma\in S$ and suppose there is a conical structure at $\sigma$. Then for every $\sigma'\supsetneq\sigma$ in $S$ and every $T>S$, the transport map $r^T_{\sigma'\sigma}:F_{\sigma'}(T)\to F_\sigma(T)$ is a homotopy equivalence. In particular, if $\mathcal S$ has conical structures, then it has the local homotopy transport property, by Proposition \ref{prop:reduction}, and hence the local homology transport property.
:::

**Proof.**
Let $L=\operatorname{lk}_K(\sigma)$, labelled by $\mathcal S_\sigma$, so that $F_\sigma(T)$ is the set of simplices of $L$ labelled $T$, and let $\alpha=\sigma'\setminus\sigma$. Then $\alpha\in\operatorname{lk}^{\parallel}(\sigma)$, and $r_{\sigma'\sigma}$, $\tau\mapsto\alpha\cup\tau$, is an isomorphism of $F_{\sigma'}(T)$ onto the subposet $G$ of simplices of $F_\sigma(T)$ containing $\alpha$, which is locally closed. By Proposition \ref{prop:retract}, $r_{\sigma'\sigma}$ is a homotopy equivalence if and only if the inclusion
$$
\operatorname{st}^\circ_L(\alpha)\cap|L|_T=|G|^\circ\;\subseteq\;|F_\sigma(T)|^\circ=|L|_T
$$
is one. Let $x$ be the barycenter of $\alpha$. Let $A=\operatorname{lk}^{\parallel}(\sigma)$, $N=N_\sigma$ and $J=A*N$, labelled as in Lemma \ref{lem:join}. The conical structure gives subdivisions $L'$ of $L$ and $J'$ of $J$ and a label-preserving isomorphism $h:L'\cong J'$ that is the identity on the common subdivision of $A$; after a stellar subdivision at $x$ on both sides, $x$ is a vertex of both and $h(x)=x$. Since $|h|$ preserves labels, it maps $|L|_T$ onto $|J|_T$ and $\operatorname{st}^\circ_{L'}(x)$ onto $\operatorname{st}^\circ_{J'}(x)$. By Lemma \ref{lem:small-stars}, applied in $L$ and in $J$, where $\alpha$ is also a simplex, it suffices to show that the inclusion
$$
\operatorname{st}^\circ_J(\alpha)\cap|J|_T\;\subseteq\;|J|_T
$$
is a homotopy equivalence. A point of $|J|_T$ is $(1-t)a+t\,n$ with $n\in|N|_T$ and $0<t\leq1$, where $a\in|A|$ is irrelevant for $t=1$; the map $\pi:(1-t)a+t\,n\mapsto n$ is a deformation retraction of $|J|_T$ onto $|N|_T$, by pushing $t$ to $1$. The open star of $\alpha$ in $J$ consists of the open simplices $\alpha'\sqcup\beta$ with $\alpha\subseteq\alpha'$, so its part labelled $T$ is the set of points with $a\in\operatorname{st}^\circ_A(\alpha)$, $n\in|N|_T$ and $0<t<1$, homeomorphic to $\operatorname{st}^\circ_A(\alpha)\times|N|_T\times(0,1)$; on it, $\pi$ is the projection to the middle factor, a homotopy equivalence because $\operatorname{st}^\circ_A(\alpha)\cong\operatorname{int}\alpha\times C^\circ(|\operatorname{lk}_A\alpha|)$ is contractible. By two-out-of-three the inclusion is a homotopy equivalence. $\square$

The proof uses the conical structure only at the lower simplex $\sigma$. The converse fails, by Example \ref{ex:no-conical}: there the local homotopy transport property holds and $v$ has no conical structure. So conical structures, local homotopy transport and local homology transport form a strictly decreasing chain of conditions.

::: {#thm:conical-realization .theorem name="Conical structures give a conically stratified realization"}
If $\mathcal S$ has conical structures, then the partition $\{|S|^\circ\}_{S\in\mathcal S}$ of $|K|$ is conically stratified, and for every proper $\sigma$ and every $x\in\operatorname{int}\sigma$ the whole open star $\operatorname{st}^\circ(\sigma)\cong Z_\sigma\times C^\circ(|N_\sigma|)$ is a conical chart at $x$.
:::

**Proof.**
First, the strata form a stratification in the topological sense: for an up-set $\mathcal U\subseteq\mathcal S$, the union of the $|S|^\circ$ with $S\in\mathcal U$ is open in $|K|$. Indeed, its complement is $|D|^\circ$ with $D=\bigcup_{S\notin\mathcal U}S$, and $\overline D\setminus\{\varnothing\}=D$, because the closure of a stratum consists of strata below it, which are not in $\mathcal U$. By Proposition \ref{prop:closure}, $|D|^\circ=|\overline D|^\circ$ is closed. Every $x\in|K|$ lies in $\operatorname{int}\sigma$ for exactly one proper $\sigma$, and Proposition \ref{prop:realization} gives the chart, with $Z=Z_\sigma$, $Y=|N_\sigma|$ and $U=\operatorname{st}^\circ(\sigma)$. $\square$

Without conical structures the realization need not be conically stratified. In Example \ref{ex:no-conical}, a chart $Z\times C^\circ(Y)$ at $v$ would contain an interior point of the tetrahedron, which has a neighborhood homeomorphic to $\mathbb R^3$; by the product structure, so would points $(z,y_0,t)$ converging to points $z\neq v$ of the line, where the space is a half-plane. This contradicts invariance of domain.

A conical chart $U\cong Z\times C^\circ(Y)$ is a local trivialization: near $x$, a neighborhood of the stratum is a product of a piece of the stratum with one fixed normal cone. Glued along $S$, the charts make a neighborhood of $S$ a bundle of cones over $S$, whose structure group consists of stratum-preserving homeomorphisms of the link acting radially. For a submanifold whose link is a sphere this is a tubular neighborhood, and for Whitney stratified spaces Thom–Mather theory provides such bundles for every stratum [@mather2012]. Transport along $S$ is parallel transport in this bundle, and its action on the components of the strata of the link is the monodromy of the branches. The combinatorial theory produces only the homotopy shadow of this bundle: under the local homotopy transport property, the fibres $F_\sigma(T)$ along $S$ all agree up to homotopy with the typical fibre $F_{\sigma_{\max}}(T)$ at a maximal simplex (Corollary \ref{cor:normal-fibres}), which is the fibration condition of Quinn's homotopically stratified sets.


# Construction

Let $K$ be a finite simplicial complex, $\mathcal P$ a partition of its proper simplices, for instance the fibre partition of a labelling by marked subcomplexes, and $\mathcal E$ a transport class. We describe an algorithm that refines $\mathcal P$ to a combinatorial stratification with the local $\mathcal E$-transport property. Such a refinement always exists: in the partition into single simplices, no stratum contains two distinct simplices, so the transport condition is vacuous, and this partition is a stratification refining $\mathcal P$, as in the proof of Proposition \ref{prop:csr}. The point is to refine only where the transport condition forces it. The construction works from the top of the frontier order downwards, since the condition on a stratum $S$ involves only $S$ and the strata above it.

## The algorithm

::: {#def:bad .definition name="Bad simplices and bad pairs"}
Let $\mathcal S$ be a combinatorial stratification of $K$, $S\in\mathcal S$ and $\mathcal E$ a transport class. A pair $\sigma\subsetneq\sigma'$ in $S$ is a **bad pair** if the restriction $r^{\mathcal W}_{\sigma'\sigma}$ is not in $\mathcal E$ for some set $\mathcal W$ of branches at $\sigma$ of strata above $S$, and $\sigma$ is then **bad**. We write $B(S)$ for the set of bad simplices of $S$, and $\overline B(S)$ for the **closed bad set**, the set of simplices of $S$ that are faces of bad simplices.
:::

Thus $S$ has the local $\mathcal E$-transport property if and only if $B(S)=\varnothing$.

If $\mathcal E$ is closed under composition, as are the four classes of Definition \ref{def:levels}, then failures can be traced to one-vertex steps $\tau\subsetneq\tau\cup\{w\}$ in $S$. A face inclusion $\sigma\subsetneq\sigma'$ factors into such steps, all of whose intermediate simplices lie in $S$ by Lemma \ref{lem:monotone}, and $r_{\sigma'\sigma}$ is the composite of their transport maps; so if $r_{\sigma'\sigma}$ fails, some step $\tau\subsetneq\tau\cup\{w\}$ with $\sigma\subseteq\tau$ fails. In particular $B(S)=\varnothing$ if and only if no one-vertex step in $S$ fails.

But the failing step need not start at $\sigma$, so a simplex all of whose direct one-vertex steps $\sigma\subsetneq\sigma\cup\{w\}$ are valid can still be bad: a vertex can be bad although both edges from it in $S$ are good, when the failure sits on a triangle above them. If $\mathcal E$ also has right cancellation and its maps are bijective on components, conversely every face in $S$ of the lower simplex $\tau$ of a failing step is bad, so $B(S)$ is the set of these faces.

The algorithm splits off the closed bad set. A maximal simplex of $S$ is not bad and is not a face of another simplex of $S$, so $S\setminus\overline B(S)$ contains the maximal simplices of $S$ and is nonempty, and $\overline B(S)=\varnothing$ if and only if $B(S)=\varnothing$. No simplex of $S\setminus\overline B(S)$ is a face of a simplex of $\overline B(S)$, and every simplex of $\overline B(S)$ is a face of a maximal simplex of $S$. So the partition $\{\overline B(S),S\setminus\overline B(S)\}$ of $S$ satisfies the frontier condition, with $\overline B(S)<S\setminus\overline B(S)$: a closed singular part below an open regular part.

Deciding whether a simplex is bad is a finite computation in its link:

- **Local frontier and branch transport.** By Proposition \ref{prop:reduction}, single strata suffice. Compute the components of $F_\sigma(T)$ and $F_{\sigma'}(T)$, for instance by union–find on the simplices of $\operatorname{lk}_K(\sigma)$, and check whether $\pi_0r_{\sigma'\sigma}$ is surjective, respectively bijective.
- **Local homology transport.** By Proposition \ref{prop:reduction}, unions of whole strata suffice. For every set $\mathcal U$ of strata above $S$, compute $(r_{\sigma'\sigma})_*$ on $H_*(F_\bullet(\mathcal U);\mathbb Z)$ of the order complexes by Smith normal form. The homological version of the test of Remark \ref{rem:test} gives a sufficient condition that avoids computing the map.
- **Local homotopy transport.** Single strata suffice again, but there is no algorithm in general. In the complex $K=u*(A\cup\{v,vw\})$, with $A$ a finite complex, $w$ a vertex of $A$, and the strata $\{v\}$, $\{u,uv\}$ and the rest, the fibre $F_{uv}(T)$ is a point and $F_u(T)\simeq A$, so the local homotopy transport property holds if and only if $A$ is contractible, which is undecidable for finite complexes of dimension at least $5$ by a theorem of Novikov [@vkf1974, §10; @tancer2016, Appendix]. The same complex shows that the local homology transport property amounts to the acyclicity of $A$, which is decidable.

The cost of the tests at $\sigma$ is bounded in terms of the size of $\operatorname{lk}_K(\sigma)$. For the first two classes it is polynomial in that size; at the homology level it is polynomial for each set $\mathcal U$, and there are $2^m$ sets for $m$ strata meeting the link.

Splitting a stratum can break the frontier condition, so after each split the partition is repaired by a refinement method. For partitions $\mathcal A$ and $\mathcal B$ write $\mathcal A\wedge \mathcal B$ for their common refinement, whose pieces are the nonempty intersections of a piece of $\mathcal A$ with a piece of $\mathcal B$.

::: {#def:refinement-methods .definition name="Refinement methods"}
A **refinement method** assigns to every partition $\mathcal P$ of $K\setminus\{\varnothing\}$ a combinatorial stratification $\mathcal P^\Psi$ such that

1. (refining) $\mathcal P^\Psi$ refines $\mathcal P$;
2. (stable) $(\mathcal P^\Psi)^\Psi=\mathcal P^\Psi$;
3. (local below) if $\mathcal S^\Psi=\mathcal S$, $S\in\mathcal S$, and $\mathcal P'$ is obtained from $\mathcal S$ by partitioning $S$ further, then $\mathcal P'^{\Psi}$ agrees with $\mathcal S$ outside $\overline S$, that is, on the strata $T\not\leq S$, and no stratum of $\mathcal P'^{\Psi}$ in $\overline S$ lies above a stratum outside $\overline S$.

It is **absorbing** if $\bigl(\mathcal A^\Psi\wedge \mathcal B\bigr)^\Psi=(\mathcal A\wedge \mathcal B)^\Psi$ for all partitions $\mathcal A,\mathcal B$. A stratification $\mathcal S$ with $\mathcal S^\Psi=\mathcal S$ is **$\Psi$-stable**.
:::

::: {#prop:psi .proposition name="Coarsest refinements are refinement methods"}
The coarsest stratified refinement $\mathcal P\mapsto\mathcal P^\natural$ and the coarsest refinement with connected strata $\mathcal P\mapsto\mathcal P^{c}$ are absorbing refinement methods.
:::

**Proof.**
Call a stratification admissible if it is arbitrary, respectively has connected strata. By Proposition \ref{prop:csr}, $\mathcal P^\Psi$ is the coarsest admissible stratification refining $\mathcal P$, so (1) holds, and $\mathcal S^\Psi=\mathcal S$ exactly for admissible $\mathcal S$, which gives (2).

(3) By Corollary \ref{cor:lc}, $D=\overline S\setminus\{\varnothing\}$ is the union of the strata $R\leq S$, and it is closed under faces. Let $\mathcal Q$ consist of the strata of $\mathcal S$ outside $D$ together with the single simplices of $D$, that is, $\mathcal P'$ with every piece inside $D$ broken into single simplices. So $\mathcal Q$ refines $\mathcal P'$, and it is a stratification: if a stratum $T$ outside $D$ met $\overline{\{\sigma\}}$ for some $\sigma\in D$, it would contain a face of $\sigma$, which lies in $D$; a single simplex meeting $\overline T$ lies in $\overline T$; and pairs of strata outside $D$ satisfy the frontier condition as in $\mathcal S$. It is admissible, since single simplices are connected, so it refines $\mathcal P'^{\Psi}$. A stratum $T$ outside $D$ is a piece of $\mathcal P'$ and of $\mathcal Q$, so the piece of $\mathcal P'^{\Psi}$ containing $T$ lies in $T$ and contains $T$. The remaining strata of $\mathcal P'^{\Psi}$ lie in $D$. Finally, if a stratum $A\subseteq D$ satisfied $T\leq A$ for some $T$ outside $D$, then $T$ would meet $\overline A\subseteq D$, which is impossible.

Absorbing: $(\mathcal A\wedge \mathcal B)^\Psi$ is admissible and refines $\mathcal A$, so it refines $\mathcal A^\Psi$; it also refines $\mathcal B$, hence $\mathcal A^\Psi\wedge \mathcal B$, and therefore the coarsest admissible refinement $\bigl(\mathcal A^\Psi\wedge \mathcal B\bigr)^\Psi$ of $\mathcal A^\Psi\wedge \mathcal B$. Conversely, $\bigl(\mathcal A^\Psi\wedge \mathcal B\bigr)^\Psi$ is admissible and refines $\mathcal A\wedge \mathcal B$, so it refines $(\mathcal A\wedge \mathcal B)^\Psi$. $\square$

From now on we fix a refinement method $\Psi$.

Call a stratum $S$ **settled** if $B(S)=\varnothing$ and every stratum above $S$ is settled. The algorithm keeps a stratification and a set of settled strata.

```
Input:  a finite complex K, a partition P of its proper simplices,
        a transport class E with a test for membership,
        a refinement method Psi.
Output: a Psi-stable stratification Strat refining P
        with the local E-transport property.

Strat := P^Psi;  settled := {}
while some stratum of Strat is not settled:
    choose an unsettled stratum S of Strat
        all of whose strata above are settled
    compute the closed bad set Bbar(S)
    if Bbar(S) is empty:
        settled := settled + {S}
    else:
        Strat := (Strat with S replaced by Bbar(S) and S \ Bbar(S))^Psi
return Strat
```

A stratum $S$ as in the loop exists, since $\mathcal S$ is finite and the frontier order is a partial order: take an unsettled stratum that is maximal among the unsettled ones.

::: {#thm:construction .theorem name="Construction"}
For every finite $K$, partition $\mathcal P$, transport class $\mathcal E$ and refinement method $\Psi$, the algorithm terminates after at most $2|K|$ passes through the loop. Its output is a $\Psi$-stable stratification refining $\mathcal P$ with the local $\mathcal E$-transport property.
:::

**Proof.**
*Settled strata stay settled.* Suppose $S$ is split in some pass. Every settled stratum $T$ satisfies $T\not\leq S$, since otherwise $S$ would be an unsettled stratum above $T$. Since $\Psi$ is local below, $T$ survives as a stratum, and no new stratum lies above $T$. The strata above $T$ are settled and survive as well, so the fibres $F_\sigma(R)$ for $\sigma\in T$ and $R>T$, and hence $B(T)=\varnothing$, are unchanged.

*Termination.* A pass either settles a stratum, which then stays settled, or strictly refines the partition, because both $\overline B(S)$ and $S\setminus\overline B(S)$ are nonempty. There are at most $|K|$ strict refinements of a partition of the proper simplices, and at most $|K|$ strata in the final partition, so there are at most $2|K|$ passes.

*Correctness.* The partition is a $\Psi$-stable stratification refining $\mathcal P$ after every pass. At the end every stratum is settled, so $B(S)=\varnothing$ for every $S$, which is the local $\mathcal E$-transport property. $\square$

For $\mathcal P^\Psi=\mathcal P^\natural$, connected strata can also be obtained afterwards: by the local frontier property, the components of the strata of the output again form a stratification with the local $\mathcal E$-transport property.

The splitting rule separates the closed bad set of $S$ from the rest. This is a choice: a bad simplex $\sigma$ must be separated from every $\sigma'$ for which $r_{\sigma'\sigma}$ fails, as long as the strata above $S$ are kept, but not necessarily from the other simplices of $S$. Taking the faces of bad simplices along keeps the split compatible with the frontier condition, so $\Psi$ has nothing to repair in $S$ itself. The output does not depend on the order of processing, and the splits of bad pairs are forced; see the subsection on canonicity.

::: {#rem:hm .remark name="Homology-manifold strata"}
Conditions on the strata themselves, such as being homology manifolds, are not given by a coarsest refinement: a join can merge strata of different dimensions, or glue homology manifolds along a lower-dimensional piece, so a coarsest refinement with homology-manifold strata need not exist. A top-down refinement by the local homology of the strata, in the manner of the intrinsic stratifications discussed below, can still serve as a refinement method if it is refining, stable and local below; the algorithm then produces strata of this kind with the local $\mathcal E$-transport property. Whether such a method is absorbing, so that the output is canonical, is a separate question.
:::

::: {.example name="A segment ending inside a disk, continued"}
Let $\mathcal P$ consist of $S=\{u,v,e\}$ and the rest $D'$ of the disk. $D'$ is maximal and settled at once. In $S$, the steps $u\subsetneq e$ and $v\subsetneq e$ fail the local branch transport property, so $\overline B(S)=B(S)=\{u,v\}$. Splitting gives the strata $\{u,v\}<\{e\}<D'$, which form a stratification; both new strata are settled, since neither contains two comparable simplices. Taking components gives the expected stratification $\{u\},\{v\},\{e\},D'$. For the local frontier property nothing is split: $\pi_0r_{eu}$ is surjective, and the segment remains a single stratum.
:::

::: {.example name="The pinched tunnel, continued"}
For the ball with a pinched tunnel and $\mathcal P=\{S,B\}$, the interior $B$ is settled at once. At the local branch transport level, $B(S)=\varnothing$. At the local homology transport level, the bad simplices are the simplices $\sigma\in S$ for which some step $\sigma\subsetneq\sigma'$ in $S$ changes $H_1$ of the fibre in $B$. This happens exactly at $\sigma=p$, so $\overline B(S)=B(S)=\{p\}$, and the output is $\{p\}<S\setminus\{p\}<B$. The stratum $S\setminus\{p\}$ has two components, the outer sphere and the wall of the tunnel with $p$ removed, and taking components gives the stratification $\{p\}$, punctured outer sphere, punctured tunnel wall, $B$.
:::

## Canonicity

The loop chooses which stratum to process next. For an absorbing refinement method, the output does not depend on these choices.

::: {#thm:canonical .theorem name="The output is canonical"}
If $\Psi$ is absorbing, the output of the algorithm depends only on $K$, $\mathcal P$, $\mathcal E$ and $\Psi$, not on the order in which strata are processed. We call it the **$(\Psi,\mathcal E)$-refinement** $\mathcal P^{\Psi,\mathcal E}$ of $\mathcal P$. If $\mathcal P$ is $\Psi$-stable and already has the local $\mathcal E$-transport property, then $\mathcal P^{\Psi,\mathcal E}=\mathcal P$.
:::

**Proof.**
A state of the algorithm is a stratification together with its set of settled strata, and a step processes a stratum $S$ that is *eligible*: unsettled, with all strata above it settled. By Theorem \ref{thm:construction}, every run terminates, so by Newman's lemma [@newman1942] it suffices to show that two steps from the same state can be completed to a common state.

Let $S_1\neq S_2$ be eligible in a state $\mathcal S$. They are incomparable, since a stratum below an unsettled one is not eligible. Process $S_1$. If it is settled, nothing else changes. If it is split, then $S_2\not\leq S_1$, so since $\Psi$ is local below, $S_2$ and all strata above $S_2$ survive unchanged, and no new stratum lies above $S_2$. Hence $S_2$ is still eligible, with the same fibres and the same set $\overline B(S_2)$, and processing it next is the same operation as before. By symmetry the same holds in the other order. Both orders settle the same strata, and if $\mathcal C_i$ denotes the partition that splits $S_i$ into $\overline B(S_i)$ and $S_i\setminus\overline B(S_i)$ and leaves everything else in one piece (or the trivial partition if $S_i$ is settled), then since $\Psi$ is absorbing both orders end in
$$
\bigl((\mathcal S\wedge \mathcal C_1)^\Psi\wedge \mathcal C_2\bigr)^\Psi=(\mathcal S\wedge \mathcal C_1\wedge \mathcal C_2)^\Psi=\bigl((\mathcal S\wedge \mathcal C_2)^\Psi\wedge \mathcal C_1\bigr)^\Psi .
$$
For the last statement, every stratum of $\mathcal P=\mathcal P^\Psi$ is settled in turn without splitting. $\square$

The splits of bad pairs are forced, in every refinement and not only in those that keep the strata above $S$.

::: {#prop:bp .proposition name="Bad pairs must be separated"}
Let $\mathcal S$ be a combinatorial stratification, let $\sigma\subsetneq\sigma'$ lie in a stratum $S$, and let $\mathcal Q$ be a stratification refining $\mathcal S$ with the local $\mathcal E$-transport property in which $\sigma$ and $\sigma'$ lie in the same stratum. Then $\sigma\subsetneq\sigma'$ is not a bad pair of $\mathcal S$.
:::

**Proof.**
Let $R$ be the stratum of $\mathcal Q$ containing $\sigma$ and $\sigma'$, and let $\mathcal W$ be a set of branches of $\mathcal S$ at $\sigma$ of strata above $S$. For a stratum $T>S$ of $\mathcal S$, the fibres $F_\sigma(T_i)$ of the strata $T_i$ of $\mathcal Q$ in $T$ partition $F_\sigma(T)$, and each component of $F_\sigma(T_i)$ is connected in $F_\sigma(T)$. So every branch of $T$ at $\sigma$ is a union of branches of strata $T_i$ of $\mathcal Q$, and $F_\sigma(\mathcal W)=F_\sigma(\mathcal W_{\mathcal Q})$ for a set $\mathcal W_{\mathcal Q}$ of branches of $\mathcal Q$ at $\sigma$. Each $T_i$ occurring here lies above $R$: it contains a simplex $\sigma\cup\eta$, so $R\leq T_i$, and $R\neq T_i$, since $R\subseteq S$ and $T_i\subseteq T$. The restriction maps of $\mathcal Q$ and $\mathcal S$ have the same formula and preserve labels, so $r^{\mathcal W}_{\sigma'\sigma}$ is the restriction of $\mathcal Q$ over $\mathcal W_{\mathcal Q}$, which lies in $\mathcal E$. $\square$

So a failure along $S$ can never be repaired by splitting strata above $S$: every refinement with the property separates the bad pair.

::: {#rem:weak-homology .remark name="The weak homology level"}
For the weak property, Proposition \ref{prop:bp} still holds at the frontier, branch and homotopy levels, by Proposition \ref{prop:reduction}, but not at the homology level. The weak property of $\mathcal Q$ controls the fibres $F_\sigma(T_i)$ one stratum at a time, while $r_{\sigma'\sigma}$ on $F_\sigma(T)$ also depends on how they are glued. In the proof of Proposition \ref{prop:reduction} this gluing is controlled over the fibre $A$ of a lower stratum by Quillen's Theorem B. At the homology level, by the homology version of Theorem B [@mcduffsegal1976], the projection $p:Z\to A^{\mathrm{op}}$ is still a homology fibration, but the homology of its fibres forms a local system over $A$, and an integral homology isomorphism $A'\to A$ need not induce an isomorphism in homology with twisted coefficients. In the next example $A'$ is a point, $A$ is acyclic with fundamental group of order $120$, and the fibres are five points permuted by the monodromy.
:::

::: {#ex:monodromy .example name="An acyclic fibre with monodromy"}
Let $X$ be a triangulation of the presentation complex of $\langle s,t\mid s^3=t^5=(st)^2\rangle$, the binary icosahedral group $G$ of order $120$. The relation matrix $\left(\begin{smallmatrix}1&-2\\-3&5\end{smallmatrix}\right)$ of $s^3=(st)^2$, $t^5=s^3$ is unimodular and $\chi(X)=1$, so $X$ is acyclic. The homomorphism $G\to A_5$ sending $s,t$ to elements of orders $3$ and $5$ with product of order $2$ acts transitively on five points and gives a connected five-sheeted covering $f:\tilde X\to X$, with $\pi_1\tilde X$ the binary tetrahedral group, so $H_1(\tilde X)=\mathbb Z/3$ and, as $\chi(\tilde X)=5$, $H_2(\tilde X)=\mathbb Z^4$. Let
$$
L=M_f\cup u*\tilde X,
$$
the simplicial mapping cylinder of $f$ (prisms triangulated by a vertex order on $X$ lifted to $\tilde X$) with a cone on its top, let $x_0$ be a vertex of $X$, and let $L'\subseteq L$ be the suspension of the fibre $f^{-1}(x_0)$, formed by the five edges from $x_0$ to $f^{-1}(x_0)$ and the five edges from $f^{-1}(x_0)$ to $u$. Let
$$
K=v*\bigl(L\cup w*L'\bigr).
$$
Every simplex of $K$ is $\varepsilon\cup\lambda$ with $\varepsilon\subseteq\{v,w\}$ and $\lambda$ in $L$. Let $\mathcal Q$ have the strata $R=\{v,w,vw\}$, $T_k=\{\varepsilon\cup\lambda:\varnothing\neq\lambda\in X\}$ and $T_l=\{\varepsilon\cup\lambda:\lambda\in L\setminus X\}$, with $R<T_k<T_l$, and let $\mathcal S$ be the coarser stratification $\{R,T\}$ with $T=T_k\cup T_l$.

*$\mathcal S$ has a bad pair.* $F_v(T)$ is the face poset of $L\cup w*L'$ without $w$, which retracts onto $L$, and $F_{vw}(T)$ is the face poset of $L'$; up to these identifications $r_{vw,v}$ is the inclusion $L'\subseteq L$. Now $L'$ is a suspension of five points, with $H_1(L')=\mathbb Z^4$, while $L$ is the mapping cone of $f$ and $X$ is acyclic, so $\tilde H_n(L)=\tilde H_{n-1}(\tilde X)$ vanishes for $n=1$. So $v$ is bad in $\mathcal S$ at the homology level, though not at the branch level, and $vw$ is good.

*$\mathcal Q$ has the weak local homology transport property.* Along $R$, $F_{vw}(T_k)=\{x_0\}$ goes into $F_v(T_k)$, which is the face poset of $X$ with $wx_0$ added and so is acyclic; this is a homology isomorphism but not a homotopy equivalence. The fibres $F_v(T_l)\simeq|L|\setminus|X|$, which retracts onto the cone $u*\tilde X$, and $F_{vw}(T_l)\simeq|L'|\setminus\{x_0\}$ are contractible, and the step $w\subsetneq vw$ is a homotopy equivalence for both strata. Along $T_k$, the fibre $F_\lambda(T_l)$ of a simplex $\lambda$ of $X$ is the part of $M_f$ above the open star of $\lambda$, which consists of five contractible pieces, one for each sheet over the star, and restriction maps are bijections on these pieces; the cone points $v$ and $w$ change nothing up to homotopy. $T_l$ has no stratum above it.

*The picture.* Figure \ref{fig:lantern} shows the two fibres. Both have three levels: a bottom in $T_k$, a middle level of five branches, and the cone point $u$ on top. The fibre at $vw$ (left) is the lantern $L'$: five ribs $x_0\to\tilde x_i\to u$ between two poles, with four independent loops. The fibre at $v$ (right) is the tower $L$: the acyclic complex $X$ at the bottom, the five sheets of $\tilde X$ above it, and the cone point $u$; the lantern sits in it as the vertical slice over $x_0$, and $r_{vw,v}$ is this inclusion. Each sheet is a copy of $X$, so over a small patch of $X$ the sheets look like five separate layers, but they are glued crosswise: following a strand once around the loop $t$ of $X$ carries the branch $i$ at $x_0$ to the branch $i+2$, and around $s$ the branches $3,4,5$ are permuted cyclically while $1$ and $2$ stay. This braiding fills the loops of the lantern, and it is invisible to the homology of $X$, which is that of a point. $\mathcal Q$ cuts both fibres at the bottom level, and each piece passes the homology test on its own: $\{x_0\}\to X$ is a homology isomorphism and the upper parts are contractible. What changes from $vw$ to $v$ is only how the pieces are glued, through the braiding over the loops of $X$.

![The fibres $F_{vw}(T)$ (left, the lantern $L'$) and $F_v(T)$ (right, the tower $L$, schematic) in Example \ref{ex:monodromy}. Only the two loops $s$ and $t$ of $X$ through $x_0$ and the strands above them are drawn; the actual permutations of the five branches are $i\mapsto i+2$ around $t$ and the $3$-cycle $(3\,4\,5)$ around $s$.\label{fig:lantern}](figures/lantern_tower_paper.png){width=100%}

Hence $\mathcal Q$ refines $\mathcal S$, has the weak local homology transport property and keeps the bad simplex $v$ with its good coface $vw$, so refinements with the weak property need not separate bad pairs. By Proposition \ref{prop:bp}, $\mathcal Q$ does not have the local homology transport property: along $v\subsetneq vw$, its restriction over all branches of $T_k$ and $T_l$ together is $r^T_{vw,v}:F_{vw}(T)\to F_v(T)$. In $\mathcal S$ the bad set of $R$ is $\{v\}$, so with connected strata the algorithm returns $\{v\}<\{w,vw\}<T$. The refinement $\mathcal Q$ does not refine it, and any partition refining $\mathcal S$ and coarser than both is $\mathcal S$ itself, so there is no coarsest connected refinement with the weak local homology transport property. All claims have been checked by computer: the homology of $X$, $\tilde X$, $L$ and $L'$, and the homology transport of $\mathcal Q$ at all $1930$ one-vertex steps inside $T_k$ and along $w\subsetneq vw$. $K$ has $21\,095$ simplices and dimension $4$.
:::

The failure in this example is the permutation of branches around loops of a lower fibre, which integral homology does not see. The local homology transport property excludes it by comparing the glued fibres directly.

What Proposition \ref{prop:bp} does not force is the grouping: the algorithm separates the closed bad set from the rest, while a refinement need only separate the bad pairs. With right cancellation, the closed bad set consists of bad simplices only.

::: {#lem:falls .lemma name="Badness falls"}
Suppose that $\mathcal E$ has right cancellation and that its maps are bijective on components. Then $B(S)$ is closed in $S$, that is, every face in $S$ of a bad simplex is bad.
:::

**Proof.**
Let $\tau\subsetneq\sigma$ in $S$ with $\tau$ good, let $\sigma'\supsetneq\sigma$ in $S$, and let $\mathcal W$ be a set of branches at $\sigma$ of strata above $S$. As $\tau$ is good, $r_{\sigma\tau}:F_\sigma(T)\to F_\tau(T)$ is bijective on components for every $T>S$, so the branches at $\tau$ containing the images of the branches in $\mathcal W$ form a set $\mathcal V$ with $r_{\sigma\tau}^{-1}(F_\tau(\mathcal V))=F_\sigma(\mathcal W)$. By Lemma \ref{lem:restriction-over}(3), $r^{\mathcal V}_{\sigma'\tau}=r^{\mathcal V}_{\sigma\tau}\circ r^{\mathcal W}_{\sigma'\sigma}$, with $r^{\mathcal V}_{\sigma\tau}$ and $r^{\mathcal V}_{\sigma'\tau}$ in $\mathcal E$, so $r^{\mathcal W}_{\sigma'\sigma}\in\mathcal E$; hence $\sigma$ is good. Thus every simplex of $S$ having a good face is good, and contrapositively every face in $S$ of a bad simplex is bad. $\square$

Consequently $\overline B(S)=B(S)$. The last three classes have both properties, so at the branch, homology and homotopy levels the algorithm splits off exactly the bad simplices. Surjections do not cancel in this way, and at the frontier level a good face of a bad simplex can occur: two branches at $\sigma$, of which $\sigma'$ sees only one, may merge at a face $\tau$ of $\sigma$ into a branch seen from $\sigma'$. Such a face goes into the closed bad set, although it is good.

::: {#lem:rises .lemma name="Badness rises"}
Suppose that $\mathcal E$ is closed under composition and has left cancellation. Let $\mathcal S$ be a stratification, $S\in\mathcal S$, and let $\mathcal Q$ be a stratification with the local $\mathcal E$-transport property that refines $\mathcal S$. If $\sigma\subsetneq \tau$ lie in one stratum of $\mathcal Q$ and $\sigma$ is bad in $S$, then $\tau$ is bad in $S$.
:::

**Proof.**
Suppose that $\tau$ is good. As $\sigma$ is bad, fix $\sigma'\supsetneq\sigma$ in $S$ and a set $\mathcal W$ of branches at $\sigma$ of strata above $S$ with $r^{\mathcal W}_{\sigma'\sigma}\notin\mathcal E$. Call $\rho\supsetneq\sigma$ in $S$ *good over $\sigma$* if $r^{\mathcal W}_{\rho\sigma}\in\mathcal E$. For $\sigma\subseteq\rho\subseteq\rho'$ in $S$, the preimage $F_\rho(\mathcal W)=r_{\rho\sigma}^{-1}(F_\sigma(\mathcal W))$ is the union of a set $\mathcal W_\rho$ of branches at $\rho$, and $r^{\mathcal W}_{\rho'\sigma}=r^{\mathcal W}_{\rho\sigma}\circ r^{\mathcal W_\rho}_{\rho'\rho}$ by Lemma \ref{lem:restriction-over}(3). Let $R$ be the stratum of $\mathcal Q$ containing $\sigma$ and $\tau$. By Proposition \ref{prop:bp}, no pair in $R$ is bad, so every coface of $\sigma$ in $R$ is good over $\sigma$ and $\sigma'\notin R$; let $A$ be the stratum of $\mathcal Q$ containing $\sigma'$, so that $A\subseteq S$, and $R<A$ since $\sigma\in R\cap\overline A$.

On each component of $F_\sigma(A)$, either all $\sigma\cup\xi$ are good over $\sigma$ or none is. Indeed, for $\xi\subseteq\xi'$ in $F_\sigma(A)$, both $\sigma\cup\xi$ and $\sigma\cup\xi'$ lie in $A$, so by Proposition \ref{prop:bp} $r^{\mathcal W_{\sigma\cup\xi}}_{\sigma\cup\xi',\sigma\cup\xi}\in\mathcal E$; since $r^{\mathcal W}_{\sigma\cup\xi',\sigma}=r^{\mathcal W}_{\sigma\cup\xi,\sigma}\circ r^{\mathcal W_{\sigma\cup\xi}}_{\sigma\cup\xi',\sigma\cup\xi}$, closure under composition and left cancellation show that $\sigma\cup\xi$ is good over $\sigma$ if and only if $\sigma\cup\xi'$ is.

Now let $Y$ be the component of $F_\sigma(A)$ containing $\sigma'\setminus\sigma$, for which $\sigma\cup(\sigma'\setminus\sigma)=\sigma'$ is not good over $\sigma$. The transport map of $\mathcal Q$ for $A$ along $\sigma\subsetneq\tau$, $\zeta\mapsto(\tau\setminus\sigma)\cup\zeta$, is surjective on components, so $Y$ contains $(\tau\setminus\sigma)\cup\zeta$ for some $\zeta\in F_\tau(A)$. The corresponding simplex $\tau\cup\zeta$ is good over $\sigma$, as $r^{\mathcal W}_{\tau\cup\zeta,\sigma}=r^{\mathcal W}_{\tau\sigma}\circ r^{\mathcal W_\tau}_{\tau\cup\zeta,\tau}$, where the first factor is in $\mathcal E$ since $\tau\in R$, and the second since $\tau$ is good. This contradicts the previous paragraph. $\square$

All four classes satisfy the hypothesis on $\mathcal E$. Together with Lemma \ref{lem:falls}, the lemma makes the first split at $S$ forced for connected refinements (Theorem \ref{thm:coarsest}); at the frontier level, a good face of a bad simplex lets a stratum leave the closed bad set sideways, as in Example \ref{ex:fin}. For the weak homology property the lemma fails, even for connected strata, by Example \ref{ex:monodromy}: there $v\subsetneq vw$ is a bad pair, $v$ is bad, its coface $vw$ is good, and both lie in one stratum of $\mathcal Q$.

With disconnected strata, the grouping is not forced for a trivial reason: a vertex that is alone in its stratum carries no transport condition, since nothing in its stratum transports to it. So a vertex of a good part can often be moved into a lower stratum far away from it, giving a second maximal refinement. For instance, if $S=\{u,a,ua\}$ with $u$ bad and $a$ good, the output $\{u\}<\{a,ua\}$ and the regrouping $\{u,a\}<\{ua\}$ can both have the property while $S$ does not, and then no coarsest refinement exists. So the question is about connected strata. At the frontier level, the grouping is not forced even then, since surjections do not cancel.

::: {#ex:fin .example name="A fin on an edge of a triangle"}
Let $K$ be the tetrahedron $0146$ together with the triangles $124$ and $126$, let $S$ be the closed triangle $014$, and let $T$ be all other simplices, a connected stratum. The fibre $F_{14}(T)$ has two components, $\{6,06\}$ inside the tetrahedron and $\{2\}$ on the fin $124$, while $F_{014}(T)=\{6\}$ sees only the first. So $\{S,T\}$ fails the local frontier property. Each of
$$
\{1,4,14\}<\{0,01,04,014\}<T \qquad\text{and}\qquad \{0,1,4,01,14\}<\{04,014\}<T
$$
is a stratification with connected strata and the local frontier property, as one checks in the links. The first separates the bad edge $14$ with its endpoints; the second grows it along the path $0$–$1$–$4$, a regrouping that no vertex counting explains. The connected stratum $\{0,1,4,01,14\}$ meets both strata of $S$ in the first, so any partition coarser than both and refining $\{S,T\}$ is $\{S,T\}$ itself. Hence there is no coarsest connected refinement with the local frontier property. Here the bad simplices are $14$ and $4$, while $1$ is a good face of $14$, and the algorithm returns the first refinement, since the closed bad set is $\{1,4,14\}$. Splitting off only $B(S)=\{4,14\}$ would leave $1$ in a stratum that meets the closure of $\{4,14\}$ without lying in it, so $\Psi$ would split it off and give $\{1\}<\{4,14\}<\{0,01,04,014\}<T$, which is not maximal. At the branch level, $1$ is bad as well, and after a further split the output $\{1\}<\{4,14\}<\{0,01,04,014\}<T$ is the unique maximal connected refinement of this $\mathcal P$.
:::

::: {#thm:coarsest .theorem name="Coarsest connected refinements"}
Let $\mathcal E$ be the class of the local branch, homology or homotopy transport property, and $\Psi=c$. For every finite $K$, every partition $\mathcal P$ of $K\setminus\{\varnothing\}$ has a coarsest refinement with connected strata and the local $\mathcal E$-transport property, namely $\mathcal P^{c,\mathcal E}$.
:::

**Proof.**
By Theorem \ref{thm:construction}, $\mathcal P^{c,\mathcal E}$ is such a refinement. Let $\mathcal Q$ be another one. We show by induction over the passes of the algorithm that $\mathcal Q$ refines every state $\mathcal S$. Initially $\mathcal S=\mathcal P^{c}$, the coarsest stratification with connected strata refining $\mathcal P$, which $\mathcal Q$ refines. A pass that settles a stratum does not change $\mathcal S$. Suppose a pass splits $S$. By Lemma \ref{lem:falls}, $\overline B(S)=B(S)$. Let $R$ be a stratum of $\mathcal Q$ contained in $S$ that meets $B(S)$. For comparable simplices $\rho\subsetneq\rho'$ of $R$, if $\rho'$ is bad then so is $\rho$ by Lemma \ref{lem:falls}, and if $\rho$ is bad then so is $\rho'$ by Lemma \ref{lem:rises}, applied to $\mathcal Q$ and $\mathcal S$. As $R$ is connected, $R\subseteq B(S)$. Hence $\mathcal Q$ refines the partition obtained from $\mathcal S$ by splitting $S$ into $B(S)$ and $S\setminus B(S)$, and, being a stratification with connected strata, also its coarsest such refinement, which is the next state. At the end, $\mathcal Q$ refines $\mathcal P^{c,\mathcal E}$. $\square$

The proof does not use that $\Psi$ is absorbing: it shows that the output of any run is refined by every connected refinement with the property, so the outputs of two runs refine each other and coincide. What it uses is that $\mathcal P^{c}$ is the coarsest member of the class of stratifications with connected strata refining $\mathcal P$, which exists because this class is closed under joins (Proposition \ref{prop:csr}); a refinement $\mathcal Q$ in the class then refines every state. Stratifications with homology-manifold strata are not closed under joins (Remark \ref{rem:hm}), so the argument does not extend to a refinement method by homology-manifold strata, although Theorem \ref{thm:construction} still applies.

At the frontier level the theorem fails, by Example \ref{ex:fin}: the closed bad set need not consist of bad simplices, and a stratum can leave it through a good face. For the weak homology property it fails, by Example \ref{ex:monodromy}. With disconnected strata, coarsest refinements need not exist at any level.

## Comparison with intrinsic stratifications

The construction is relative: it refines a given partition and never detects anything inside a single stratum. For the trivial partition $\mathcal P=\{K\setminus\{\varnothing\}\}$ there is no stratum above the only stratum, so $\mathcal P^{\Psi,\mathcal E}=\mathcal P$ for every $\mathcal E$, however singular $|K|$ is. The intrinsic stratifications recalled in the introduction start instead from the space alone and separate points by the local homology $H_*(X,X-x)$ of the whole link. The two approaches combine: to detect the singularities of the space itself, start from a partition that records them, for instance by the local homology of the links of simplices, and then apply the $\mathcal E$-refinement to make the strata fit together.

For the ball with a pinched tunnel the two agree at the homology level. The link of $p$ in the solid is an annulus, so $H_*(X,X-p)\cong\tilde H_{*-1}(\text{annulus})$ is $\mathbb Z$ in degree $2$, while the other boundary points have contractible links and vanishing local homology; the canonical stratification separates $p$, as does $\mathcal P^{\Psi,\mathcal E}$ for the local homology transport property, starting from $\mathcal P=\{S,B\}$. At the branch level $p$ is not separated: the local branches do not see the hole, while the local homology of the whole link does.

# Conclusions

We set out to describe, in combinatorial terms, how the strata of a triangulated space meet one another. The basic data are the fibres: at a simplex $\sigma$ of a stratum $S$, the fibre $F_\sigma(T)$ is the part of the link of $\sigma$ that lies in a higher stratum $T$, and its components are the branches of $T$ at $\sigma$ (Definition \ref{def:branches}). Moving from a simplex to one of its faces inside $S$ gives a restriction map between fibres (Definition \ref{def:restriction}). All conditions in this paper are conditions on these maps: a transport class $\mathcal E$ (Definition \ref{def:transport}) fixes which maps are allowed, and a stratification has the local $\mathcal E$-transport property if all its restriction maps are allowed, also over unions of branches of different strata. We used four classes, asking the restriction maps to be surjective on branches, bijective on branches, isomorphisms in integral homology, or homotopy equivalences.

The first result is that these conditions behave well under passing to links. As soon as every branch at a simplex is still seen from its cofaces in the same stratum, the branches cut the link of every simplex into a combinatorial stratification (Theorem \ref{thm:linkreg}), and whatever transport class the whole complex satisfies, each link satisfies it too (Theorem \ref{thm:hereditary}). So a condition chosen once, on the restriction maps, holds automatically in all links and in links of links, just as a conical neighborhood is again conically stratified. Nothing about the class is used except that its maps are surjective on branches and can be checked branch by branch.

The second result places these conditions among the familiar notions of stratified topology. If every simplex has a conical structure, that is, if its link splits, up to subdivision, as the join of the directions inside its stratum with a normal link (Definition \ref{def:conical}), then all restriction maps are homotopy equivalences (Theorem \ref{thm:conical-transport}), and the realization is a conically stratified space (Theorem \ref{thm:conical-realization}). The homotopy level itself amounts to a conical structure up to homotopy (Remark \ref{rem:hconical}), and plays the role of Quinn's homotopically stratified sets, with fibres in place of homotopy links. The levels form a chain, from conical structures down to the frontier level, and the examples of the paper show that each level is strictly stronger than the next (Examples \ref{ex:no-conical}, \ref{ex:tunnel} and \ref{ex:segment}, and for homology against homotopy the cone $u*(A\cup\{v,vw\})$ of Section \ref{construction} on an acyclic, non-contractible $A$).

The third result is computational. Given a finite complex and any partition of it, for instance by marked subcomplexes, the algorithm of Section \ref{construction} refines the partition until the chosen condition holds. It goes through the strata from the top down and splits off the simplices at which transport fails, together with their faces (Definition \ref{def:bad}), then repairs the frontier condition and, if desired, connectedness. It always stops (Theorem \ref{thm:construction}), and the result does not depend on the order in which strata are processed (Theorem \ref{thm:canonical}). At the first three levels every step is a finite computation in a link. At the homotopy level no algorithm exists in general, since it would decide whether a complex is contractible.

The last result says when this refinement is the best possible. With connected strata, at the branch, homology and homotopy levels, the output is the coarsest refinement with the property: any other such refinement splits it further (Theorem \ref{thm:coarsest}). The reason is that a failure of transport cannot be repaired by splitting the strata above it, only by separating the two simplices involved (Proposition \ref{prop:bp}), and that inside a stratum the simplices where transport fails are closed under both faces and cofaces (Lemma \ref{lem:falls}, Lemma \ref{lem:rises}). At the frontier level the result fails, since two branches can merge at a smaller simplex, which allows two incompatible ways of repairing the same complex (Example \ref{ex:fin}). It also fails for the weak homology property, which compares the fibres of each higher stratum separately: the branches above a fibre can be permuted as one goes around a loop in it, a twist that integral homology does not see, and splitting the higher stratum along such a twist can then repair a failure without separating the simplices involved (Example \ref{ex:monodromy}, Figure \ref{fig:lantern}). This is why the local transport property compares unions of branches; at the other three levels it costs nothing, since there it agrees with the weak property (Proposition \ref{prop:reduction}), and at the homology level it can still be tested on unions of whole strata.

Several questions remain.

- **A criterion for conical structures.** A conical structure is defined by the existence of a PL isomorphism, which cannot be tested in general. Is there a condition on the restriction maps, for instance that each fibre collapses onto the image of every transport map into it, that implies a conical structure?
- **Subdivision.** Are the transport properties invariant under subdivision, with the labels of carriers? The geometric proof that conical structures give homotopy transport avoids this question, and a combinatorial proof would need it.
- **Intrinsic stratifications.** The construction is relative and never detects singularities inside a stratum. How does $\mathcal P^{\Psi,\mathcal E}$, started from a partition into the strata of an intrinsic stratification, compare with the canonical stratification of Goresky–MacPherson, beyond the examples of Section \ref{comparison-with-intrinsic-stratifications}?
