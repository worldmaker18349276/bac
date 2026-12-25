---
title: Abstract Orientable Incidence Structure and Algorithms for Finite Bounded Acyclic Categories. I. Incidence Categories of Stratified Simplicial Complexes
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
    We describe the incidence structure of a stratified space by a category whose morphisms are local incidences rather than order relations. The space is a locally finite simplicial complex, and a stratification is a partition of its simplices satisfying the frontier condition, or equivalently an open order-preserving labelling. At a simplex, the components of the link lying in a higher stratum are the local incidences of that stratum, so a stratum may meet another in several locally different ways, or meet itself. Under a local transport property, which asks that these links agree up to homology along each stratum (only their components are needed for the incidence structure, and their homotopy types for the comparison with topology), the exit-path category is the localization of the face poset at the inclusions inside strata, and dividing out the loops that act trivially on local incidences gives the incidence category: a directed category with finite monodromy groups, whose morphisms out of a simplex form the incidence poset of its link. Bounded by the empty simplex and a cone point, it plays the role of the face lattice of an abstract polytope: coslices are links, slices are strata seen from inside, intervals are sections, and the diamond condition holds for cells attached to themselves. For regular cell complexes it reduces to the face poset. Extracting these properties as axioms, we define abstract incidence categories, in analogy with abstract polytopes, show that every incidence category is one, and realize the acyclic ones, including all finite abstract polytopes, by stratified simplicial complexes. Conical structures relate the combinatorial theory to the geometric realization.
...

# Introduction

::: {.definition name="Abstract polytope"}
An **abstract polytope** is a partially ordered set $(P,\leq)$ whose elements are called **faces**, satisfying the following conditions:

1. **Grading:** There is a rank function
   $$
   \operatorname{rank}:P\to\{-1,0,\ldots,n\}
   $$
   such that $\operatorname{rank}(F)<\operatorname{rank}(G)$ whenever $F<G$, and every maximal chain contains exactly one face of each rank.

2. **Least and greatest faces:** There is a unique face of rank $-1$, called the **improper least face**, and a unique face of rank $n$, called the **improper greatest face**.

3. **Strong connectedness:** for every closed interval $[F, G]$, any two flags (maximal chains) can be connected by a sequence of flags in which consecutive flags differ in exactly one face.

4. **Diamond condition:** Whenever $F<G$ and
   $$
   \operatorname{rank}(G)-\operatorname{rank}(F)=2,
   $$
   there are exactly two faces $H$ satisfying
   $$
   F<H<G.
   $$

Here, $n$ is the **rank** of the abstract polytope.
:::

<!-- Som literatures also include local finiteness:

::: {.definition name="Locally finite"}
An abstract polytope $\mathcal P$ is **locally finite** if every proper section is finite; that is, for every pair of faces $F<G$,
$$
[F,G]=\{H\in\mathcal P\mid F\leq H\leq G\}
$$
is a finite set.
::: -->

The four conditions have the following geometric interpretations:

1. **Grading:** A face is incident to its subfaces through a hierarchy of consecutive dimensions. In particular, a face cannot have a subface of codimension greater than one as an immediate subface; lower-dimensional incidences must pass through intermediate-dimensional faces.

2. **Least and greatest faces:** The least face represents the empty set, which is considered a subface of every face. The greatest face represents the entire polytope, of which every other face is a subface.

3. **Strong connectedness:** Every face must be strongly connected through its incidences. For example, two disjoint triangles cannot constitute a single polytope. More strongly, two pyramids sharing only a vertex are also excluded: sharing a vertex alone does not make their union a strongly connected polytope.

4. **Diamond condition:** Between any two incident faces whose dimensions differ by two, there must be exactly two intermediate faces. Geometrically, this expresses the two-sided nature of codimension-one boundaries and is closely related to the boundary identity $\partial^2=0$: when taking the boundary twice, each codimension-two face occurs twice with opposite orientations, so the contributions cancel.

An abstract simplicial complex and an abstract polytope provide two different approaches to describing geometric objects combinatorially. An abstract simplicial complex describes a space by decomposing it into simplices, with the complex's geometric realization providing the corresponding topological space. It is therefore naturally suited to representing geometric objects through triangulations. In contrast, an abstract polytope directly describes the incidence structure between geometric faces, without requiring them to be simplices or specifying their geometric shapes. Its elements represent faces of different dimensions, and its partial order records their containment relations. For example, a cube can be represented directly by its vertices, edges, square faces, and volume, whereas a simplicial complex representing the same cube requires subdividing its square faces and volume into simplices.

Our goal is to construct an incidence structure on a stratified space that provides a more flexible representation of face incidences than a partially ordered set. In particular, the hierarchical relations between faces need not be restricted to a strict dimension-by-dimension ordering, and a face may be allowed to touch itself. This requires incidence data that can distinguish multiple, locally different ways in which faces are incident, even when they correspond to the same pair of faces.

The paper is organized as follows. Section 2 defines combinatorial stratifications of a simplicial complex and their labellings, and relates them to the geometric realization. Section 3 studies the link of a simplex: local incidences, the local transport property at the levels of components, homology and homotopy, and conical structures, which connect the combinatorics to conically stratified spaces. Section 4 constructs the exit-path category as a localization of the face poset, and Section 5 divides it by the loops that act trivially on local incidences, which gives the incidence category. Section 5 also bounds the incidence category by the empty simplex and a cone point and describes its coslices, slices and intervals. Section 6 extracts axioms from these properties, defining abstract incidence categories in the way abstract polytopes are defined, shows that incidence categories satisfy them, realizes the acyclic ones by stratified complexes, and compares them with abstract polytopes.

# Combinatorial Stratification

Rather than constructing an incidence structure directly from geometric objects, we build it upon an abstract simplicial complex equipped with a stratification. This approach allows the construction to apply to a broad class of triangulable spaces, without requiring their geometric pieces to satisfy the axioms of an abstract polytope. The simplicial complex provides the underlying combinatorial structure, while the stratification groups its simplices into pieces that represent the geometric strata of the space.

An additional advantage of this approach is that we can work with the poset topology of the simplicial complex, rather than relying exclusively on its geometric realization. This allows us to make use of existing combinatorial and topological structures. For example, the face poset provides smallest open neighborhoods in its Alexandroff topology, and its order complex gives the barycentric subdivision of the original simplicial complex. Other useful structures include local conical properties, sheaves represented by diagrams over the poset, and orientation data encoded by simplicial incidence numbers.

## Definition and conventions

::: {.definition name="Combinatorial stratification"}
Let $K$ be an abstract simplicial complex. A partition $\mathcal S=\{S_\alpha\}_{\alpha\in A}$ of the proper simplices $K\setminus\{\varnothing\}$, whose elements are called **strata**, is a **combinatorial stratification** if it satisfies

- **Frontier condition:** For any two strata $S_\alpha,S_\beta\in\mathcal S$, if $S_\alpha\cap\overline{S_\beta}\neq\varnothing$, then $S_\alpha\subseteq\overline{S_\beta}$.

The induced relation $S_\alpha\leq S_\beta$ is called **frontier order**.
:::

Since we are based on abstract simplicial complex, a lot of properties are included automatically. Strata are not required to be connected. A stratum may consist of several pieces that are incident to the other strata in the same way. Splitting the strata into their components gives the partition $\pi_0\mathcal S$, which need not satisfy the frontier condition in general (there is always a coarsest stratification $\mathcal S^{c}$ with connected strata refining $\mathcal S$, which can be finer) but does under the $\pi_0$-transport property; the components of a stratum $T$ are also recorded as the local incidences $\Lambda_\varnothing(T)$ of the improper stratum. We don't constraint on the topology of interior of strata since it is irrelevant to the incidence structure, thus branches and singularities are allowed. By adding further constraint like manifold or homology manifold, those structures can be separated and studied.

Throughout, $K$ is a **locally finite** abstract simplicial complex, meaning that every vertex belongs to only finitely many simplices, and we identify $K$ with the poset of all its simplices ordered by inclusion, **including the empty simplex** $\varnothing$, which is the least element. Nonempty simplices are called **proper**. We equip $K$ with the poset (Alexandrov) topology in which the open sets are the up-sets; equivalently, for $A\subseteq K$,
$$
U_\sigma=\{\tau\in K\mid \sigma\subseteq\tau\}
$$
is the smallest open neighborhood of $\sigma$, and the closure of $A$ is its down-set
$$
\overline A=\{\rho\in K\mid \rho\subseteq\sigma\text{ for some }\sigma\in A\}.
$$

A stratification partitions the proper simplices only. To treat the empty simplex uniformly, we adjoin it as an extra piece: the **augmented stratification** is
$$
\mathcal S^+=\mathcal S\sqcup\bigl\{\{\varnothing\}\bigr\},
$$
and $\{\varnothing\}$ is called the **improper stratum**, written $\varnothing$ when no confusion arises. The elements of $\mathcal S$ are the (proper) strata. Since $\varnothing$ is a face of every simplex, the improper stratum lies in the closure of every stratum, and the frontier condition holds for $\mathcal S^+$ as well; we use the frontier order on $\mathcal S^+$, in which the improper stratum is the least element. It will become the initial object of the incidence structure. The improper stratum is invisible in the geometric realization, where $\operatorname{int}\varnothing$ is empty.

Closures are down-sets, so they contain $\varnothing$: for every $A\neq\varnothing$, the closure $\overline A$ meets the improper stratum. Consequently the closure of a stratum is a union of pieces of $\mathcal S^+$, not of $\mathcal S$; by the frontier condition,
$$
\overline S=\bigsqcup_{R\in\mathcal S^+,\ R\leq S}R .
$$
Whenever closures are decomposed into strata, the decomposition is taken in $\mathcal S^+$.

Local finiteness is equivalent to the finiteness of $U_\sigma$ for every proper simplex $\sigma$, since every coface of $\sigma$ contains a fixed vertex of $\sigma$; only $U_\varnothing=K$ is large. We will use it in the following forms.

- Every strictly increasing chain $\sigma_0\subsetneq\sigma_1\subsetneq\cdots$ is finite, since from its first proper element on it lies in a finite set $U_{\sigma_i}$.
- Every proper simplex has a neighborhood, namely $U_\sigma$, meeting only finitely many strata. Hence $\mathcal S$ is locally finite.
- In the geometric realization $|K|$, every point has a neighborhood meeting only finitely many closed simplices (the open star of a vertex of its carrier simplex).

Strata may be infinite, and $K$ need not be finite-dimensional.

::: {.proposition name="The frontier order is a partial order"}
The frontier order $\leq$ is a partial order on $\mathcal S$, and on $\mathcal S^+$, where the improper stratum is the least element.
:::

**Proof.**  
We verify the three defining properties of a partial order.

1. **Reflexivity.** For every stratum $S_\alpha$,
   $$
   S_\alpha\subseteq\overline{S_\alpha},
   $$
   and hence $S_\alpha\leq S_\alpha$.

2. **Antisymmetry.** Suppose
   $$
   S_\alpha\leq S_\beta
   \quad\text{and}\quad
   S_\beta\leq S_\alpha.
   $$
   Reads
   $$
   S_\alpha\subset\overline{S_\beta},
   \quad\text{and}\quad
   S_\beta\subset\overline{S_\alpha}.
   $$
   Suppose $S_\alpha\neq S_\beta$, so that they are disjoint. Choose $\sigma_0\in S_\alpha$. Since $\sigma_0\in\overline{S_\beta}$, there is $\sigma_1\in S_\beta$ with $\sigma_0\subseteq\sigma_1$, and $\sigma_0\neq\sigma_1$ because the strata are disjoint. Since $\sigma_1\in\overline{S_\alpha}$, there is $\sigma_2\in S_\alpha$ with $\sigma_1\subsetneq\sigma_2$. Continuing alternately, we obtain an infinite strictly increasing chain
   $$
   \sigma_0\subsetneq\sigma_1\subsetneq\sigma_2\subsetneq\cdots,
   $$
   which is impossible by local finiteness. Therefore,
   $$
   S_\alpha=S_\beta.
   $$

3. **Transitivity.** Suppose
   $$
   S_\alpha\leq S_\beta
   \quad\text{and}\quad
   S_\beta\leq S_\gamma.
   $$
   Then
   $$
   S_\alpha\subseteq\overline{S_\beta}
   \quad\text{and}\quad
   S_\beta\subseteq\overline{S_\gamma}.
   $$
   Since closure is monotone and idempotent,
   $$
   \overline{S_\beta}
   \subseteq
   \overline{\overline{S_\gamma}}
   =
   \overline{S_\gamma}.
   $$
   Consequently,
   $$
   S_\alpha\subseteq\overline{S_\gamma},
   $$
   and hence $S_\alpha\leq S_\gamma$.

Therefore, the frontier order is a partial order. $\square$

::: {.proposition name="Locally closed"}
Every stratum $S_\alpha\in\mathcal S^+$ is locally closed in the poset topology of $K$.
:::

**Proof.**  
Recall that a subset is locally closed if it is the intersection of an open set and a closed set. Equivalently, $S_\alpha$ is locally closed if
$$
\overline{S_\alpha}\setminus S_\alpha
$$
is closed.

We show that $\overline{S_\alpha}\setminus S_\alpha$ is closed.

By the frontier condition, if another stratum $S_\beta\neq S_\alpha$ intersects $\overline{S_\alpha}$, then
$$
S_\beta\subseteq\overline{S_\alpha}.
$$
Since $\mathcal S^+$ is a partition of $K$ (the closure $\overline{S_\alpha}$ contains $\varnothing$, which lies in no stratum of $\mathcal S$), it follows that
$$
\overline{S_\alpha}\setminus S_\alpha
=
\bigsqcup_{\substack{S_\beta\in\mathcal S^+\\S_\beta\neq S_\alpha\\
S_\beta\subseteq\overline{S_\alpha}}}
S_\beta.
$$

Furthermore,
$$
\overline{S_\beta}\subseteq
\overline{\overline{S_\alpha}}
=\overline{S_\alpha}.
$$
By antisymmetry of the frontier order,
$$
\overline{S_\beta}\cap S_\alpha=\varnothing.
$$
Thus,
$$
\overline{S_\beta}
\subseteq
\overline{S_\alpha}\setminus S_\alpha.
$$

Consequently,
$$
\overline{S_\alpha}\setminus S_\alpha
=
\bigcup_{\substack{S_\beta\in\mathcal S^+\\S_\beta\neq S_\alpha\\
S_\beta\subseteq\overline{S_\alpha}}}
\overline{S_\beta}.
$$

Since each $\overline{S_\beta}$ is a lower set in the face poset, their union is also a lower set, and therefore closed in the poset topology.

Thus, $S_\alpha$ is locally closed. $\square$

## Stratifications as labellings

::: {.definition name="Label functions"}
By abuse of notation, we also write $\mathcal S$ and $\mathcal S^+$ for the labellings
$$
\mathcal S:K\setminus\{\varnothing\}\longrightarrow\mathcal S^+,
\qquad
\mathcal S^+:K\longrightarrow\mathcal S^+,
$$
where $\mathcal S(\sigma)$ is the stratum containing the proper simplex $\sigma$, and $\mathcal S^+$ extends $\mathcal S$ by $\mathcal S^+(\varnothing)=\varnothing$, the improper stratum.
:::

Thus $\mathcal S(\sigma)$ is used for proper simplices and $\mathcal S^+(\sigma)$ for arbitrary $\sigma\in K$. We will prove that these labellings are order-preserving (the next lemma) and that they induce the same stratification: the fibres of $\mathcal S$ are the strata of $\mathcal S$, and the fibres of $\mathcal S^+$ are the pieces of $\mathcal S^+$ (the proposition on stratifications as labellings). So the abuse of notation loses nothing.

::: {.lemma name="Strata are monotone along faces"}
Let $\mathcal S$ be a combinatorial stratification of $K$. If $\sigma\subseteq\tau$ in $K$, then $\mathcal S^+(\sigma)\leq \mathcal S^+(\tau)$ in $\mathcal S^+$.
:::

**Proof.**
Since $\sigma\subseteq\tau$, we have $\sigma\in\overline{\{\tau\}}\subseteq\overline{\mathcal S^+(\tau)}$. Hence
$$
\mathcal S^+(\sigma)\cap\overline{\mathcal S^+(\tau)}\neq\varnothing,
$$
and the frontier condition for $\mathcal S^+$ gives $\mathcal S^+(\sigma)\subseteq\overline{\mathcal S^+(\tau)}$, that is, $\mathcal S^+(\sigma)\leq \mathcal S^+(\tau)$. (If $\sigma=\varnothing$, this is the statement that the improper stratum is least.) $\square$

In other words, the assignment $\sigma\mapsto \mathcal S^+(\sigma)$ is an order-preserving map from the face poset of $K$ to $\mathcal S^+$, sending $\varnothing$ to the improper stratum, the frontier order being a partial order. This is the only way in which the frontier condition will be used in the local constructions later.

A stratification can equivalently be given by its labels. A **labelling** of $K$ is an order-preserving map $f:K\setminus\{\varnothing\}\to P$ to a poset $P$. An **augmented labelling** is an order-preserving map $f^+:K\to P$ defined on all of $K$, including $\varnothing$. Since $\varnothing$ is the least element of $K$, monotonicity forces $f^+(\varnothing)$ to be the least element of the image $f^+(K)$. Every labelling $f$ has an **augmentation**
$$
f^+:K\longrightarrow P^+=P\sqcup\{\varnothing\},\qquad f^+|_{K\setminus\{\varnothing\}}=f,\quad f^+(\varnothing)=\varnothing,
$$
where $P^+$ is $P$ with a new least element $\varnothing$ adjoined. The **fibre partition** $\mathcal S_f$ is the partition of $K\setminus\{\varnothing\}$ into the nonempty fibres $f^{-1}(p)$, and its augmentation $\mathcal S_f^+=\mathcal S_f\sqcup\bigl\{\{\varnothing\}\bigr\}$ is the fibre partition of $f^+$. For a stratification, $\mathcal S^+$ and the label function $\mathcal S^+$ are exactly these augmentations, with the improper stratum as the adjoined least element.

A labelling $f$ is **open** if it preserves up-sets onto its image: $f(U)$ is an up-set of $f(K\setminus\{\varnothing\})$ for every up-set $U\subseteq K\setminus\{\varnothing\}$. Since every up-set is a union of the minimal neighbourhoods $U_\sigma$, and $f(U_\sigma)\subseteq\{q\mid q\geq f(\sigma)\}$ by monotonicity, $f$ is open if and only if
$$
f(U_\sigma)=\{q\in f(K\setminus\{\varnothing\})\mid q\geq f(\sigma)\}
\qquad\text{for every proper simplex }\sigma,
$$
that is, every label above $f(\sigma)$ is attained on a coface of $\sigma$. In the poset topologies, labellings are exactly the continuous maps, and open labellings are the continuous maps that are open onto their image. (Openness into $P$ itself would also require the image to be an up-set of $P$, which is not needed.)

::: {.proposition name="Stratifications as labellings"}
If $f:K\setminus\{\varnothing\}\to P$ is an open labelling, then $\mathcal S_f$ is a combinatorial stratification, and $f$ induces an isomorphism of posets from $(\mathcal S_f,\leq)$, with the frontier order, onto the image $f(K\setminus\{\varnothing\})$. In this case $\mathcal S_f^+$ is the augmented stratification of $\mathcal S_f$, and $f^+$ induces an isomorphism from $(\mathcal S_f^+,\leq)$ onto $f(K\setminus\{\varnothing\})^+$. Every combinatorial stratification $\mathcal S$ arises in this way, as $\mathcal S=\mathcal S_{\mathcal S}$, and then $\mathcal S^+=\mathcal S_{\mathcal S}^+$ is the fibre partition of the augmented labelling $\mathcal S^+:K\to\mathcal S^+$.
:::

**Proof.**
Let $X=f^{-1}(p)$ and $Y=f^{-1}(q)$ be fibres. If $X\cap\overline Y\neq\varnothing$, some simplex of $X$ is a face of some simplex of $Y$, so $p\leq q$ by monotonicity. Then every $x\in X$ has $f(x)=p\leq q$, and by openness $x$ is a face of a simplex labelled $q$, that is, of a simplex of $Y$. Hence $X\subseteq\overline Y$, and the frontier condition holds. The same argument shows that $X\leq Y$ if and only if $p\leq q$. Since $p\mapsto f^{-1}(p)$ is a bijection from the image onto $\mathcal S_f$, it is an isomorphism of posets. For a stratification $\mathcal S$, the label map $\mathcal S$ is order-preserving by monotonicity along faces, its fibres are the strata, and it is open: if $\mathcal S(\sigma)\leq T$, then $\sigma\in\overline T$, so $\sigma$ is a face of some $\tau\in T$. For the augmentations, the fibres of $f^+$ are those of $f$ together with $(f^+)^{-1}(\varnothing)=\{\varnothing\}$, and the adjoined least elements correspond. $\square$

A labelling that is not open, or a partition that is not a stratification, can always be refined to a stratification, and there is a best way to do so. A partition $\mathcal R$ **refines** a partition $\mathcal P$ if every piece of $\mathcal R$ lies in a piece of $\mathcal P$. The **join** of a family of partitions is the finest partition that each of them refines; its pieces are the classes of the equivalence relation generated by "lying in a common piece of some member".

::: {.proposition name="Coarsest stratified refinement"}
Let $\mathcal P$ be a partition of $K\setminus\{\varnothing\}$.

1. The join of any family of combinatorial stratifications refining $\mathcal P$ is a combinatorial stratification refining $\mathcal P$. If every member has connected strata, so does the join.
2. Consequently there is a coarsest combinatorial stratification $\mathcal P^\natural$ refining $\mathcal P$, and a coarsest combinatorial stratification $\mathcal P^{c}$ with connected strata refining $\mathcal P$.
3. If $\mathcal R$ is any stratification refining $\mathcal P$ (with connected strata), sending each stratum of $\mathcal R$ to the stratum of $\mathcal P^\natural$ (of $\mathcal P^{c}$) containing it is an order-preserving map of frontier orders.
4. $\mathcal P$ is a stratification if and only if $\mathcal P^\natural=\mathcal P$. The partition $\pi_0\mathcal P$ into the connected components of the pieces of $\mathcal P$ is a stratification if and only if $\mathcal P^{c}=\pi_0\mathcal P$.
:::

**Proof.**
(1) Let $\{\mathcal R_i\}$ be the family and $\mathcal R$ its join. Each piece of $\mathcal R$ is a union of pieces of the $\mathcal R_i$ lying in one piece of $\mathcal P$, so $\mathcal R$ refines $\mathcal P$. Let $X,Y\in\mathcal R$ with $X\cap\overline Y\neq\varnothing$.

First, if a piece $C\subseteq X$ of some $\mathcal R_i$ meets $\overline Y$, then $C\subseteq\overline Y$. Indeed, pick $c\in C$ and $y\in Y$ with $c\subseteq y$, and let $D$ be the piece of $\mathcal R_i$ containing $y$. Then $D\subseteq Y$, because $\mathcal R_i$ refines $\mathcal R$, and $C\cap\overline D\ni c$, so $C\subseteq\overline D\subseteq\overline Y$ by the frontier condition for $\mathcal R_i$.

Now $X$ meets $\overline Y$, so some member piece $C_0\subseteq X$ does, and $C_0\subseteq\overline Y$. By the definition of the join, $X$ is an equivalence class of the relation generated by lying in a common member piece. So every $x\in X$ lies in a member piece $C_k$ for which there is a finite sequence $C_0,C_1,\ldots,C_k$ of member pieces with $C_{j}\cap C_{j+1}\neq\varnothing$; all of them lie in $X$. This chain is a chain of overlaps, not a path in the poset topology, so no connectedness of $X$ is used. Inductively, $C_{j+1}$ meets $C_j\subseteq\overline Y$, so $C_{j+1}\subseteq\overline Y$. Hence $X\subseteq\overline Y$. If all member pieces are connected, each piece of $\mathcal R$ is a union of connected sets chained by nonempty intersections, hence connected.

(2) The partition of $K\setminus\{\varnothing\}$ into single simplices refines $\mathcal P$, has connected strata, and is a stratification: if $\{\sigma\}$ meets $\overline{\{\tau\}}$, then $\sigma\subseteq\tau$, so $\{\sigma\}\subseteq\overline{\{\tau\}}$. So the families in (1) are nonempty, and their joins are the coarsest members.

(3) Let $A,B$ be strata of $\mathcal R$ with $A\leq B$, and let $A^\ast,B^\ast$ be the strata of $\mathcal P^\natural$ containing them. Then $A^\ast\cap\overline{B^\ast}\supseteq A\cap\overline B=A\neq\varnothing$, so $A^\ast\leq B^\ast$. The same argument applies to $\mathcal P^{c}$.

(4) The first statement is clear. A stratification with connected strata refining $\mathcal P$ also refines $\pi_0\mathcal P$, since each of its strata is connected and lies in a piece of $\mathcal P$. So if $\pi_0\mathcal P$ is a stratification, it is the coarsest one with connected strata. $\square$

For a labelling $f$ we write $f^\natural$ and $f^{c}$ for the refinements of its fibre partition $\mathcal S_f$. For a stratification $\mathcal S$, we have $\mathcal S^\natural=\mathcal S$, while $\mathcal S^{c}$ refines the partition $\pi_0\mathcal S$ into the components of the strata and can be strictly finer. Openness is not inherited by components: labelled links of a stratification are open, but splitting their fibres into components can violate the frontier condition, and the coarsest connected refinement then splits further (see the example in the section on labelled links). Under the local transport property, $\mathcal S^{c}=\pi_0\mathcal S$ (see the section on local transport), so strata may then be assumed connected without loss of generality.

In particular, the labellings $\mathcal S:K\setminus\{\varnothing\}\to\mathcal S^+$ and $\mathcal S^+:K\to\mathcal S^+$ of the conventions are open and induce the stratification $\mathcal S$ and its augmentation $\mathcal S^+$, as announced; this justifies using one symbol for the partition and for its labelling. More generally, a **labelled complex** $(L,f)$ is a simplicial complex $L$ with a labelling $f:L\setminus\{\varnothing\}\to P$, and its **labelled link** at $\tau\in L$ is $\operatorname{lk}_L(\tau)$ with the labelling $f_\tau(\rho)=f(\tau\cup\rho)$ of its proper simplices.

<!-- ::: {.definition name="Additional Conditions"}
1. **Local finiteness.** Every simplex of $K$ has a neighborhood that intersects only finitely many strata.

2. **Manifold condition.** Each stratum $S_\alpha$ is locally closed and connected, and its geometric realization is a topological $n_\alpha$-manifold. That is, the geometric realization of the star of each simplex in the stratum is homeomorphic to an $n_\alpha$-disk.

The local finiteness condition ensures that the stratification has finite local complexity: every simplex has a neighborhood meeting only finitely many strata. This is related in spirit to local finiteness conditions on abstract polytopes.
::: -->

## Paths and path homotopy

The frontier condition induces an order relation on the strata and thereby provides a hierarchical description of their incidences.
This hierarchy resembles the face poset of an abstract polytope, but it is not required to satisfy all of its axioms. In particular, a poset can encode at most one order relation between any given pair of elements. It therefore cannot distinguish multiple locally distinct incidences between the same pair of strata. Consider, for example, two internally tangent circles and the crescent-shaped region between them. At the tangent point, the outer circle is incident to the crescent region through two distinct local directions. Although these incidences are geometrically different, the corresponding elements in a poset can express only a single order relation. To retain this information, we will use paths in the simplicial complex to describe incidences and distinguish their different local realizations.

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

::: {.proposition name="Connectedness implies path-connectedness"}
Let $K$ be an abstract simplicial complex, equipped with the poset topology induced by the face relation. If a subset $S\subseteq K$ of proper simplices is connected in this topology, then $S$ is path-connected; that is, any two simplices in $S$ can be joined by a path lying entirely in $S$.
:::

**Proof.**

Let $\mathcal P(K)$ denote the face poset of $K$, ordered by inclusion. For each simplex $\sigma\in K$, its smallest open neighborhood in the poset topology is
$$
U_\sigma=\{\tau\in K:\sigma\subseteq\tau\}.
$$

Fix a simplex $\sigma_0\in S$, and let $A\subseteq S$ be the set of all simplices that can be joined to $\sigma_0$ by a path lying entirely in $S$.

We first show that $A$ is open in the subspace topology on $S$. If $\sigma\in A$, then every simplex $\tau\in U_\sigma\cap S$ satisfies $\sigma\subseteq\tau$. Since $\sigma$ and $\tau$ are either equal or differ by a face inclusion, they can be joined by a path lying entirely in $S$. Hence $\tau\in A$, and therefore
$$
U_\sigma\cap S\subseteq A.
$$
Thus,
$$
A=\bigcup_{\sigma\in A}(U_\sigma\cap S)
$$
is open in $S$.

Next, we show that $S\setminus A$ is open in the subspace topology. If $\sigma\in S\setminus A$, then no simplex in $U_\sigma\cap S$ can belong to $A$, since otherwise $\sigma$ could be joined to that simplex by a face inclusion and hence to $\sigma_0$. Thus,
$$
U_\sigma\cap S\subseteq S\setminus A.
$$
Consequently, $S\setminus A$ is open in $S$.

Therefore, $A$ is both open and closed in $S$. Since $A$ is nonempty and $S$ is connected, we must have $A=S$.

Hence, any two simplices in $S$ can be joined by a path lying entirely in $S$. Therefore, $S$ is path-connected. $\square$

::: {.definition name="Path homotopy"}
Two paths $p$ and $q$ with the same endpoints are **homotopic**, denoted by $p\simeq q$, if there exists a finite sequence of paths
$$
p=p_0,p_1,\ldots,p_m=q
$$
such that each $p_{j+1}$ is obtained from $p_j$ by one of the following **elementary moves** or its inverse:

1. **Stutter removal:** replace a subpath $(\sigma_i,\sigma_{i+1})$ with $\sigma_i=\sigma_{i+1}$ by $(\sigma_i)$.
2. **Face insertion:** replace a subpath $(\sigma_i,\sigma_{i+1})$ by $(\sigma_i,\sigma',\sigma_{i+1})$.

Each elementary move is required to produce a valid path, meaning that every pair of consecutive simplices satisfies the adjacency condition in the definition of a path. In a face insertion, $\sigma'$ is therefore comparable with both $\sigma_i$ and $\sigma_{i+1}$; since $\sigma_i$ and $\sigma_{i+1}$ are also comparable, $\{\sigma_i,\sigma',\sigma_{i+1}\}$ is a chain of $K$.

The **homotopy class** of $p$ is denoted by $[p]_{\simeq}$.
:::

::: {.proposition name="Path groupoid"}
Concatenation of paths induces a well-defined composition of homotopy classes
$$
[q]_{\simeq}\cdot[p]_{\simeq}=[p*q]_{\simeq},
$$
and with this composition the proper simplices of $K$ and the homotopy classes of paths between them form a groupoid, denoted by $\Pi(K)$. The identity at $\sigma$ is the class of the one-element path $(\sigma)$, and the inverse of $[p]_{\simeq}$ is $[\bar p]_{\simeq}$.

More generally, for a subset $A\subseteq K$, paths in $A$ and homotopies through paths in $A$ form a groupoid $\Pi(A)$.
:::

**Proof.**
An elementary move applied inside $p$ or inside $q$ is an elementary move applied inside $p*q$, so composition is well defined on classes. Concatenation is associative on the nose, and $(\sigma)$ is a two-sided unit.

For inverses, it suffices to treat a single step. Let $(\sigma,\tau)$ be a path, so $\sigma$ and $\tau$ are comparable. Then
$$
(\sigma,\tau)*(\tau,\sigma)=(\sigma,\tau,\sigma)\simeq(\sigma,\sigma)\simeq(\sigma),
$$
where the first move deletes $\tau$ (the inverse of a face insertion: $\{\sigma,\tau,\sigma\}$ is a chain) and the second removes a stutter. For a general path $p$, the reverse $\bar p$ is cancelled step by step from the middle of $p*\bar p$. The same argument applies verbatim inside $A$, since every move used stays in $A$. $\square$

A path records a sequence of locally adjacent simplices, allowing movement through the face hierarchy of the simplicial complex. To compare such paths, we introduce a combinatorial notion of path homotopy based on elementary local transformations. Unlike the usual topological notion of path homotopy, which is defined by continuous deformation, our definition operates entirely on sequences of simplices. elementary transformations capture local changes in the combinatorial route without requiring an explicit geometric realization.

The resulting homotopy classes provide a combinatorial description of connectivity that can be used to distinguish different ways in which simplices are connected.

## Relation to the geometric realization

Everything so far is purely combinatorial. We now record how it corresponds to the geometric realization $|K|$. For $\sigma\in K$, let $\operatorname{int}\sigma\subseteq|K|$ denote the open simplex, with $\operatorname{int}\varnothing=\varnothing$, so that $|K|$ is the disjoint union of the open proper simplices. For $A\subseteq K$, put
$$
|A|^\circ=\bigcup_{\sigma\in A}\operatorname{int}\sigma\subseteq|K|.
$$

::: {.proposition name="Closure and connectedness in the realization"}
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

(2) Suppose $A$ is connected in the poset topology. By the proposition above it is path-connected, so any two of its simplices are joined by a path in $A$. For consecutive simplices $\rho\subseteq\tau$ of such a path, $\operatorname{int}\rho\cup\operatorname{int}\tau$ is connected, because $\operatorname{int}\tau$ is connected and $\operatorname{int}\rho\subseteq\overline{\operatorname{int}\tau}$. Hence $|A|^\circ$ is a chain of connected sets with consecutive members meeting in closure, and is connected.

Conversely, suppose $A=A_1\sqcup A_2$ with $A_1,A_2$ nonempty and open in $A$. Openness in the poset topology means that no simplex of $A_1$ is comparable with a simplex of $A_2$: if $\rho\subseteq\tau$ with $\rho\in A_1$, then $\tau\in U_\rho\cap A\subseteq A_1$, and similarly for $A_2$. By (1),
$$
\overline{|A_1|^\circ}\cap|A_2|^\circ=|\overline{A_1}\cap A_2|^\circ=\varnothing,
$$
since a simplex of $A_2$ lying below a simplex of $A_1$ would be comparable with it. Symmetrically $|A_1|^\circ\cap\overline{|A_2|^\circ}=\varnothing$, so $|A|^\circ$ is the union of two nonempty separated sets and is disconnected.

The final statement follows: by (1), $|S_\alpha|^\circ\cap\overline{|S_\beta|^\circ}=|S_\alpha\cap\overline{S_\beta}|^\circ$ and $|S_\alpha|^\circ\subseteq\overline{|S_\beta|^\circ}$ if and only if $S_\alpha\subseteq\overline{S_\beta}$. For the components, let $C$ be a component of a stratum $S$. Then $|C|^\circ$ is connected by (2), and $C$ and $S\setminus C$ are open in $S$, so by the converse part of the proof of (2), $|C|^\circ$ and $|S\setminus C|^\circ$ are separated. Hence $|C|^\circ$ is a component of $|S|^\circ$. $\square$

Thus a combinatorial stratification is the same thing as a stratification of the polyhedron $|K|$ into unions of open simplices satisfying the frontier condition. Paths also correspond: a path is exactly an edge path in the barycentric subdivision $\operatorname{sd}K$ (defined in the section on local structure), whose vertices are the simplices of $K$ and whose edges join comparable simplices.

::: {.theorem name="Combinatorial and topological path classes"}
Let $A\subseteq K$ consist of proper simplices, and let $\operatorname{sd}A\subseteq\operatorname{sd}K$ be the subcomplex consisting of the chains of elements of $A$. Then
$$
\Pi(A)\;\cong\;\Pi_1\bigl(|\operatorname{sd}A|\bigr)\big|_{\{\hat\sigma\,:\,\sigma\in A\}},
$$
the fundamental groupoid of the realization of $\operatorname{sd}A$, restricted to the barycenters $\hat\sigma$ of the simplices of $A$. In particular $\Pi(K)$ is equivalent to the fundamental groupoid of $|K|$, and for a proper stratum $S$ (which is locally closed), $|\operatorname{sd}S|$ is a deformation retract of $|S|^\circ$, so $\Pi(S)$ is equivalent to the fundamental groupoid of $|S|^\circ$.
:::

**Proof.**
A path in $A$ is an edge path in the simplicial complex $\operatorname{sd}A$, possibly with stationary edges. Stutter removal is the removal of a stationary edge, and face insertion replaces an edge $(\sigma_i,\sigma_{i+1})$ by two edges $(\sigma_i,\sigma'),(\sigma',\sigma_{i+1})$ with $\{\sigma_i,\sigma',\sigma_{i+1}\}$ a simplex of $\operatorname{sd}A$. These are exactly the generating relations of the edge-path groupoid of a simplicial complex, which is isomorphic to the fundamental groupoid of its realization on the vertices [Spanier, *Algebraic Topology*, §3.6]. Every subset $A$ yields a subcomplex $\operatorname{sd}A$, since a subset of a chain is a chain.

For the last assertion, $|\operatorname{sd}A|$ is the union of the open simplices of $|\operatorname{sd}K|$ spanned by chains in $A$, and $|A|^\circ$ deformation retracts onto it by the standard straight-line retraction of each open simplex $\operatorname{int}\sigma$, $\sigma\in A$, away from the faces of $\sigma$ not in $A$. $\square$

<!-- rewrite3 TODO: the deformation retraction in the last paragraph is standard but should be written out or cited precisely. -->

This theorem is what justifies using combinatorial homotopy in topological arguments, for example in the Möbius band example of the section on the exit-path category. Paths avoid $\varnothing$ by definition; otherwise every two simplices would be joined through the least element $\varnothing$, and $\Pi(K)$ would be trivial.

# Local Structure

This section studies the neighborhood of a single simplex. Everything is combinatorial until the last subsection, which interprets the results in the geometric realization.

## Links and barycentric subdivision

We recall standard facts about simplicial links. As for $K$, the link is an abstract simplicial complex containing the empty simplex.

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

::: {.proposition name="The simplicial link is an abstract simplicial complex"}
Let $K$ be an abstract simplicial complex and let $\sigma\in K$. Then $\operatorname{lk}_K(\sigma)$ is an abstract simplicial complex.
:::

**Proof.**  
We verify the defining properties of an abstract simplicial complex.

First, since $\sigma\in K$ and
$$
\varnothing\cap\sigma=\varnothing,
\qquad
\varnothing\cup\sigma=\sigma\in K,
$$
we have $\varnothing\in\operatorname{lk}_K(\sigma)$.

Next, let $\tau\in\operatorname{lk}_K(\sigma)$ and let $\rho\subseteq\tau$. By definition,
$$
\tau\cap\sigma=\varnothing
\quad\text{and}\quad
\tau\cup\sigma\in K.
$$
Since $\rho\subseteq\tau$, we also have
$$
\rho\cap\sigma=\varnothing.
$$
Moreover,
$$
\rho\cup\sigma\subseteq\tau\cup\sigma.
$$
As $K$ is an abstract simplicial complex, it is closed under taking subsets. Hence
$$
\rho\cup\sigma\in K.
$$
Therefore,
$$
\rho\in\operatorname{lk}_K(\sigma).
$$

Thus $\operatorname{lk}_K(\sigma)$ contains the empty simplex and is closed under taking subsets. Hence it is an abstract simplicial complex. $\square$

::: {.proposition name="Composition of simplicial links"}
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
By definition,
$$
\begin{aligned}
\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(\tau)
=
\bigl\{
\rho\in\operatorname{lk}_K(\sigma)
\;\big|\;
\rho\cap\tau=\varnothing,\;
\rho\cup\tau\in\operatorname{lk}_K(\sigma)
\bigr\}.
\end{aligned}
$$

Since $\rho\in\operatorname{lk}_K(\sigma)$, we have
$$
\rho\cap\sigma=\varnothing,
\qquad
\rho\cup\sigma\in K.
$$
Similarly, $\rho\cup\tau\in\operatorname{lk}_K(\sigma)$ if and only if
$$
(\rho\cup\tau)\cap\sigma=\varnothing,
\qquad
\rho\cup\tau\cup\sigma\in K.
$$

Using $\sigma\cap\tau=\varnothing$, these conditions are equivalent to
$$
\rho\cap(\sigma\cup\tau)=\varnothing,
\qquad
\rho\cup(\sigma\cup\tau)\in K.
$$

Therefore,
$$
\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(\tau)
=
\left\{
\rho\in K
\;\middle|\;
\rho\cap(\sigma\cup\tau)=\varnothing,\;
\rho\cup(\sigma\cup\tau)\in K
\right\}.
$$

The right-hand side is precisely
$$
\operatorname{lk}_K(\sigma\cup\tau).
$$
Hence the equality follows. $\square$

Barycentric subdivisions organize chains of simplices into a simplicial complex.

::: {.definition name="Barycentric subdivision"}
Let $K$ be an abstract simplicial complex. Its **barycentric subdivision**, denoted by $\operatorname{sd}K$, is the abstract simplicial complex whose vertices correspond to the proper simplices of $K$, and whose simplices correspond to strictly increasing chains of proper simplices in $K$. More precisely,
$$
\operatorname{sd}K
=
\left\{
\{\sigma_0,\ldots,\sigma_n\}
\;\middle|\;
\sigma_0\subsetneq\cdots\subsetneq\sigma_n
\right\}.
$$
:::

In particular, strictly increasing paths can be studied as simplices in the barycentric subdivision. This interpretation allows us to use the simplicial structure of $\operatorname{sd}K$ to investigate the local behavior of combinatorial paths.

::: {.theorem name="Link decomposition in barycentric subdivision"}
Let $K$ be an abstract simplicial complex and let $\sigma$ be a proper simplex of $K$, regarded as a vertex of $\operatorname{sd}K$. Then
$$
\operatorname{lk}_{\operatorname{sd}K}(\sigma)
\cong
\operatorname{sd}(\partial\sigma)
*
\operatorname{sd}(\operatorname{lk}_K(\sigma)).
$$
:::

**Proof.**  
Define the posets
$$
P_-(\sigma)
=
\{\rho\in K\mid \varnothing\neq\rho\subsetneq\sigma\},
$$
and
$$
P_+(\sigma)
=
\{\tau\in K\mid \sigma\subsetneq\tau\},
$$
both ordered by inclusion.

Recall that the vertices of $\operatorname{sd}K$ correspond to the proper simplices of $K$, and a collection of vertices spans a simplex if and only if the corresponding simplices form a strictly increasing chain under inclusion.

A simplex in $\operatorname{lk}_{\operatorname{sd}K}(\sigma)$ therefore corresponds to a chain of proper simplices of $K$ that can be extended by $\sigma$ to form a strictly increasing chain. Such a chain consists of proper faces and proper cofaces of $\sigma$.

Furthermore, every proper face of $\sigma$ is contained in every proper coface of $\sigma$. Consequently, any chain in $P_-(\sigma)$ can be combined with any chain in $P_+(\sigma)$ to form a chain in the face poset of $K$. It follows that
$$
\operatorname{lk}_{\operatorname{sd}K}(\sigma)
\cong
\Delta(P_-(\sigma))*\Delta(P_+(\sigma)).
$$

We now identify the two factors. Since $P_-(\sigma)$ is precisely the face poset of the boundary complex $\partial\sigma$, we have
$$
\Delta(P_-(\sigma))
\cong
\operatorname{sd}(\partial\sigma).
$$

For the upper poset, consider the map
$$
\begin{aligned}
\varphi:P_+(\sigma)&\longrightarrow
F(\operatorname{lk}_K(\sigma)),\\
\tau&\longmapsto\tau\setminus\sigma,
\end{aligned}
$$
where $F(\operatorname{lk}_K(\sigma))$ denotes the poset of proper simplices of $\operatorname{lk}_K(\sigma)$.

This map is an order isomorphism, with inverse
$$
\eta\longmapsto\sigma\cup\eta.
$$
Therefore,
$$
\Delta(P_+(\sigma))
\cong
\operatorname{sd}(\operatorname{lk}_K(\sigma)).
$$

Combining the two identifications gives
$$
\operatorname{lk}_{\operatorname{sd}K}(\sigma)
\cong
\operatorname{sd}(\partial\sigma)
*
\operatorname{sd}(\operatorname{lk}_K(\sigma)).
$$
$\square$

The link decomposition separates the simplices below $\sigma$ from those above it. Among the simplices above $\sigma$, some stay in the stratum of $\sigma$; they give the directions along the stratum.

::: {.definition name="Tangential link"}
Let $\sigma\in K$ and $S=\mathcal S^+(\sigma)$. The closure $\overline S$ is a subcomplex of $K$, although $S$ itself need not be. The **tangential link** of $\sigma$ is the link of $\sigma$ in this subcomplex,
$$
\operatorname{lk}^{\parallel}(\sigma)=\operatorname{lk}_{\overline S}(\sigma).
$$
:::

::: {.lemma name="The tangential link stays in the stratum"}
Let $\sigma\in K$ and $S=\mathcal S^+(\sigma)$. Then
$$
\operatorname{lk}^{\parallel}(\sigma)=\{\tau\in\operatorname{lk}_K(\sigma)\mid \mathcal S^+(\sigma\cup\tau)=S\}.
$$
In particular, $\operatorname{lk}^{\parallel}(\sigma)$ is a subcomplex of $\operatorname{lk}_K(\sigma)$, and its complement in $\operatorname{lk}_K(\sigma)$ is closed under cofaces.
:::

**Proof.**
Let $\tau\in\operatorname{lk}_K(\sigma)$. If $\mathcal S^+(\sigma\cup\tau)=S$, then $\sigma\cup\tau\in\overline S$. Conversely, if $\sigma\cup\tau\in\overline S$, then $\mathcal S^+(\sigma\cup\tau)$ meets $\overline S$, so $\mathcal S^+(\sigma\cup\tau)\leq S$ by the frontier condition; and $\mathcal S^+(\sigma\cup\tau)\geq \mathcal S^+(\sigma)=S$ by monotonicity of strata along faces. By antisymmetry, $\mathcal S^+(\sigma\cup\tau)=S$. The link of a simplex in a subcomplex is a subcomplex of its link in $K$, and the complement of a subcomplex is closed under cofaces. $\square$

So, although a stratum is not a subcomplex, every simplex of the link of $\sigma$ in the closure $\overline S$ returns to $S$ itself: nothing in $\overline S\setminus S$ lies above $\sigma$.

The tangential link $\operatorname{lk}^{\parallel}(\sigma)$ records the directions in which one can move from $\sigma$ while staying in $\mathcal S^+(\sigma)$. If $\sigma$ is a maximal simplex of its stratum, then $\operatorname{lk}^{\parallel}(\sigma)=\{\varnothing\}$. In general $\operatorname{lk}^{\parallel}(\sigma)$ need not be a sphere, since branching inside a stratum is allowed.

<!-- [1] J. Aramayona, K.-U. Bux, J. Flechsig, N. Petrosyan, and X. Wu,
"Asymptotic mapping class groups of Cantor manifolds and their finiteness properties,"
Revista Matemática Iberoamericana (2024), Appendix A.2.
https://doi.org/10.4171/RMI/1502

[2] D. Kozlov,
Combinatorial Algebraic Topology,
Algorithms and Computation in Mathematics, Vol. 21,
Springer, 2008, §2.1.2–§2.1.5.
https://doi.org/10.1007/978-3-540-71962-5 -->

::: {.corollary name="Strictly increasing paths in the link"}
Let $K$ be an abstract simplicial complex and let $\sigma\in K$ be a proper simplex. The strictly increasing paths starting at $\sigma$,
$$
\sigma\subsetneq\sigma_1\subsetneq\cdots\subsetneq\sigma_n,
$$
are in bijective correspondence with the simplices of
$$
\operatorname{sd}(\operatorname{lk}_K(\sigma)).
$$
:::

**Proof.**  
For every $i$, write
$$
\sigma_i=\sigma\cup\tau_i,
$$
where $\tau_i\in\operatorname{lk}_K(\sigma)$ is proper. Then
$$
\sigma_1\subsetneq\cdots\subsetneq\sigma_n
$$
if and only if
$$
\tau_1\subsetneq\cdots\subsetneq\tau_n.
$$
The latter chains correspond precisely to the simplices of $\operatorname{sd}(\operatorname{lk}_K(\sigma))$.

This is also the upper-link identification established in the proof of the preceding theorem. $\square$


## Labelled links

The stratification restricts to every link. This is the combinatorial form of the slice of a conical neighborhood, and it is where local separation is defined.

::: {.definition name="Labelled link"}
Let $\sigma\in K$. The **labelled link** of $\sigma$ is the link $\operatorname{lk}_K(\sigma)$ together with the labelling of its proper simplices
$$
\mathcal S_\sigma:\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}\longrightarrow\mathcal S^+,
\qquad
\tau\longmapsto \mathcal S(\sigma\cup\tau).
$$
:::

The map $\tau\mapsto\sigma\cup\tau$ is an isomorphism of posets from $\operatorname{lk}_K(\sigma)$ onto the up-set $U_\sigma$, sending the least element $\varnothing$ to $\sigma$, and under it $\mathcal S_\sigma$ is the restriction of $\mathcal S^+$ to $U_\sigma\setminus\{\sigma\}$. The empty simplex of the link stands for $\sigma$ itself and carries no label of its own. The tangential part is mapped to the stratum of $\sigma$: for proper $\sigma$, the lemma on the tangential link gives $\mathcal S_\sigma^{-1}(\mathcal S(\sigma))=\operatorname{lk}^{\parallel}(\sigma)\setminus\{\varnothing\}$, and every other proper simplex of the link is mapped to a stratum strictly above $\mathcal S(\sigma)$. For $\sigma=\varnothing$, the labelled link is the stratification itself, $\mathcal S_\varnothing=\mathcal S$.

As with $\mathcal S$, we use $\mathcal S_\sigma$ both for the label function and for the link $\operatorname{lk}_K(\sigma)$ labelled by it. It is the labelled link of the labelled complex $(K,\mathcal S)$ in the sense of the notation above. By the corollary below, $\mathcal S_\sigma$ is a stratification of the link in its own right, the **link stratification**. Its strata, the fibres, are often disconnected even when the strata of $S$ are connected. Separating them into components gives the link partition below, which is a stratification exactly when it equals the coarsest connected refinement $\mathcal S_\sigma^{c}$, by the proposition on the coarsest stratified refinement.

Since $K$ is locally finite, $\operatorname{lk}_K(\sigma)$ is a finite complex: every simplex of the link is contained in a coface of $\sigma$, and $\sigma$ has finitely many cofaces.

::: {.lemma name="Labels in the link"}
Let $\sigma\in K$.

1. $\mathcal S_\sigma$ is monotone: $\rho\subseteq\tau$ implies $\mathcal S_\sigma(\rho)\leq \mathcal S_\sigma(\tau)$.
2. $\mathcal S_\sigma(\tau)\geq \mathcal S^+(\sigma)$ for every proper $\tau\in\operatorname{lk}_K(\sigma)$.
3. $\mathcal S_\sigma$ is open: if $\tau\in\operatorname{lk}_K(\sigma)$ is proper and $T\geq \mathcal S_\sigma(\tau)$ is a label of the link, then $\mathcal S_\sigma(\rho)=T$ for some $\rho\supseteq\tau$ in $\operatorname{lk}_K(\sigma)$.
:::

**Proof.**
(1) $\rho\subseteq\tau$ gives $\sigma\cup\rho\subseteq\sigma\cup\tau$, and strata are monotone along faces. (2) follows from $\sigma\subseteq\sigma\cup\tau$. (3) Since $\mathcal S(\sigma\cup\tau)\leq T$, the frontier condition gives $\sigma\cup\tau\in\overline T$, so $\sigma\cup\tau\subseteq\eta$ for some $\eta\in T$; put $\rho=\eta\setminus\sigma$. $\square$

::: {.corollary name="Labelled links are stratifications"}
For every $\sigma\in K$, the nonempty fibres of $\mathcal S_\sigma$ form a combinatorial stratification of $\operatorname{lk}_K(\sigma)$. Its frontier order is the frontier order of $\mathcal S$ restricted to the labels that occur, which are strata $T\geq \mathcal S(\sigma)$.
:::

**Proof.**
By (1) and (3), $\mathcal S_\sigma$ is an open labelling of the link. Apply the proposition on stratifications as labellings. $\square$

::: {.proposition name="Labelled links are hereditary"}
Let $\sigma\in K$ and $\tau\in\operatorname{lk}_K(\sigma)$. Under the identification
$\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(\tau)=\operatorname{lk}_K(\sigma\cup\tau)$ of the composition proposition,
$$
(\mathcal S_\sigma)_\tau=\mathcal S_{\sigma\cup\tau},
$$
where $(\mathcal S_\sigma)_\tau(\rho)=\mathcal S_\sigma(\tau\cup\rho)$ is the labelled link of $\tau$ in the labelled complex $\mathcal S_\sigma$.
:::

**Proof.**
For $\rho\in\operatorname{lk}_K(\sigma\cup\tau)$,
$$
(\mathcal S_\sigma)_\tau(\rho)=\mathcal S_\sigma(\tau\cup\rho)=\mathcal S(\sigma\cup\tau\cup\rho)=\mathcal S_{\sigma\cup\tau}(\rho).
\qquad\square
$$

Thus taking the labelled link of a labelled link is again taking a labelled link. This is the combinatorial form of the statement that the vertex figure of a vertex figure is a vertex figure.

::: {.definition name="Local incidences and local separation"}
Let $\sigma\in K$ and $T\in\mathcal S$ with $T>\mathcal S^+(\sigma)$. A **local incidence** of $T$ at $\sigma$ is a connected component, in the poset topology of $\operatorname{lk}_K(\sigma)$, of the fibre
$$
\mathcal S_\sigma^{-1}(T)=\{\tau\in\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}\mid \mathcal S(\sigma\cup\tau)=T\}.
$$
We write $\Lambda_\sigma(T)$ for the set of local incidences of $T$ at $\sigma$. The stratum $T$ is **locally separated** at $\sigma$ if $\lvert\Lambda_\sigma(T)\rvert\geq2$.

The **link partition** $\mathcal L_\sigma$ is the partition of $\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}$ into the connected components of the fibres $\mathcal S_\sigma^{-1}(T)$, for all $T\in\mathcal S$, and $(\mathcal L_\sigma)^+$ is its augmentation by $\{\varnothing\}$.
:::

The fibre over $\mathcal S^+(\sigma)$ is the tangential link with $\varnothing$ removed, and its components are the pieces of $\mathcal L_\sigma$ over $\mathcal S^+(\sigma)$; for $T>\mathcal S^+(\sigma)$ the pieces of $\mathcal L_\sigma$ over $T$ are exactly the local incidences of $T$ at $\sigma$. Thus the link carries a partition of the same kind as $K$, and the improper stratum of its augmentation corresponds to $\sigma$ itself.

For $\sigma=\varnothing$, the fibre $\mathcal S_\varnothing^{-1}(T)$ is the stratum $T$ itself, so $\Lambda_\varnothing(T)=\pi_0(T)$ is the set of components of $T$, and $\mathcal L_\varnothing=\pi_0\mathcal S$ is the partition into components of strata. When the strata are connected, the improper stratum is incident to every stratum in exactly one way; this will make it the initial object of the incidence structure.

::: {.proposition name="Incidence order on the link"}
Let $\sigma\in K$. For $X,Y\in\mathcal L_\sigma$, write $X\preceq Y$ if there are $X=X_0,X_1,\ldots,X_k=Y$ in $\mathcal L_\sigma$ such that some simplex of $X_{i}$ is a face of some simplex of $X_{i+1}$ for each $i$. Then $\preceq$ is a partial order, and $X\preceq Y$ implies $\mathcal S_\sigma(X)\leq \mathcal S_\sigma(Y)$.
:::

**Proof.**
Reflexivity and transitivity hold by construction, and the label inequality follows from monotonicity of $\mathcal S_\sigma$ along each step. For antisymmetry, suppose $X\preceq Y\preceq X$. All labels along the two sequences are equal to $\mathcal S_\sigma(X)$, so all members lie in the single set $\mathcal S_\sigma^{-1}(\mathcal S_\sigma(X))\setminus\{\varnothing\}$. Two members joined by a face relation inside one fibre are comparable simplices of that fibre, hence lie in the same connected component. Therefore all members coincide with $X$, and $X=Y$. $\square$

The link partition is a partition into connected pieces with a monotone labelling, but it need not satisfy the frontier condition in $\operatorname{lk}_K(\sigma)$, even when $\mathcal S$ does.

::: {.example name="The frontier condition does not pass to links"}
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

When the link partition does satisfy the frontier condition, $(\operatorname{lk}_K(\sigma),\mathcal L_\sigma)$ is itself a combinatorial stratification, and the theory applies recursively. We say that $\mathcal S$ is **link-regular at $\sigma$** in this case; equivalently, $\mathcal L_\sigma=\mathcal S_\sigma^{c}$, the coarsest stratification with connected strata refining the link stratification. At $\sigma=\varnothing$, link-regularity says that $\pi_0\mathcal S$ is a stratification, that is, $\mathcal S^{c}=\pi_0\mathcal S$. The example shows that this is a genuine condition; it is the combinatorial analogue of requiring the slice of a conical neighborhood to be a stratified space.

Link-regularity follows from the local transport property, introduced below.

## Chains and local incidences

We now restrict attention to paths that never move back into a lower stratum. These paths will represent incidences between strata.

::: {.definition name="Exit path"}
Let $S,T\in\mathcal S$. An **exit path** from $S$ to $T$ is a path
$$
p=(\sigma_0,\ldots,\sigma_n)
$$
such that $\sigma_0\in S$, $\sigma_n\in T$, and the strata encountered along the path are nondecreasing with respect to the frontier order.
:::

The improper stratum has no exit paths, since paths consist of proper simplices; its incidences with other strata are recorded by $\Lambda_\varnothing(T)$ and will be added when the incidence structure is made bounded.

::: {.proposition name="Strictly increasing paths are exit paths"}
Let $K$ be an abstract simplicial complex equipped with a combinatorial stratification $\mathcal S$.

Every strictly increasing path
$$
p=(\sigma_0,\sigma_1,\ldots,\sigma_n),
\qquad
\sigma_0\subsetneq\sigma_1\subsetneq\cdots\subsetneq\sigma_n,
$$
is an exit path.
:::

**Proof.**  
Let $S_i\in\mathcal S$ denote the stratum containing $\sigma_i$. Since
$$
\sigma_0\subsetneq\sigma_1\subsetneq\cdots\subsetneq\sigma_n,
$$
the face relation implies that
$$
\sigma_i\in\overline{\{\sigma_{i+1}\}}
$$
for every $0\leq i<n$, with respect to the poset topology.

We obtain
$$
S_i\cap\overline{S_{i+1}}\neq\varnothing,
$$
and
$$
S_i\subseteq\overline{S_{i+1}},
$$
which, by the definition of the frontier order, is equivalent to
$$
S_i\leq S_{i+1}.
$$
Therefore,
$$
S_0\leq S_1\leq\cdots\leq S_n.
$$
Hence $p$ is an exit path. $\square$


::: {.proposition name="Existence of exit path"}
Let $K$ be a simplicial complex equipped with a stratification, and let $S<T$ in $\mathcal S$. Then for every simplex $\sigma\in S$, there exists a strictly increasing exit path
$$
p=(\sigma_0,\ldots,\sigma_n)
$$
from $S$ to $T$ with $\sigma_0=\sigma$.
:::

**Proof.**  

Let $\sigma\in S$. Since $S \subseteq \overline{T}$, there exists a simplex $\tau\in T$ such that
$$
\sigma\subseteq\tau.
$$
We can choose a chain
$$
\sigma=\sigma_0
\subsetneq\sigma_1
\subsetneq\cdots
\subsetneq\sigma_n=\tau,
$$
which is a strictly increasing exit path from $S$ to $T$ starting at $\sigma$. $\square$

We now count the different ways a chain can leave a simplex.

::: {.proposition name="Chains realize local incidences"}
Let $\sigma\in K$ be proper and $T\in\mathcal S$ with $T\neq \mathcal S(\sigma)$. Let $\mathcal C_\sigma(T)$ be the set of strictly increasing paths $\sigma=\sigma_0\subsetneq\sigma_1\subsetneq\cdots\subsetneq\sigma_n$ with $\mathcal S(\sigma_n)=T$, and let $\approx$ be the equivalence relation on $\mathcal C_\sigma(T)$ generated by

1. inserting or deleting an intermediate simplex $\sigma_i$, $0<i<n$, and
2. inserting or deleting the last simplex: appending $\sigma_{n+1}\supsetneq\sigma_n$, or removing $\sigma_n$.

Each move is required to produce an element of $\mathcal C_\sigma(T)$ again.

Then
$$
\mathcal C_\sigma(T)/{\approx}\;\cong\;\Lambda_\sigma(T),
\qquad
[\sigma_0\subsetneq\cdots\subsetneq\sigma_n]\longmapsto\text{the component of }\sigma_n\setminus\sigma .
$$
:::

**Proof.**
By the corollary on strictly increasing paths, $\sigma_i\mapsto\tau_i=\sigma_i\setminus\sigma$ identifies chains from $\sigma$ with chains in $\operatorname{lk}_K(\sigma)$, and $\mathcal S(\sigma_n)=T$ means $\tau_n\in \mathcal S_\sigma^{-1}(T)$. The map is therefore defined on chains.

It is constant on classes: move (1) does not change $\tau_n$. Move (2) replaces the last simplex by a comparable one, $\sigma_{n+1}\supsetneq\sigma_n$ or $\sigma_{n-1}\subsetneq\sigma_n$, and since the result lies in $\mathcal C_\sigma(T)$, the new last simplex is again in $T$. So $\tau_n$ is replaced by a comparable simplex of the same fibre, which lies in the same component.

It is surjective: for $\tau\in \mathcal S_\sigma^{-1}(T)$, the chain $(\sigma,\sigma\cup\tau)$ maps to the component of $\tau$; it is strict because $\tau\neq\varnothing$.

It is injective: by move (1), every chain is equivalent to the two-element chain $(\sigma,\sigma_n)$. If $\tau_n$ and $\tau_n'$ lie in one component of $\mathcal S_\sigma^{-1}(T)$, they are joined by a path in that fibre, by the proposition that connected subsets are path-connected. Each step of this path compares two simplices $\tau\subsetneq\tau'$ of the fibre, in one direction or the other. The chains $(\sigma,\sigma\cup\tau)$ and $(\sigma,\sigma\cup\tau')$ are related by appending $\sigma\cup\tau'$ (move (2)) and then deleting the intermediate simplex $\sigma\cup\tau$ (move (1)), or by the reverse. Every chain along the way lies in $\mathcal C_\sigma(T)$, because $\sigma\subsetneq\sigma\cup\tau$. $\square$

Thus the local incidences of $T$ at $\sigma$ are counted by chains, with no further constraint: a chain starting at $\sigma$ cannot return below $\sigma$, because it stays in the finite up-set $U_\sigma$, and $U_\sigma$ has the minimum $\sigma$. This is the combinatorial reason why no condition corresponding to strict exit paths in a topological neighborhood is needed.

## Local transport

Local incidences can be compared along a stratum. Moving from a simplex to a smaller one in the same stratum carries every simplex of a fibre at the larger simplex to a simplex of the corresponding fibre at the smaller one. Comparing only the components of the fibres is too weak: a fibre can stay connected while its shape changes, as in the pinched example below. We therefore transport whole fibres, up to homology. Three levels of transport will be distinguished: components only, homology, and homotopy. The incidence structure of the later sections needs only components, homology is the computable level that still sees the shape of the fibres, and homotopy is the level at which the combinatorics meets stratified topology.

For $\sigma\in K$ and $T\in\mathcal S$, write
$$
F_\sigma(T)=\mathcal S_\sigma^{-1}(T)
$$
for the **fibre** of $T$ at $\sigma$, regarded as a poset under inclusion, with the homology and homotopy type of its order complex. By definition, the local incidences are the connected components of the fibre, each a subposet with its own shape:
$$
F_\sigma(T)=\coprod_{X\in\Lambda_\sigma(T)}X .
$$
Only when we pass to the index set $\pi_0F_\sigma(T)$ is the shape of each incidence forgotten; counting incidences uses this set, but transport must not.

::: {.definition name="Restriction of fibres"}
Let $\sigma\subseteq\sigma'$ be simplices of $K$, and let $T\in\mathcal S$ with $T>\mathcal S^+(\sigma')$. The **restriction map** is
$$
\rho_{\sigma'\sigma}:F_{\sigma'}(T)\longrightarrow F_\sigma(T),
\qquad
\tau\longmapsto(\sigma'\setminus\sigma)\cup\tau,
$$
and $r_{\sigma'\sigma}:\Lambda_{\sigma'}(T)\to\Lambda_\sigma(T)$ sends a local incidence $X'$ to the local incidence containing $\rho_{\sigma'\sigma}(X')$; it is $\pi_0(\rho_{\sigma'\sigma})$ on index sets. Together, $r_{\sigma'\sigma}$ and the restricted maps $\rho_{\sigma'\sigma}|_{X'}:X'\to r_{\sigma'\sigma}(X')$ carry the same information as $\rho_{\sigma'\sigma}$. When $\mathcal S(\sigma)=\mathcal S(\sigma')$, these maps are called **transport maps**.
:::

::: {.lemma name="Properties of restriction"}
Let $\sigma\subseteq\sigma'$ and $T>\mathcal S^+(\sigma')$, and put $\alpha=\sigma'\setminus\sigma$.

1. $\rho_{\sigma'\sigma}$ is a well-defined, injective map of posets, whose image is
   $$
   F_\sigma(T)_{>\alpha}=\{\eta\in F_\sigma(T)\mid \alpha\subsetneq\eta\}.
   $$
2. $\rho_{\sigma\sigma}=\operatorname{id}$, and $\rho_{\sigma'\sigma}\circ\rho_{\sigma''\sigma'}=\rho_{\sigma''\sigma}$ for $\sigma\subseteq\sigma'\subseteq\sigma''$ with $T>\mathcal S^+(\sigma'')$.
3. For $x\in\operatorname{lk}_K(\sigma)$ with $\mathcal S^+(\sigma\cup x)<T$, the image of $r_{\sigma\cup x,\sigma}$ is the set of local incidences of $T$ at $\sigma$ that contain a simplex having $x$ as a face.
:::

**Proof.**
(1) Let $\tau\in F_{\sigma'}(T)$ and put $\eta=\alpha\cup\tau$. Then $\eta\cap\sigma=\varnothing$, $\sigma\cup\eta=\sigma'\cup\tau\in K$, and $\mathcal S^+(\sigma\cup\eta)=T$, so $\eta\in F_\sigma(T)$. The map preserves inclusion, and it is injective because $\tau=\eta\setminus\alpha$. Its image consists of the $\eta\in F_\sigma(T)$ containing $\alpha$; such $\eta$ differs from $\alpha$ because $\mathcal S^+(\sigma\cup\alpha)=\mathcal S^+(\sigma')<T$. Conversely every such $\eta$ is $\rho_{\sigma'\sigma}(\eta\setminus\alpha)$.

(2) $(\sigma\setminus\sigma)\cup\tau=\tau$, and $(\sigma'\setminus\sigma)\cup\bigl((\sigma''\setminus\sigma')\cup\tau\bigr)=(\sigma''\setminus\sigma)\cup\tau$.

(3) By (1) with $\sigma'=\sigma\cup x$, the image of $\rho_{\sigma\cup x,\sigma}$ is the set of simplices of $F_\sigma(T)$ strictly containing $x$, which are exactly the simplices of $F_\sigma(T)$ having $x$ as a face, since $x\notin F_\sigma(T)$. Passing to components gives the claim. $\square$

So the restriction identifies the fibre at $\sigma'$ with the part of the fibre at $\sigma$ lying above the tangential simplex $\alpha=\sigma'\setminus\sigma$, that is, the part seen when one looks from $\sigma$ in the direction of $\sigma'$.

::: {.definition name="Local transport property"}
A stratum $S$ has the **local transport property** if, for all $\sigma\subseteq\sigma'$ in $S$ and all strata $T>S$, the transport map
$$
\rho_{\sigma'\sigma}:F_{\sigma'}(T)\longrightarrow F_\sigma(T)
$$
induces an isomorphism $H_*(F_{\sigma'}(T);\mathbb Z)\to H_*(F_\sigma(T);\mathbb Z)$ on the integral homology of order complexes. Equivalently, $r_{\sigma'\sigma}$ is a bijection and each $\rho_{\sigma'\sigma}|_{X'}:X'\to r_{\sigma'\sigma}(X')$ is a homology isomorphism; that is, local incidences are transported together with their homology. Also equivalently, by the lemma, for every $\sigma\in S$ and every proper $\alpha$ in the tangential link $\operatorname{lk}^{\parallel}(\sigma)$, the inclusion $F_\sigma(T)_{>\alpha}\hookrightarrow F_\sigma(T)$ is a homology isomorphism. The stratification $\mathcal S$ has the local transport property if every stratum has it.

Two variants are used. $S$ has the **$\pi_0$-transport property** if every $r_{\sigma'\sigma}$ is a bijection, and the **homotopy transport property** if every $\rho_{\sigma'\sigma}$ is a homotopy equivalence. Thus
$$
\text{homotopy transport}\;\Rightarrow\;\text{local transport}\;\Rightarrow\;\pi_0\text{-transport},
$$
the first because homotopy equivalences induce isomorphisms in homology, the second because $H_0$ is free on the components. A simplicial complex with a combinatorial stratification with the $\pi_0$-transport property is called a **branch-stratified complex**: in the language of singularity theory, the local incidences $\Lambda_\sigma(T)$ are the local branches of $T$ at $\sigma$, and the condition says that the branches are carried bijectively along each stratum. With the local or the homotopy transport property it is called a homologically or homotopically stratified complex, respectively; see the section on conical structures.
:::

By functoriality and the two-out-of-three property of homology isomorphisms (respectively bijections, homotopy equivalences), it suffices to check the steps in which $\sigma'$ has exactly one more vertex than $\sigma$. At all three levels, every map $r_{\sigma'\sigma}$ between local incidences is a bijection. The incidence structure of the following sections, from the exit-path category to the abstract incidence category, uses only this bijection, that is, only the $\pi_0$-transport property. Homology is the level at which transport can be decided by linear algebra, and homotopy is needed only for the comparison with stratified topology.

::: {.example name="Homology does not see homotopy"}
Let $A$ be a finite $2$-complex that is acyclic but not contractible, for instance a spine of the Poincaré homology sphere with an open ball removed, and let $w$ be a vertex of $A$. Let $K=u*(A\cup\{v,vw\})$ be the cone with apex $u$ on $A$ with an extra edge $vw$ attached, and stratify it by $P=\{v\}$, $S=\{u,uv\}$ and $T$, all other proper simplices; then $P<S<T$ and $P<T$. The fibre $F_{uv}(T)=\{w\}$ is a point, while $F_u(T)$ is $A$ with the edge $vw$ attached at $w$, which is homotopy equivalent to $A$. The transport map $\rho_{uv,u}$ sends $w$ to $vw$; it is a homology isomorphism but not a homotopy equivalence. So $S$ has the local transport property but not the homotopy transport property.
:::


::: {.remark name="A combinatorial test"}
By Quillen's fiber lemma [Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, 1978, Prop. 1.6], $\rho_{\sigma'\sigma}$ is a homotopy equivalence if, for every $\eta\in F_\sigma(T)$, the subposet
$$
\{\tau\in F_{\sigma'}(T)\mid \eta\subseteq(\sigma'\setminus\sigma)\cup\tau\}
$$
is contractible, and by its homological version, $\rho_{\sigma'\sigma}$ is a homology isomorphism if these subposets are acyclic. Since $\operatorname{lk}_K(\sigma)$ is finite, this is a finite check, and at the level of homology it is a computation of finitely many homology groups.
:::

The condition concerns only strata strictly above $S$. For $T=S$ nothing is required: the tangential link $\operatorname{lk}^\parallel(\sigma)$, which contains $\varnothing$, is a cone and hence contractible at every simplex. The fibre over $S$ itself, the tangential link without $\varnothing$, records the directions inside $S$, and it depends on the dimension of the simplex rather than on the incidence structure: if $S$ is a subdivided line with an interior vertex $w$ between edges $e_1,e_2\in S$, then $e_1$ has no such piece while $w$ has two. Branching inside a stratum is allowed.

::: {.example name="A ball, and a ball with a pinched tunnel"}
Let $K$ triangulate a closed $3$-ball, with $S$ the boundary sphere and $B>S$ the interior. For a triangle $t$ of $S$, the fibre $F_t(B)$ is a single vertex. For a vertex $v$ of $S$, the link of $v$ is a disk whose boundary circle lies in $S$, and $F_v(B)$ is the open disk, which is contractible. Every transport map is an equivalence.

Now remove from the ball an open tunnel whose closure meets the boundary sphere in a single vertex $p$, and let $S$ consist of the outer sphere together with the wall of the tunnel. Near $p$, the interior of the solid meets a small sphere around $p$ in an annulus, so $F_p(B)\simeq S^1\times D^1\simeq S^1$. For a triangle $t\ni p$ of the outer sphere, $F_t(B)$ is still a single vertex. Both fibres are connected, so the local incidences match and the $\pi_0$-transport property holds, but $\rho_{tp}$ is not an isomorphism on $H_1$. Hence $S$ fails the local transport property, and $p$ must be a stratum of its own.
:::

::: {.example name="A segment ending inside a disk"}
Let $D$ be a triangulated disk and let $S=\{u,v,e\}$, with $e=uv$ an interior edge of $D$, be a stratum; all other simplices form a stratum $D'>S$. The fibre $F_e(D')$ consists of the two vertices opposite $e$, while $F_u(D')$ is a single arc of the circle $\operatorname{lk}_K(u)$. Already on components, $r_{eu}$ is not injective, so $S$ fails the local transport property. Geometrically, the disk is separated by the segment along $e$ but not at its endpoints; $u$ and $v$ must be strata of their own.
:::

In the example showing that the frontier condition does not pass to links, local transport fails along $va\subseteq vab$ in $T$: $F_{vab}(R)=\{c\}$ is a point, while $F_{va}(R)=\{c,bc,d\}$ has two components.

::: {.corollary name="Normal fibres up to homology"}
Suppose $S$ has the local transport property, let $\sigma\in S$, and let $\sigma_{\max}\supseteq\sigma$ be a maximal simplex of $S$. Then for every $T>S$,
$$
H_*(F_\sigma(T))\cong H_*(F_{\sigma_{\max}}(T)),
\qquad
\Lambda_\sigma(T)\cong\Lambda_{\sigma_{\max}}(T).
$$
Under the homotopy transport property, $F_\sigma(T)\simeq F_{\sigma_{\max}}(T)$. At $\sigma_{\max}$ the tangential link is $\{\varnothing\}$, so every simplex of $\operatorname{lk}_K(\sigma_{\max})$ carries a label strictly above $S$, and $F_{\sigma_{\max}}(T)$ is purely normal.
:::

**Proof.**
Apply the definition to $\sigma\subseteq\sigma_{\max}$. The tangential link of $\sigma_{\max}$ is $\{\varnothing\}$ because a proper $\tau$ with $\mathcal S(\sigma_{\max}\cup\tau)=S$ would give a simplex of $S$ strictly containing $\sigma_{\max}$. $\square$

Geometrically, under the homotopy transport property, the fibre at $\sigma$ is "normal fibre $\times$ tangential disk" up to homotopy, where the tangential disk is spanned by the directions of $\sigma_{\max}\setminus\sigma$. The normal fibres at two maximal simplices of $S$ are related through a zigzag of transport maps along a path in $S$, so they are homotopy equivalent. A genuine product decomposition, rather than one up to homotopy, would require $S$ to be a manifold near $\sigma$; we do not assume this.

::: {.theorem name="Local transport implies link-regularity"}
Suppose every transport map of $\mathcal S$ is surjective on components; in particular, suppose $\mathcal S$ has the local transport property. Then $\mathcal S$ is link-regular at every simplex: for every $\sigma\in K$, the link partition $\mathcal L_\sigma$ satisfies the frontier condition, and $(\operatorname{lk}_K(\sigma),\mathcal L_\sigma)$ is a combinatorial stratification whose frontier order is $\preceq$.
:::

**Proof.**
Let $X,Y\in\mathcal L_\sigma$ be pieces over strata $T$ and $R$, and suppose some $x_0\in X$ is a face of some $y_0\in Y$. We must show that every $x\in X$ is a face of some simplex of $Y$.

If $T=R$, then $x_0$ and $y_0$ are comparable simplices of one fibre, so $X=Y$ and there is nothing to prove. Otherwise $T=\mathcal S(\sigma\cup x_0)\leq \mathcal S(\sigma\cup y_0)=R$ gives $T<R$.

For $x\in X$, let $I(x)\subseteq\Lambda_\sigma(R)$ be the set of local incidences of $R$ at $\sigma$ that contain a simplex having $x$ as a face. By the lemma, $I(x)$ is the image of $r_{\sigma\cup x,\sigma}$.

Let $x\subseteq x'$ be simplices of $X$. Then $\sigma\cup x\subseteq\sigma\cup x'$ both lie in $T$, and $R>T$, so the transport map $t=r_{\sigma\cup x',\sigma\cup x}$ is defined and surjective. By functoriality,
$$
r_{\sigma\cup x',\sigma}=r_{\sigma\cup x,\sigma}\circ t,
$$
so the two restriction maps have the same image, and $I(x')=I(x)$.

Since $X$ is connected, it is path-connected, and consecutive simplices of a path are comparable. Hence $I$ is constant on $X$. As $Y\in I(x_0)$, we get $Y\in I(x)$ for every $x\in X$, which is the claim.

The link partition consists of connected pieces, so it is a combinatorial stratification of $\operatorname{lk}_K(\sigma)$. Its frontier order is generated by face relations between pieces, which is $\preceq$. $\square$

Taking $\sigma=\varnothing$: if every transport map is surjective on components, the partition $\pi_0\mathcal S$ into the components of the strata is a combinatorial stratification, so $\mathcal S^{c}=\pi_0\mathcal S$. This is why connectedness of strata is not part of the definition.

::: {.theorem name="Local transport is hereditary"}
If $\mathcal S$ has the local transport property, then for every $\sigma\in K$, the link stratification $(\operatorname{lk}_K(\sigma),\mathcal L_\sigma)$ has the local transport property. The same holds for the $\pi_0$-transport property and for the homotopy transport property.
:::

**Proof.**
By the previous theorem, $\mathcal L_\sigma$ is a combinatorial stratification. Let $X\in\mathcal L_\sigma$ lie over $T$, let $x\subseteq x'$ be simplices of $X$, and let $Y\in\mathcal L_\sigma$ with $Y\succ X$ lie over $R>T$.

By the proposition on hereditary labelled links, $\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(x)=\operatorname{lk}_K(\sigma\cup x)$, and a simplex $\eta$ of it has link label $Y$ exactly when $x\cup\eta$ lies in $Y$. Hence the fibre of $Y$ at $x$, computed in the link, is
$$
F^{\sigma}_x(Y)=\{\eta\in F_{\sigma\cup x}(R)\mid r_{\sigma\cup x,\sigma}[\eta]=Y\},
$$
a union of components of $F_{\sigma\cup x}(R)$. The same holds at $x'$. The transport map in the link along $x\subseteq x'$ is $\eta\mapsto(x'\setminus x)\cup\eta$, which is the transport map $\rho=\rho_{\sigma\cup x',\sigma\cup x}$ of $\mathcal S$, because $(\sigma\cup x')\setminus(\sigma\cup x)=x'\setminus x$.

By assumption, $\rho:F_{\sigma\cup x'}(R)\to F_{\sigma\cup x}(R)$ is a homology isomorphism, so it induces a bijection on components and, since homology is additive over components, a homology isomorphism between corresponding components. By functoriality, $r_{\sigma\cup x,\sigma}\circ\pi_0(\rho)=r_{\sigma\cup x',\sigma}$, so $\rho$ maps the components lying over $Y$ at $x'$ bijectively onto the components lying over $Y$ at $x$. Therefore its restriction $F^{\sigma}_{x'}(Y)\to F^{\sigma}_{x}(Y)$ is a homology isomorphism. The same argument applies verbatim to bijections on components and to homotopy equivalences, which are also determined component by component. $\square$

Consequently, the local theory applies recursively: the link of every simplex carries a combinatorial stratification with the local transport property, and so does the link of every simplex in that link. Transporting deeper incidences, such as an incidence between two strata as seen inside the vertex figure of $\sigma$, requires no condition beyond the fibre-wise one.

::: {.remark name="Transport along a stratum and monodromy"}
If $S$ has the local transport property, then any two simplices $\sigma,\sigma'$ in the same component of $S$ are joined by a path in $S$, and composing transport maps and their inverses along the path gives an isomorphism $H_*(F_\sigma(T))\cong H_*(F_{\sigma'}(T))$, and a bijection $\Lambda_\sigma(T)\cong\Lambda_{\sigma'}(T)$, for every $T>S$. The bijection may depend on the path: transporting around a loop in $S$ can permute the local incidences. This permutation is the monodromy of the incidence structure, which is kept as data rather than excluded. That the bijection depends only on the homotopy class of the path in $S$ is proved in the section on the exit-path category, where transport becomes a functor.
:::


## Conical structure

The transport properties control the fibres up to homology or homotopy. A conical structure asks for more: the link of a simplex should split, as a labelled complex, into the directions along the stratum and a normal part, up to subdivision. We use the standard notions of piecewise linear topology, applied to labelled complexes.

The conical structure is not used in the combinatorial theory: the exit-path category, monodromy and straightening in the next section need only the $\pi_0$-transport property. Its role is the bridge to topology. It makes the realization a conically stratified space (see the section on the geometric interpretation), the setting in which the combinatorial exit-path category can be compared with the topological one, and it is strictly stronger than local transport (see the example below).

Let $A$ be a finite complex whose proper simplices all carry one label $S$, and let $N$ be a finite labelled complex whose labels are strata strictly above $S$. The **join** $A*N$ has the simplices $\alpha\sqcup\beta$ with $\alpha\in A$, $\beta\in N$, labelled by the label of $\beta$ if $\beta\neq\varnothing$ and by $S$ if $\beta=\varnothing$. Here the vertex sets of $A$ and $N$ are taken disjoint, and $A=A*\{\varnothing\}$ and $N=\{\varnothing\}*N$ are subcomplexes. We write $g$ for the labelling of $N$ and $\ell$ for that of $A*N$.

::: {.lemma name="Join of labelled complexes"}
Let $A$, $N$ and $A*N$ be as above.

1. The labelling $\ell$ of $A*N$ is order-preserving.
2. For $\alpha\sqcup\beta\in A*N$, $\operatorname{lk}_{A*N}(\alpha\sqcup\beta)=\operatorname{lk}_A(\alpha)*\operatorname{lk}_N(\beta)$. If $\beta=\varnothing$, its labelled link is the join $\operatorname{lk}_A(\alpha)*N$ in the sense above. If $\beta\neq\varnothing$, its labelled link is $\rho\sqcup\rho'\mapsto g_\beta(\rho')$ for $\rho'\neq\varnothing$ and $g(\beta)$ for $\rho'=\varnothing$; it depends only on the labelled link of $\beta$ in $N$.
3. If $g$ is open, then $\ell$ is open. In that case the fibre partition of $\ell$ is a combinatorial stratification of $A*N$: the proper simplices of $A$ form the least stratum, labelled $S$, and the stratum labelled $T>S$ is $\{\alpha\sqcup\beta\mid\beta\in g^{-1}(T)\}$.
4. For a proper $\alpha\in A$, the tangential link of $\alpha$ in $A*N$ is $\operatorname{lk}_A(\alpha)$, and the part of $\operatorname{lk}_{A*N}(\alpha)$ above $S$ is $\{\rho\sqcup\beta\mid\beta\neq\varnothing\}$.
:::

**Proof.**
(1) If $\alpha\sqcup\beta\subseteq\alpha'\sqcup\beta'$, then $\beta\subseteq\beta'$. If $\beta=\varnothing$, the label $S$ is below every label. Otherwise $g(\beta)\leq g(\beta')$.

(2) A simplex $\rho\sqcup\rho'$ is disjoint from $\alpha\sqcup\beta$ with union in $A*N$ exactly when $\rho\in\operatorname{lk}_A(\alpha)$ and $\rho'\in\operatorname{lk}_N(\beta)$. Its label in the labelled link is $\ell\bigl((\alpha\cup\rho)\sqcup(\beta\cup\rho')\bigr)$, which is $S$ if $\beta\cup\rho'=\varnothing$ and $g(\beta\cup\rho')$ otherwise.

(3) Let $\alpha\sqcup\beta$ be proper and $q\geq\ell(\alpha\sqcup\beta)$ a label that occurs. If $q=S$, then $\ell(\alpha\sqcup\beta)=S$ and the simplex itself has label $q$. Otherwise $q=g(\beta')$ for some $\beta'$. If $\beta=\varnothing$, the coface $\alpha\sqcup\beta'$ has label $q$. If $\beta\neq\varnothing$, then $q\geq g(\beta)$, openness of $g$ gives $\beta''\supseteq\beta$ with $g(\beta'')=q$, and $\alpha\sqcup\beta''$ is a coface with label $q$. The proposition on stratifications as labellings applies, and the strata are the fibres of $\ell$.

(4) By (2) with $\beta=\varnothing$, a simplex $\rho\sqcup\rho'$ of the link has label $S$ exactly when $\rho'=\varnothing$, since all labels of $N$ lie strictly above $S$. $\square$

So in a join, the simplices of the tangential factor $A$ see the normal factor $N$ unchanged: by (2) and (4), the normal part of the link of $\alpha\in A$ is $\operatorname{lk}_A(\alpha)*N$ with its $N$-labels, and its fibre over $T$ is $\{\rho\sqcup\beta\mid g(\beta)=T\}=\operatorname{lk}_A(\alpha)*g^{-1}(T)$ with $\rho$ arbitrary.

A **subdivision** of a finite complex $L$ is a finite complex $L'$ with a homeomorphism $|L'|\to|L|$ that maps each simplex of $L'$ linearly into a simplex of $L$. The **carrier** of $\rho\in L'$ is the smallest simplex of $L$ containing the image of $\rho$. If $L$ is labelled, $L'$ is labelled by the labels of carriers; this labelling is order-preserving, because carriers are monotone. Two labelled complexes are **labelled PL isomorphic** if they have subdivisions that are isomorphic by a label-preserving simplicial isomorphism. By the theorem of Alexander and Newman, PL isomorphism is generated by stellar subdivisions and their inverses, so it is a combinatorial relation.

::: {.definition name="Conical structure"}
Let $\sigma\in K$ be proper and $S=\mathcal S(\sigma)$. A **conical structure** at $\sigma$ consists of a finite labelled complex $N_\sigma$ whose labels are strata strictly above $S$, called the **normal link** $\operatorname{lk}^{\perp}(\sigma)=N_\sigma$, together with a labelled PL isomorphism
$$
h_\sigma:\operatorname{lk}_K(\sigma)\;\cong\;\operatorname{lk}^{\parallel}(\sigma)*N_\sigma
$$
that is the identity on $\operatorname{lk}^{\parallel}(\sigma)$: the subdivisions of the two sides induce the same subdivision of $\operatorname{lk}^{\parallel}(\sigma)$, and the isomorphism restricts to the identity on it. Here $\operatorname{lk}_K(\sigma)$ is labelled by $\mathcal S_\sigma$, and $\operatorname{lk}^{\parallel}(\sigma)$ carries the label $S$, as it does in $\operatorname{lk}_K(\sigma)$ by the lemma on the tangential link. We say that $\mathcal S$ has **conical structures** if there is a conical structure at every proper simplex.
:::

At a maximal simplex of its stratum, $\operatorname{lk}^{\parallel}(\sigma)=\{\varnothing\}$, and $N_\sigma=\operatorname{lk}_K(\sigma)$ with $h_\sigma$ the identity is a conical structure; so the condition concerns only the non-maximal simplices of each stratum. If $S$ is a PL $d$-manifold near $\sigma$, then $\operatorname{lk}^{\parallel}(\sigma)$ is a PL sphere of dimension $d-\dim\sigma-1$, and the conical structure says that the link of $\sigma$ is a suspension-like join of this sphere with the normal link. In the ball example of the section on local transport, the link of a boundary vertex is a disk, its tangential link is the boundary circle, and the disk is PL isomorphic to the cone on that circle, that is, to the join with a single vertex labelled $B$. In the pinched example, the link of $p$ is an annulus labelled $B$ in its interior, whose two boundary circles (from the outer sphere and from the wall) form the tangential link. There is no conical structure at $p$: as in the example below, the open star of a boundary point forces $|N_p|$ to be a single point, and the join of two circles with a point is two disks glued at a point, not an annulus.

::: {.proposition name="Conical structure is hereditary"}
Let $\sigma\in K$ and let $\tau$ be a proper simplex of $\operatorname{lk}_K(\sigma)$. A conical structure of $\mathcal S$ at $\sigma\cup\tau$ is the same as a conical structure of the link stratification $\mathcal S_\sigma$ at $\tau$, with the same normal link. In particular, if $\mathcal S$ has conical structures, then so does $\mathcal S_\sigma$ for every $\sigma\in K$, and so does every iterated link stratification.
:::

**Proof.**
By the proposition on hereditary labelled links, $\operatorname{lk}_{\operatorname{lk}_K(\sigma)}(\tau)=\operatorname{lk}_K(\sigma\cup\tau)$, and the labelled link of $\tau$ in $\mathcal S_\sigma$ is $\mathcal S_{\sigma\cup\tau}$. Since $\mathcal S_\sigma$ is a combinatorial stratification of the link, the lemma on the tangential link applies to it: the tangential link of $\tau$ with respect to $\mathcal S_\sigma$ consists of $\varnothing$ and the proper $\rho$ with $\mathcal S_\sigma(\tau\cup\rho)=\mathcal S_\sigma(\tau)$, that is, $\mathcal S(\sigma\cup\tau\cup\rho)=\mathcal S(\sigma\cup\tau)$. By the same lemma for $\mathcal S$, this is $\operatorname{lk}^{\parallel}(\sigma\cup\tau)$, with the same label. So both definitions ask for a labelled PL isomorphism between the same labelled complexes, $\operatorname{lk}_K(\sigma\cup\tau)$ and $\operatorname{lk}^{\parallel}(\sigma\cup\tau)*N$, fixing the same subcomplex, with $N$ labelled by strata strictly above $\mathcal S(\sigma\cup\tau)$. For $\sigma=\varnothing$ the statement is trivial, and iterating gives the last claim. $\square$

The statement concerns the link stratification $\mathcal S_\sigma$, whose strata are the fibres of $\mathcal S_\sigma$, not the link partition $\mathcal L_\sigma$ into local incidences, whose labels are finer.

The conical structure determines the fibres up to homotopy (see the proposition on normal links and fibres in the next section): the part of $N_\sigma$ over $T$ is homotopy equivalent to $F_\sigma(T)$. The converse fails, so the local transport property does not imply conical structures.

::: {.example name="Local transport does not give a conical structure"}
Let $K$ triangulate the closed half-plane $H=\mathbb R\times[0,\infty)$, with $S$ the boundary line and $T$ the open half-plane, so that $T>S$. Choose a vertex $v$ on the line, a triangle $vqy$ of $T$ with $q,y$ in the open half-plane, and attach a solid tetrahedron $vqyz$ along this triangle, with a new vertex $z$; all simplices of the tetrahedron not in $H$ are put into $T$. This is a combinatorial stratification.

The homotopy transport property holds, and hence the local transport property. Away from $v$ nothing changed. At $v$, the fibre $F_v(T)$ is the arc of the link of $v$ in $H$ with its endpoints removed, together with the triangle $qyz$ attached along the edge $qy$; it is contractible. For an edge $e=vx$ of $S$, $F_e(T)$ is a single vertex, and the transport map $F_e(T)\to F_v(T)$ is a map from a point to a contractible poset, hence a homotopy equivalence.

But there is no conical structure at $v$. Here $\operatorname{lk}^{\parallel}(v)=\{x,x'\}$ consists of the two neighbours of $v$ on the line. Suppose $\operatorname{lk}_K(v)\cong\{x,x'\}*N$ by a labelled PL isomorphism fixing $x$. In $|\operatorname{lk}_K(v)|$, the open star of $x$ is a half-open arc, while in the join it is the open cone $C^\circ(|N|)$. Hence $|N|\times(0,1)$ is homeomorphic to an open interval, so $|N|$ is a single point and the join is an arc. But $|\operatorname{lk}_K(v)|$ contains the triangle $qyz$, and a polyhedron containing a $2$-simplex is not homeomorphic to an arc. The fin $qyz$ is seen from $v$ but from no edge of $S$.
:::

The homotopy transport property is the homotopy version of a conical structure, and the local transport property its homology version. In a join, the tangential factor carries no homotopy information: the fibre of $T$ in $\operatorname{lk}^{\parallel}(\sigma)*N_\sigma$ at the cone point is the poset of simplices $\rho\sqcup\beta$ with $\rho\in\operatorname{lk}^{\parallel}(\sigma)$, including $\rho=\varnothing$, and $\beta\in N_\sigma^{-1}(T)$, that is, the product $\operatorname{lk}^{\parallel}(\sigma)\times N_\sigma^{-1}(T)$. The first factor has the least element $\varnothing$, so the fibre is homotopy equivalent to $N_\sigma^{-1}(T)$. Read up to homotopy, a conical structure therefore only says that each fibre looks like a normal fibre, compatibly along the stratum.

::: {.definition name="Homotopy conical structure"}
A **homotopy conical structure** along a stratum $S$ consists of spaces $N_\sigma(T)$, the **normal fibres**, for $\sigma\in S$ and $T>S$, together with homotopy equivalences
$$
h_\sigma:N_\sigma(T)\longrightarrow|F_\sigma(T)|,
\qquad
n_{\sigma'\sigma}:N_{\sigma'}(T)\longrightarrow N_\sigma(T)\quad(\sigma\subseteq\sigma'\text{ in }S),
$$
such that $|\rho_{\sigma'\sigma}|\circ h_{\sigma'}\simeq h_\sigma\circ n_{\sigma'\sigma}$ for all $\sigma\subseteq\sigma'$ in $S$ and all $T>S$.
:::

::: {.proposition name="Local transport is a homotopy conical structure"}
A stratum $S$ has the homotopy transport property if and only if it admits a homotopy conical structure. Replacing homotopy equivalences by homology isomorphisms throughout, $S$ has the local transport property if and only if it admits a homology conical structure.
:::

**Proof.**
If $S$ has a homotopy conical structure, then in each square $|\rho_{\sigma'\sigma}|\circ h_{\sigma'}\simeq h_\sigma\circ n_{\sigma'\sigma}$ the maps $h_{\sigma'}$, $h_\sigma$ and $n_{\sigma'\sigma}$ are homotopy equivalences, so $\rho_{\sigma'\sigma}$ is one by the two-out-of-three property. Conversely, under the homotopy transport property, $N_\sigma(T)=|F_\sigma(T)|$ with $h_\sigma=\operatorname{id}$ and $n_{\sigma'\sigma}=|\rho_{\sigma'\sigma}|$ is a homotopy conical structure. The same argument works for homology, as two-out-of-three holds for homology isomorphisms. $\square$

A simplicial complex with a combinatorial stratification whose strata all admit homotopy conical structures, that is, which has the homotopy transport property, is called a **homotopically stratified complex**; with the local transport property it is a **homologically stratified complex**. The name follows Quinn's homotopically stratified sets [Quinn, *Homotopically stratified sets*, J. Amer. Math. Soc. 1 (1988)], its topological counterpart, in which the holink of a stratum, the space of paths leaving it immediately, is required to be a fibration over the stratum: the fibres $F_\sigma(T)$ play the role of the holink, and the homotopy transport property that of the fibration condition. As for Whitney, topologically and conically stratified spaces, the adjective refers to the condition on how strata fit together, that is, to the links, and not to the strata themselves, which may be arbitrary; manifold strata are an additional hypothesis, as in Quinn's manifold homotopically stratified sets. Homotopically stratified complexes sit below conical structures, as Quinn's sets sit below the conically stratified spaces of Lurie.

The compatibility is essential. Asking only that each $F_\sigma(T)$ be homotopy equivalent to a fixed space does not give the homotopy transport property, since $\rho_{\sigma'\sigma}$ may fail to be a homotopy equivalence between spaces of the same homotopy type. Nor can the normal fibres be taken constant with $n_{\sigma'\sigma}=\operatorname{id}$ in general: the maps $n_{\sigma'\sigma}$ carry the monodromy, and a constant choice would make it trivial, as for the core of the Möbius band in the section on the exit-path category. A conical structure at every simplex of $S$ provides normal links $N_\sigma$ with $|N_\sigma^{-1}(T)|\simeq|F_\sigma(T)|$, by the proposition on normal links and fibres in the next section; to obtain a homotopy conical structure one must still make these equivalences compatible with restriction, which is the open step in deducing the homotopy transport property from conical structures.

<!-- rewrite3 TODO: (1) prove that conical structures imply the local transport property, combinatorially (compare N_sigma and N_sigma' for sigma in sigma' via the restriction maps); (2) look for a criterion for conical structures in terms of the restriction maps, e.g. collapsible inclusions. -->

## Geometric interpretation

We now return to the realization. For $\sigma\in K$, the **open star** of $\sigma$ is
$$
\operatorname{st}^\circ(\sigma)=|U_\sigma|^\circ=\bigcup_{\tau\supseteq\sigma}\operatorname{int}\tau,
$$
the smallest open neighborhood $U_\sigma$ realized in $|K|$. For a space $L$, let $C^\circ(L)=L\times[0,1)/L\times\{0\}$ be the open cone, with cone point $*$.

### The open star as a cone

::: {.proposition name="The open star of a simplex"}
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

::: {.corollary name="The open star of a maximal simplex"}
Let $\sigma\in S$. Then $S\cap\operatorname{st}^\circ(\sigma)=\operatorname{int}\sigma$ if and only if $\operatorname{lk}^{\parallel}(\sigma)=\{\varnothing\}$, that is, if and only if $\sigma$ is a maximal simplex of $S$. In that case every label on $\operatorname{lk}_K(\sigma)$ lies strictly above $S$.
:::

**Proof.**
By the proposition, $S\cap\operatorname{st}^\circ(\sigma)$ is the union of $\operatorname{int}\sigma$ and the open simplices $\operatorname{int}(\sigma\cup\tau)$ with $\tau\in \operatorname{lk}^{\parallel}(\sigma)$ proper, and such a $\tau$ is the same as a simplex $\sigma\cup\tau\in S$ strictly containing $\sigma$. $\square$

For example, if $v$ is a vertex in the interior of a disk stratum $S$, the proposition gives $\{v\}\times C^\circ(\text{circle})$ with the whole circle labelled $S$; the stratum fills the cone rather than only its vertex.

### Conical structure at a simplex

The combinatorial conical structure of the previous section realizes to a product decomposition of the open star, which puts all directions along the stratum into the first factor and only directions into strictly higher strata into the cone. We first record that cones turn joins into products.

::: {.lemma name="Cone on a join"}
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

::: {.proposition name="Realization of a conical structure"}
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

By the proposition on the open star, $\phi_\sigma:\operatorname{st}^\circ(\sigma)\cong\operatorname{int}\sigma\times C^\circ(|\operatorname{lk}_K(\sigma)|)$, and the stratum of $(x',[y,t])$ is $S$ if $t=0$ and the label of $y$ if $t>0$. Applying $C^\circ(|h_\sigma|)$ in the second factor and then the lemma with $A=|\operatorname{lk}^{\parallel}(\sigma)|$, $B=|N_\sigma|$, we obtain
$$
\operatorname{st}^\circ(\sigma)\;\cong\;\operatorname{int}\sigma\times C^\circ(A)\times C^\circ(B).
$$
A point $(x',[a,u],[b,v])$ with $v>0$ comes from a join point with $s>0$, and its stratum is the label of $b$, strictly above $S$. A point with $v=0$ comes from $s=0$ or from the cone point, and its stratum is $S$. Hence the points of $S$ are exactly those with $v=0$, which form $\operatorname{int}\sigma\times C^\circ(A)\times\{*\}$, and this set corresponds to $Z_\sigma$ under $\phi_\sigma$, because $|h_\sigma|$ is the identity on $A$. $\square$

If $S$ is a PL $d$-manifold near $\sigma$, then $|\operatorname{lk}^{\parallel}(\sigma)|$ is a sphere of dimension $d-\dim\sigma-1$, and since $C^\circ(S^{k-1})\cong\mathbb R^k$,
$$
\operatorname{st}^\circ(\sigma)\;\cong\;\mathbb R^{d}\times C^\circ(|N_\sigma|),
$$
the classical chart of a conically stratified space. In general $Z_\sigma$ need not be a ball, since branching strata are allowed.

::: {.proposition name="Normal links and fibres"}
If there is a conical structure at $\sigma$, then for every $T>S$, the union of the open simplices of $N_\sigma$ labelled $T$ is homotopy equivalent to the fibre $F_\sigma(T)$.
:::

**Proof.**
Under $|h_\sigma|$, the points of $|\operatorname{lk}_K(\sigma)|$ with label $T$ are the points $(1-s)a+s\,y$ of the join with $s>0$ and $y$ in the part $L_T$ of $|N_\sigma|$ labelled $T$. This set is $|\operatorname{lk}^{\parallel}(\sigma)|*L_T$ minus $|\operatorname{lk}^{\parallel}(\sigma)|$, which deformation retracts onto $L_T$ by pushing $s$ to $1$. On the other hand, the points of $|\operatorname{lk}_K(\sigma)|$ with label $T$ form the union of the open simplices of $F_\sigma(T)$, which deformation retracts onto the order complex of $F_\sigma(T)$, as in the theorem on combinatorial and topological path classes. $\square$

<!-- rewrite3 TODO: the second deformation retraction (union of open simplices of a locally closed fibre onto its order complex) shares the TODO of Section 2. -->

Combined with the corollary on normal fibres, this says that under the homotopy transport property and conical structures, the normal link at every simplex of $S$ has, stratum by stratum, the homotopy type of the normal fibres $F_{\sigma_{\max}}(T)$ at a maximal simplex.

::: {.definition name="Conically stratified space"}
A space $X$ partitioned into strata indexed by a poset is **conically stratified** if for every stratum $S$ and every $x\in S$ there are an open neighborhood $U$ of $x$, a space $Z$, a space $Y$ stratified by strata strictly above $S$, and a stratum-preserving homeomorphism
$$
Z\times C^\circ(Y)\xrightarrow{\;\cong\;}U
$$
carrying $Z\times\{*\}$ onto $U\cap S$ [Lurie, *Higher Algebra*, App. A.5]. In the classical definition, $Z=\mathbb R^d$, which forces $S$ to be a $d$-manifold near $x$.
:::

::: {.theorem name="Conical structures give a conically stratified realization"}
If $\mathcal S$ has conical structures, then the partition $\{|S|^\circ\}_{S\in\mathcal S}$ of $|K|$ is conically stratified, and for every proper $\sigma$ and every $x\in\operatorname{int}\sigma$ the whole open star $\operatorname{st}^\circ(\sigma)\cong Z_\sigma\times C^\circ(|N_\sigma|)$ is a conical chart at $x$.
:::

**Proof.**
First, the strata form a stratification in the topological sense: for an up-set $\mathcal U\subseteq\mathcal S$, the union of the $|S|^\circ$ with $S\in\mathcal U$ is open in $|K|$. Indeed, its complement is $|D|^\circ$ with $D=\bigcup_{S\notin\mathcal U}S$, and $\overline D\setminus\{\varnothing\}=D$, because the closure of a stratum consists of strata below it, which are not in $\mathcal U$. By the proposition on closure and connectedness in the realization, $|D|^\circ=|\overline D|^\circ$ is closed. Every $x\in|K|$ lies in $\operatorname{int}\sigma$ for exactly one proper $\sigma$, and the proposition on the realization of a conical structure gives the chart, with $Z=Z_\sigma$, $Y=|N_\sigma|$ and $U=\operatorname{st}^\circ(\sigma)$. $\square$

Without conical structures the realization need not be conically stratified. In the example of the previous section, a chart $Z\times C^\circ(Y)$ at $v$ would contain an interior point of the tetrahedron, which has a neighbourhood homeomorphic to $\mathbb R^3$; by the product structure, so would points $(z,y_0,t)$ converging to points $z\neq v$ of the line, where the space is a half-plane. This contradicts invariance of domain.

### Conical structure as a cone bundle

A conical chart $U\cong Z\times C^\circ(Y)$ is a **local trivialization**: near $x$, a neighborhood of the stratum is a product of a piece of the stratum with one fixed normal cone. The factor $Z$ (or $\mathbb R^d$) is a chart of the base $S$, and $C^\circ(Y)$ is the fibre. When the charts along $S$ are glued, a neighborhood of $S$ becomes a bundle over $S$ with fibre a cone, whose structure group consists of stratum-preserving homeomorphisms of the link acting radially.

- If $S$ is a submanifold and the link is a sphere $S^{k-1}$, this is a tubular neighborhood of $S$, that is, the normal bundle, with fibre $C^\circ(S^{k-1})\cong\mathbb R^k$. Vector bundles are therefore the special case of cone bundles whose fibre is a Euclidean space.
- For Whitney stratified spaces, Thom–Mather theory provides such tubular neighborhoods for every stratum, as locally trivial bundles of cones over the link [Mather, *Notes on topological stability*].
- Transport along $S$ is parallel transport in this bundle. A loop in $S$ acts on the link, and its action on the components of the strata of the link is the monodromy that permutes local incidences.

The combinatorial theory produces the homotopy shadow of this bundle rather than the bundle itself. The normal fibre $F_{\sigma_{\max}}(T)$ at a maximal simplex plays the role of the typical fibre over $T$. The homotopy transport property says that the fibres $F_\sigma(T)$ along $S$ agree up to homotopy, and the corollary on normal fibres identifies each of them with the typical fibre: the stratification is a bundle of normal fibres up to homotopy, that is, a fibration. This is the combinatorial counterpart of Quinn's homotopically stratified sets, in which the defining condition is that the holink of a stratum, the space of paths leaving it immediately, is a fibration over the stratum [Quinn, *Homotopically stratified sets*, J. Amer. Math. Soc. 1 (1988)]. A genuine local trivialization would require more than homotopy information; the incidence structure uses only the homotopy shadow.


# Exit-Path Category

The local incidences, their transport along a stratum and the monodromy were constructed separately in the previous section. In this section they are assembled into one category. Its objects are proper simplices, its morphisms are exit paths up to homotopy through exit paths, and it is the localization of the face poset at the inclusions inside a stratum. Local incidences become morphisms, transport becomes composition with isomorphisms, and monodromy becomes an action of automorphisms. Throughout, $P=K\setminus\{\varnothing\}$ denotes the poset of proper simplices.

## Exit paths and the localization

::: {.lemma name="Exit paths descend only inside strata"}
A path $p=(\sigma_0,\ldots,\sigma_n)$ is an exit path if and only if every descending step $\sigma_i\supsetneq\sigma_{i+1}$ satisfies $\mathcal S(\sigma_i)=\mathcal S(\sigma_{i+1})$.
:::

**Proof.**
By the monotonicity lemma, an ascending or stationary step $\sigma_i\subseteq\sigma_{i+1}$ always satisfies $\mathcal S(\sigma_i)\leq \mathcal S(\sigma_{i+1})$. A descending step $\sigma_i\supsetneq\sigma_{i+1}$ satisfies $\mathcal S(\sigma_{i+1})\leq \mathcal S(\sigma_i)$, so the exit condition $\mathcal S(\sigma_i)\leq \mathcal S(\sigma_{i+1})$ holds for it if and only if $\mathcal S(\sigma_i)=\mathcal S(\sigma_{i+1})$, by antisymmetry of the frontier order. $\square$

Thus an exit path is a zigzag that moves freely up the face poset, and moves down only within a single stratum. Equivalently, it is a path in which descents are confined to the subsets $S\in\mathcal S$.

::: {.definition name="Exit homotopy"}
Two exit paths with the same endpoints are **exit homotopic** if they are homotopic through exit paths, that is, by a sequence of elementary moves (stutter removal, face insertion, and their inverses) in which every intermediate path is an exit path. We write $\langle p\rangle$ for the exit-homotopy class of $p$.
:::

By the lemma, being an exit path is a condition on each step separately, so the concatenation of two exit paths is an exit path, and a move applied inside a factor of a concatenation is a move applied inside the concatenation.

::: {.definition name="Exit-path category"}
Let
$$
W=\{\sigma\subseteq\sigma'\text{ in }P\mid \mathcal S(\sigma)=\mathcal S(\sigma')\}
$$
be the inclusions inside strata. The **exit-path category** of $\mathcal S$ is the localization
$$
\operatorname{Ex}(\mathcal S)=P[W^{-1}]
$$
of the poset $P$, regarded as a category, at $W$ [Gabriel–Zisman, *Calculus of fractions and homotopy theory*, 1967]. We write $\operatorname{Ex}(\sigma,\tau)$ for its morphism sets.
:::

::: {.theorem name="Exit paths compute the localization"}
The proper simplices and the exit-homotopy classes of exit paths form a category $E$, with composition $\langle q\rangle\circ\langle p\rangle=\langle p*q\rangle$ and identities $\langle(\sigma)\rangle$. The functor $P\to E$ sending $\sigma\subseteq\tau$ to $\langle(\sigma,\tau)\rangle$ inverts $W$ and induces an isomorphism
$$
\operatorname{Ex}(\mathcal S)\;\cong\;E .
$$
:::

**Proof.**
Composition is well defined and associative by the remark before the definition, and $(\sigma)$ is a unit. For $\sigma\subseteq\sigma'$ in $W$, the path $(\sigma',\sigma)$ is an exit path, and
$$
(\sigma,\sigma',\sigma)\to(\sigma,\sigma)\to(\sigma),
\qquad
(\sigma',\sigma,\sigma')\to(\sigma',\sigma')\to(\sigma')
$$
are moves through exit paths (deleting the middle simplex is an inverse face insertion, as the three simplices form a chain). Hence $\langle(\sigma',\sigma)\rangle$ is inverse to $\langle(\sigma,\sigma')\rangle$, and $P\to E$ inverts $W$.

Let $F:P\to\mathcal C$ be a functor inverting $W$. For a step $(a,b)$ of an exit path put $\phi(a,b)=F(a\subseteq b)$ if $a\subseteq b$, and $\phi(a,b)=F(b\subseteq a)^{-1}$ if $b\subsetneq a$, which is defined because then $b\subseteq a$ lies in $W$. For an exit path $p=(\sigma_0,\ldots,\sigma_n)$ put $\tilde F(p)=\phi(\sigma_{n-1},\sigma_n)\circ\cdots\circ\phi(\sigma_0,\sigma_1)$. A stutter contributes $F(\operatorname{id})=\operatorname{id}$. A face insertion replaces a step $(\rho,\eta)$ by $(\rho,\tau,\eta)$, where $\{\rho,\tau,\eta\}$ is a chain and every descending step involved lies inside a stratum; the identity $\phi(\tau,\eta)\circ\phi(\rho,\tau)=\phi(\rho,\eta)$ follows in each of the six possible orderings of the chain from $F(a\subseteq c)=F(b\subseteq c)\circ F(a\subseteq b)$, for the three elements $a\subseteq b\subseteq c$ of the chain, by composing with the inverses of the inclusions traversed downward. Hence $\tilde F$ is constant on exit-homotopy classes and defines a functor $E\to\mathcal C$ extending $F$. It is unique, because every exit path is a concatenation of one-step paths, whose classes are images of arrows of $P$ or inverses of images of arrows of $W$. Thus $E$ has the universal property of $P[W^{-1}]$. $\square$

From now on we identify $\operatorname{Ex}(\mathcal S)$ with $E$.

::: {.proposition name="Basic properties of the exit-path category"}
1. If $\operatorname{Ex}(\sigma,\tau)\neq\varnothing$, then $\mathcal S(\sigma)\leq\mathcal S(\tau)$.
2. If $\sigma,\tau$ lie in one stratum $S$, then every exit path from $\sigma$ to $\tau$ lies in $S$, and
   $$
   \operatorname{Ex}(\sigma,\tau)=\Pi(S)(\sigma,\tau).
   $$
   In particular $\operatorname{Aut}(\sigma)=\operatorname{End}(\sigma)\cong\pi_1(S,\sigma):=\Pi(S)(\sigma,\sigma)$, the fundamental group of the component of $|\operatorname{sd}S|\simeq|S|^\circ$ containing the barycenter of $\sigma$.
3. $\operatorname{Ex}(\mathcal S)$ is an EI category: every endomorphism is an automorphism. If $\operatorname{Ex}(\sigma,\tau)$ and $\operatorname{Ex}(\tau,\sigma)$ are both nonempty, then $\sigma$ and $\tau$ lie in one stratum and every morphism between them is invertible.
4. For a down-set $D\subseteq\mathcal S$, let $P_D=\{\rho\in P\mid\mathcal S(\rho)\in D\}$. The full subcategory of $\operatorname{Ex}(\mathcal S)$ on $P_D$ is the localization $P_D[(W\cap P_D)^{-1}]$.
:::

**Proof.**
(1) The strata along an exit path are nondecreasing. (2) The strata along an exit path from $\sigma$ to $\tau$ are nondecreasing and begin and end at $S$, so they are all $S$ by antisymmetry. The same applies to every intermediate path of an exit homotopy, so exit homotopies between such paths are homotopies through paths in $S$. Conversely, every path in $S$ is an exit path, and every homotopy through paths in $S$ is an exit homotopy. The identification with the fundamental group is the theorem on combinatorial and topological path classes. (3) An endomorphism lies in $\Pi(S)(\sigma,\sigma)$ by (2), and $\Pi(S)$ is a groupoid. If morphisms exist in both directions, then $\mathcal S(\sigma)=\mathcal S(\tau)$ by (1) and antisymmetry, and (2) applies. (4) An exit path ending in $P_D$ has all its strata below a stratum of $D$, so it lies in $P_D$, and so does every intermediate path of an exit homotopy. Hence morphisms and exit homotopies between simplices of $P_D$ are those of the theorem applied to $P_D$. $\square$

So the exit-path category is acyclic apart from automorphisms, and its automorphism groups are the fundamental groups of the strata. The holes of the strata are therefore still present; they are removed in the incidence category.

## Local incidences as a functor

The local incidences of a fixed stratum $T$ form a contravariant functor on the simplices below $T$.

::: {.definition name="Incidence functor"}
Let $T\in\mathcal S$ and $P_{\leq T}=\{\rho\in P\mid\mathcal S(\rho)\leq T\}$. Define $\Lambda^T:P_{\leq T}^{\mathrm{op}}\to\mathbf{Set}$ by
$$
\Lambda^T(\rho)=
\begin{cases}
\Lambda_\rho(T), & \mathcal S(\rho)<T,\\
\{*\}, & \mathcal S(\rho)=T,
\end{cases}
$$
and, for $\rho\subseteq\rho'$ in $P_{\leq T}$, by the restriction map $r_{\rho'\rho}$ if $\mathcal S(\rho')<T$; by $*\mapsto[\rho'\setminus\rho]$, the local incidence containing $\rho'\setminus\rho$, if $\mathcal S(\rho)<T=\mathcal S(\rho')$; and by the identity if $\mathcal S(\rho)=T$.
:::

::: {.lemma name="The incidence functor is a functor"}
$\Lambda^T$ is well defined and functorial.
:::

**Proof.**
If $\mathcal S(\rho)<T=\mathcal S(\rho')$, then $\rho'\setminus\rho$ is nonempty and $\rho\cup(\rho'\setminus\rho)=\rho'\in T$, so $\rho'\setminus\rho\in F_\rho(T)$. Let $\rho\subseteq\rho'\subseteq\rho''$. If $\mathcal S(\rho'')<T$, functoriality is the property of restriction. If $\mathcal S(\rho')<T=\mathcal S(\rho'')$, then $r_{\rho'\rho}[\rho''\setminus\rho']=[(\rho'\setminus\rho)\cup(\rho''\setminus\rho')]=[\rho''\setminus\rho]$. If $\mathcal S(\rho)<T=\mathcal S(\rho')$, then $\rho'\setminus\rho\subseteq\rho''\setminus\rho$ are comparable simplices of $F_\rho(T)$, so they lie in the same local incidence. If $\mathcal S(\rho)=T$, all maps are identities. $\square$

::: {.theorem name="Transport factors through the exit-path category"}
Suppose $\mathcal S$ has the $\pi_0$-transport property, that is, every transport map is bijective on components; this holds in particular under the local and the homotopy transport property. Then for every $T\in\mathcal S$, $\Lambda^T$ inverts $W\cap P_{\leq T}$ and induces a functor
$$
\Lambda^T:\operatorname{Ex}(\mathcal S)_{\leq T}^{\mathrm{op}}\longrightarrow\mathbf{Set}
$$
on the full subcategory on $P_{\leq T}$. Consequently:

1. For $\sigma,\sigma'$ in a stratum $S<T$ and a path $\alpha$ in $S$ from $\sigma$ to $\sigma'$, the composite of transport maps and their inverses along $\alpha$ is the bijection $\Lambda^T\langle\alpha\rangle:\Lambda_{\sigma'}(T)\to\Lambda_\sigma(T)$. It depends only on the homotopy class of $\alpha$ in $\Pi(S)$.
2. The fundamental group $\pi_1(S,\sigma)=\operatorname{Aut}(\sigma)$ acts on $\Lambda_\sigma(T)$. This action is the **monodromy** of the local incidences of $T$ at $\sigma$.
3. Every morphism $f:\sigma\to\tau$ with $\mathcal S(\sigma)<T=\mathcal S(\tau)$ determines the local incidence
   $$
   \operatorname{inc}(f)=\Lambda^T(f)(*)\in\Lambda_\sigma(T)
   $$
   through which it enters $T$. It satisfies $\operatorname{inc}(g\circ f)=\operatorname{inc}(f)$ for every morphism $g$ between simplices of $T$, $\operatorname{inc}(f\circ h)=\Lambda^T(h)(\operatorname{inc}(f))$ for morphisms $h$ inside $\mathcal S(\sigma)$, and $\operatorname{inc}\langle(\sigma,\sigma\cup x)\rangle=[x]$.
:::

**Proof.**
For $\rho\subseteq\rho'$ in $W\cap P_{\leq T}$ with stratum below $T$, $\Lambda^T(\rho\subseteq\rho')=r_{\rho'\rho}$ is a transport map, hence bijective; for stratum $T$ it is the identity. By item 4 of the basic properties, the full subcategory of $\operatorname{Ex}(\mathcal S)$ on $P_{\leq T}$ is $P_{\leq T}[W^{-1}]$, and its opposite is the localization of $P_{\leq T}^{\mathrm{op}}$, so $\Lambda^T$ factors through it. Items 1 to 3 are functoriality, together with item 2 of the basic properties. $\square$

This settles the question left open in the remark on transport along a stratum: monodromy is a well-defined action of $\pi_1(S)$ on the local incidences. Only the bijectivity of transport on components is used here; the homology and homotopy parts of the transport properties are not needed for monodromy.

## Straightening

An exit path may wander through intermediate strata. Under transport it can be straightened into a single step out of its source stratum.

::: {.lemma name="Incidence moves"}
Let $\sigma$ be proper, $T>\mathcal S(\sigma)$, and let $x,y$ lie in one local incidence of $T$ at $\sigma$. Then there is a path $\delta$ in $T$ from $\sigma\cup x$ to $\sigma\cup y$, through cofaces of $\sigma$, with
$$
(\sigma,\sigma\cup x)*\delta\;\simeq\;(\sigma,\sigma\cup y)
$$
through exit paths.
:::

**Proof.**
Since the local incidence is connected, there is a path $x=x_0,\ldots,x_k=y$ in it. Put $\delta=(\sigma\cup x_0,\ldots,\sigma\cup x_k)$, a path in $T$. For each $j$, the simplices $\sigma\subseteq\sigma\cup x_{j-1},\sigma\cup x_j$ form a chain, so deleting $\sigma\cup x_{j-1}$ from $(\sigma,\sigma\cup x_{j-1},\sigma\cup x_j)$ is an inverse face insertion, and both paths are exit paths because a descending step between $\sigma\cup x_{j-1}$ and $\sigma\cup x_j$ stays inside $T$. Inductively, $(\sigma,\sigma\cup x_0,\ldots,\sigma\cup x_j)\simeq(\sigma,\sigma\cup x_j)$. $\square$

::: {.lemma name="Pushing a path into a higher stratum"}
Suppose every transport map of $\mathcal S$ is surjective on components. Let $\alpha=(\rho_0,\ldots,\rho_m)$ be a path in a stratum $R$, and let $\rho_m\subseteq\eta$ with $\eta\in T>R$. Then there are $\eta_0\in T$ with $\rho_0\subseteq\eta_0$ and a path $\gamma$ in $T$ from $\eta_0$ to $\eta$ such that
$$
\alpha*(\rho_m,\eta)\;\simeq\;(\rho_0,\eta_0)*\gamma
$$
through exit paths.
:::

**Proof.**
Induction on $m$; for $m=0$ take $\eta_0=\eta$ and $\gamma=(\eta)$. For $m>0$, the induction hypothesis applied to $(\rho_1,\ldots,\rho_m)$ gives $\eta_1\supseteq\rho_1$ in $T$ and $\gamma_1$ with $\alpha*(\rho_m,\eta)\simeq(\rho_0,\rho_1,\eta_1)*\gamma_1$.

If $\rho_0\subseteq\rho_1$, then $\rho_0\subseteq\rho_1\subseteq\eta_1$ is a chain, deleting $\rho_1$ is an exit move, and we take $\eta_0=\eta_1$, $\gamma=\gamma_1$.

If $\rho_0\supsetneq\rho_1$, the transport map $r_{\rho_0\rho_1}:\Lambda_{\rho_0}(T)\to\Lambda_{\rho_1}(T)$ is surjective, so there is $\eta_0\supseteq\rho_0$ in $T$ whose local incidence $[\eta_0\setminus\rho_0]$ is sent to $[\eta_1\setminus\rho_1]$; that is, $\eta_0\setminus\rho_1=(\rho_0\setminus\rho_1)\cup(\eta_0\setminus\rho_0)$ and $\eta_1\setminus\rho_1$ lie in one local incidence of $T$ at $\rho_1$. By the lemma on incidence moves there is a path $\delta$ in $T$ from $\eta_0$ to $\eta_1$ with $(\rho_1,\eta_0)*\delta\simeq(\rho_1,\eta_1)$. Hence
$$
(\rho_0,\rho_1,\eta_1)\simeq(\rho_0,\rho_1,\eta_0)*\delta\simeq(\rho_0,\eta_0)*\delta,
$$
where the last move deletes $\rho_1$ from the chain $\rho_1\subseteq\rho_0\subseteq\eta_0$; the path $(\rho_0,\rho_1,\eta_0)$ is an exit path because its descent stays in $R$. Take $\gamma=\delta*\gamma_1$. A stationary step is removed as a stutter. $\square$

::: {.theorem name="Straightening"}
Suppose every transport map of $\mathcal S$ is surjective on components. Then every morphism $f:\sigma\to\tau$ of $\operatorname{Ex}(\mathcal S)$ with $\mathcal S(\sigma)<\mathcal S(\tau)=T$ has the form
$$
f=\bigl\langle(\sigma,\tau')*\beta\bigr\rangle,
\qquad
\sigma\subsetneq\tau'\in T,\quad\beta\text{ a path in }T\text{ from }\tau'\text{ to }\tau .
$$
That is, $f$ leaves its source in a single ascending step directly into $T$ and then moves inside $T$.
:::

**Proof.**
Let $p$ be an exit path representing $f$. Its strata form a chain $\mathcal S(\sigma)=R_0<R_1<\cdots<R_k=T$, and $p=\alpha_0*(a_1,b_1)*\alpha_1*\cdots*(a_k,b_k)*\alpha_k$ with $\alpha_i$ a path in $R_i$ and ascending steps $a_i\subsetneq b_i$, $a_i\in R_{i-1}$, $b_i\in R_i$. By the lemma, $\alpha_0*(a_1,b_1)\simeq(\sigma,c_1)*\gamma_1$ with $c_1\in R_1$ and $\gamma_1$ a path in $R_1$. Apply the lemma again to the path $\gamma_1*\alpha_1$ in $R_1$ followed by $(a_2,b_2)$: it becomes $(c_1,c_2)*\gamma_2$ with $c_2\in R_2$, and $(\sigma,c_1,c_2)\simeq(\sigma,c_2)$ since $\sigma\subseteq c_1\subseteq c_2$ is a chain. After $k$ steps, $p\simeq(\sigma,c_k)*\gamma_k*\alpha_k$ with $c_k\in T$; take $\tau'=c_k$ and $\beta=\gamma_k*\alpha_k$. $\square$

::: {.corollary name="Local incidences are morphisms modulo the target"}
Suppose every transport map of $\mathcal S$ is bijective on components. For $\sigma$ in a stratum $S<T$, let
$$
H_\sigma(T)=\Bigl(\coprod_{\tau\in T}\operatorname{Ex}(\sigma,\tau)\Bigr)\Big/\bigl(f\sim g\circ f\text{ for morphisms }g\text{ between simplices of }T\bigr).
$$
Then $\operatorname{inc}:H_\sigma(T)\to\Lambda_\sigma(T)$ is a bijection, with inverse $[x]\mapsto\langle(\sigma,\sigma\cup x)\rangle$.
:::

**Proof.**
$\operatorname{inc}$ is well defined on $H_\sigma(T)$ and $\operatorname{inc}\langle(\sigma,\sigma\cup x)\rangle=[x]$ by the theorem on transport, so it is surjective. By straightening, every class in $H_\sigma(T)$ contains a morphism $\langle(\sigma,\sigma\cup x)\rangle$, with $x=\tau'\setminus\sigma$. If two of them have $[x]=[y]$, the lemma on incidence moves gives $\langle(\sigma,\sigma\cup y)\rangle=\langle\delta\rangle\circ\langle(\sigma,\sigma\cup x)\rangle$ with $\delta$ a path in $T$, so they agree in $H_\sigma(T)$. $\square$

This is the categorical form of the proposition that chains realize local incidences: once the target is taken up to motion inside $T$, morphisms out of $\sigma$ into $T$ are exactly the local incidences. The morphism sets themselves are larger. For fixed $\tau\in T$, the group $\pi_1(T,\tau)$ acts on $\operatorname{Ex}(\sigma,\tau)$ by post-composition, transitively on each fibre of $\operatorname{inc}$: if $\operatorname{inc}(f)=\operatorname{inc}(f')$, straightening and the lemma on incidence moves give $f'=\langle\bar\beta*\delta*\beta'\rangle\circ f$ with a loop at $\tau$. Loops coming from a local incidence, of the form $\bar\beta*\delta*\beta$ with $\delta$ a loop through cofaces of $\sigma$ inside one local incidence, act trivially, by the lemma on incidence moves with $x=y$.

<!-- rewrite3 TODO: determine the stabilizer exactly (expected: the image of pi_1 of the local incidence, as for the homotopy link of a conically stratified space). -->

## Skeleton and the improper stratum

Assume the $\pi_0$-transport property. By the theorem that transport implies link-regularity, applied at $\sigma=\varnothing$, the components of the strata form a stratification $\mathcal S^{c}=\pi_0\mathcal S$; it has the same exit paths, since a path inside a stratum stays inside one component, and the same local incidences, since local incidences are already connected. We may therefore assume that the strata are connected.

Choose a base simplex $\sigma_S\in S$ for every stratum. Since $S$ is connected, every simplex of $S$ is joined to $\sigma_S$ by a path in $S$, which is an isomorphism in $\operatorname{Ex}(\mathcal S)$. Hence the full subcategory $\operatorname{Ex}_0(\mathcal S)$ on the base simplices is a skeleton of $\operatorname{Ex}(\mathcal S)$, up to the choice of base points. Its objects are the strata, and:

- $\operatorname{Aut}(S)=\pi_1(S,\sigma_S)$, and $\operatorname{Hom}(S,T)\neq\varnothing$ if and only if $S\leq T$, by existence of exit paths;
- for $S<T$, the orbit set $\operatorname{Hom}(S,T)/\operatorname{Aut}(T)$ is $H_{\sigma_S}(T)\cong\Lambda_{\sigma_S}(T)$, the local incidences of $T$ along $S$;
- $\operatorname{Aut}(S)$ acts on $\operatorname{Hom}(S,T)/\operatorname{Aut}(T)$ by pre-composition, and under the bijection with $\Lambda_{\sigma_S}(T)$ this is the monodromy action.

The improper stratum is added as an initial object: $\operatorname{Ex}^+(\mathcal S)$ is $\operatorname{Ex}(\mathcal S)$ with one more object $\varnothing$ and exactly one morphism $\varnothing\to\sigma$ for every proper $\sigma$. This matches $\Lambda_\varnothing(T)=\pi_0(T)$, a single point for connected $T$.

::: {.example name="Möbius band"}
Let $K$ triangulate a closed Möbius band $M$, with strata the core circle $C$, the boundary circle $B$, and the rest $T=M\setminus(C\cup B)$, an open annulus; then $C,B<T$, and $C$, $B$ are incomparable. At a vertex $v$ of $C$, the link is a circle in which the two neighbours of $v$ on $C$ cut off two arcs labelled $T$, so $\Lambda_v(T)$ has two elements, the two sides of the core; at an edge of $C$, the fibre consists of the two opposite vertices. All fibres are contractible, and the local transport property holds. Transporting the two sides once around $C$ exchanges them, because $M$ is not orientable. Hence in the skeleton, $\operatorname{Aut}(C)=\pi_1(C)\cong\mathbb Z$, $\operatorname{Hom}(C,T)/\operatorname{Aut}(T)$ has two elements, and the generator of $\operatorname{Aut}(C)$ swaps them. For the boundary, $\operatorname{Hom}(B,T)/\operatorname{Aut}(T)$ is a single element.

For comparison, consider the cylinder $S^1\times[-1,1]$ with core $C=S^1\times\{0\}$ and boundary circles $B_1=S^1\times\{-1\}$ and $B_2=S^1\times\{1\}$. Here the complement of $C\cup B_1\cup B_2$ has two components, so the two sides of the core lie in different strata. To make the comparison fair, perform a surgery away from $C$ and $B$: remove a small open disk from each side and glue in a tube joining the two circles so created. The resulting surface $M'$ is orientable, the strata are $C$, $B_1$, $B_2$ and the connected complement $T'$, with $C,B_1,B_2<T'$, and the links along $C$ are unchanged, so $\Lambda_v(T')$ still has two elements, the two sides of the core. Now transporting them around $C$ returns each side to itself, so $\operatorname{Aut}(C)$ acts trivially on the two-element set $\operatorname{Hom}(C,T')/\operatorname{Aut}(T')$. At each of $B_1$ and $B_2$ there is a single local incidence, as at $B$ in the Möbius band. Thus $C<T$ in $M$ and $C<T'$ in $M'$ have the same local incidences along $C$, and only the monodromy records that the two sides of the core are exchanged in the Möbius band.
:::


# Incidence Category

The exit-path category remembers every hole of every stratum: its automorphism groups are the fundamental groups of the strata. For the incidence structure we keep only the part of a loop that can be seen in the local incidences, that is, its monodromy. Throughout this section we assume the $\pi_0$-transport property, that is, $K$ is a branch-stratified complex, and that the strata are connected; by the section on the skeleton of the exit-path category, the second assumption can always be arranged by passing to $\mathcal S^{c}=\pi_0\mathcal S$.

## The incidence set of a simplex

::: {.definition name="Incidence set"}
For a proper simplex $\sigma$ with $S=\mathcal S(\sigma)$, the **incidence set** of $\sigma$ is
$$
\Phi(\sigma)=\coprod_{T\geq S}\Lambda^T(\sigma)=\{*_S\}\sqcup\coprod_{T>S}\Lambda_\sigma(T),
$$
the set of all local incidences of higher strata at $\sigma$, together with one point $*_S$ standing for $S$ itself. For a morphism $f:\sigma\to\tau$ of $\operatorname{Ex}(\mathcal S)$, define $\Phi(f):\Phi(\tau)\to\Phi(\sigma)$ on the summand of $T\geq\mathcal S(\tau)$ by $\Lambda^T(f)$.
:::

The map $\Phi(f)$ sends $*_{\mathcal S(\tau)}$ to $\operatorname{inc}(f)$, the local incidence through which $f$ enters $\mathcal S(\tau)$, or to $*_S$ if $\mathcal S(\tau)=S$, and it sends a local incidence at $\tau$ to the local incidence at $\sigma$ obtained by pulling it back along $f$.

::: {.lemma name="Incidence sets form a functor"}
$\Phi:\operatorname{Ex}(\mathcal S)^{\mathrm{op}}\to\mathbf{FinSet}$ is a functor into finite sets.
:::

**Proof.**
For $f:\sigma\to\tau$ and $T\geq\mathcal S(\tau)$, both $\sigma$ and $\tau$ lie in $P_{\leq T}$, so $\Lambda^T(f)$ is defined by the theorem that transport factors through the exit-path category, and $T\geq\mathcal S(\sigma)$, so its target is a summand of $\Phi(\sigma)$. Functoriality holds summand by summand, because each $\Lambda^T$ is a functor. The set $\Phi(\sigma)$ is finite, because $\operatorname{lk}_K(\sigma)$ is finite and so has finitely many labels and finitely many fibre components. $\square$

## The incidence category

::: {.definition name="Incidence category"}
Two morphisms $f,f':\sigma\to\tau$ of $\operatorname{Ex}(\mathcal S)$ are **incidence equivalent**, $f\approx f'$, if $\Phi(f)=\Phi(f')$. The **incidence category** is the quotient
$$
\mathcal I(\mathcal S)=\operatorname{Ex}(\mathcal S)/{\approx}.
$$
For a proper simplex $\sigma$ in $S$, the **monodromy group** of $S$ at $\sigma$ is the image
$$
\Gamma_\sigma=\operatorname{im}\bigl(\pi_1(S,\sigma)\longrightarrow\operatorname{Sym}\Phi(\sigma)\bigr),
$$
that is, $\Gamma_\sigma=\pi_1(S,\sigma)/K_\sigma$ with $K_\sigma$ the loops acting trivially on all local incidences at $\sigma$.
:::

Since $\approx$ is the kernel of a functor, it is a congruence: $f\approx f'$ implies $g\circ f\circ h\approx g\circ f'\circ h$. So $\mathcal I(\mathcal S)$ is a category with the same objects as $\operatorname{Ex}(\mathcal S)$, and $\Phi$ factors through it.

::: {.theorem name="Structure of the incidence category"}
1. $\operatorname{Hom}_{\mathcal I}(\sigma,\tau)\neq\varnothing$ if and only if $\mathcal S(\sigma)\leq\mathcal S(\tau)$.
2. $\mathcal I(\mathcal S)$ is an EI category, and morphisms in both directions exist only within one stratum, where all morphisms are invertible.
3. $\operatorname{Aut}_{\mathcal I}(\sigma)=\Gamma_\sigma$. It is a finite group, and for $\sigma,\sigma'$ in one stratum, $\Gamma_\sigma\cong\Gamma_{\sigma'}$ by conjugation with any path in the stratum.
4. For $S=\mathcal S(\sigma)<T=\mathcal S(\tau)$, the map $\operatorname{inc}$ induces a bijection
   $$
   \operatorname{Hom}_{\mathcal I}(\sigma,\tau)/\operatorname{Aut}_{\mathcal I}(\tau)\;\cong\;\Lambda_\sigma(T),
   $$
   and under it the action of $\operatorname{Aut}_{\mathcal I}(\sigma)=\Gamma_\sigma$ by pre-composition is the monodromy action.
:::

**Proof.**
(1) The quotient has the same nonempty Hom-sets as $\operatorname{Ex}(\mathcal S)$, and $\operatorname{Ex}(\sigma,\tau)\neq\varnothing$ if and only if $\mathcal S(\sigma)\leq\mathcal S(\tau)$: one direction is the basic properties of the exit-path category, the other the existence of exit paths together with paths inside the connected strata.

(2) Every morphism of $\mathcal I(\mathcal S)$ is the class of a morphism of $\operatorname{Ex}(\mathcal S)$, and images of isomorphisms are isomorphisms, so the statement follows from the basic properties of the exit-path category.

(3) $\operatorname{Aut}_{\operatorname{Ex}}(\sigma)=\pi_1(S,\sigma)$, and two loops $n,n'$ are identified exactly when $\Phi(n)=\Phi(n')$. Hence $\operatorname{Aut}_{\mathcal I}(\sigma)$ is the image of $\pi_1(S,\sigma)$ in the symmetric group of the finite set $\Phi(\sigma)$. A path $\alpha$ in $S$ from $\sigma$ to $\sigma'$ is an isomorphism, and conjugation by it identifies the two automorphism groups compatibly with $\Phi$.

(4) The map $\operatorname{inc}(f)=\Phi(f)(*_T)$ is defined on classes. It is surjective, since $\operatorname{inc}\langle(\sigma,\sigma\cup x)\rangle=[x]$, and it is invariant under post-composition with automorphisms of $\tau$, since these fix $*_T$. If $\operatorname{inc}(f)=\operatorname{inc}(f')$, then by the remark after the corollary on local incidences as morphisms, $f'=g\circ f$ in $\operatorname{Ex}(\mathcal S)$ for a loop $g$ at $\tau$, so the classes of $f$ and $f'$ lie in one $\operatorname{Aut}_{\mathcal I}(\tau)$-orbit. Finally, $\operatorname{inc}(f\circ n)=\Phi(n)(\operatorname{inc}(f))$ is the monodromy of $n$ applied to $\operatorname{inc}(f)$, by the theorem that transport factors through the exit-path category. $\square$

So, in a skeleton with one base simplex $\sigma_S$ for each stratum, the incidence category has the strata as objects, the finite monodromy groups $\Gamma_S=\Gamma_{\sigma_S}$ as automorphism groups, and, up to the automorphisms of the target, the local incidences $\Lambda_{\sigma_S}(T)$ as morphisms $S\to T$, permuted by $\Gamma_S$. The holes of a stratum survive only through their monodromy. As for the exit-path category, the improper stratum is added as an initial object, giving $\mathcal I^+(\mathcal S)$.

::: {.proposition name="When the incidence category is a poset"}
The following are equivalent:

1. every $\Lambda_\sigma(T)$ with $\mathcal S(\sigma)<T$ has exactly one element, that is, no stratum is locally separated anywhere;
2. a skeleton of $\mathcal I(\mathcal S)$ is the frontier poset $(\mathcal S,\leq)$.
:::

**Proof.**
If (1) holds, every $\Phi(\sigma)$ has one element in each summand, so $\Gamma_\sigma$ is trivial and, by the theorem, $\operatorname{Hom}_{\mathcal I}(\sigma_S,\sigma_T)$ has exactly one element when $S\leq T$ and none otherwise. Conversely, if the skeleton is a poset, all automorphism groups are trivial and the bijection of item (4) shows $\lvert\Lambda_{\sigma_S}(T)\rvert=1$; by transport the same holds at every simplex of $S$. $\square$

Local separation is thus exactly what the incidence category records beyond the frontier order, together with the monodromy that permutes the separated incidences.

## Composition and the link

Morphisms of the incidence category can be composed inside a single link, and composition is restriction.

::: {.lemma name="Composition is restriction"}
Let $x\in F_\sigma(T)$ and $y\in F_{\sigma\cup x}(R)$. Then
$$
\langle(\sigma\cup x,\sigma\cup x\cup y)\rangle\circ\langle(\sigma,\sigma\cup x)\rangle=\langle(\sigma,\sigma\cup x\cup y)\rangle,
$$
and the local incidence of the composite is $[x\cup y]=r_{\sigma\cup x,\sigma}[y]\in\Lambda_\sigma(R)$.
:::

**Proof.**
The simplex $\sigma\cup x$ can be deleted from the chain $\sigma\subseteq\sigma\cup x\subseteq\sigma\cup x\cup y$. The local incidence of $(\sigma,\sigma\cup x\cup y)$ is $[x\cup y]$, and $x\cup y=\rho_{\sigma\cup x,\sigma}(y)$. $\square$

::: {.theorem name="Incidences out of a simplex"}
Let $\sigma$ be proper with $S=\mathcal S(\sigma)$, and let $X\in\Lambda_\sigma(T)$ and $Y\in\Lambda_\sigma(R)$ with $T,R>S$. The following are equivalent:

1. for some, equivalently every, morphism $f$ out of $\sigma$ with $\operatorname{inc}(f)=X$, there is a morphism $g$ with $\operatorname{inc}(g\circ f)=Y$;
2. some simplex of $X$ is a face of some simplex of $Y$;
3. $X\preceq Y$ in the incidence order of the link partition.

Hence the local incidences at $\sigma$, ordered by "$X$ is followed by $Y$", form the poset $(\mathcal L_\sigma,\preceq)$ restricted to the pieces over strata above $S$: the incidences out of $\sigma$ in the incidence category are the incidence structure of the link of $\sigma$.
:::

**Proof.**
Two morphisms with the same local incidence into $T$ differ by an automorphism of their target, by the theorem on the structure of the incidence category, so "some" and "every" agree in (1).

(2) $\Rightarrow$ (1): if $x\in X$ is a face of $y\in Y$, put $f=\langle(\sigma,\sigma\cup x)\rangle$ and $g=\langle(\sigma\cup x,\sigma\cup y)\rangle$; by the lemma, $\operatorname{inc}(g\circ f)=[y]=Y$.

(1) $\Rightarrow$ (2): if $T=R$, motion inside $T$ does not change the local incidence, so $Y=X$. Otherwise, by straightening, $f=\langle(\sigma,\sigma\cup x)*\gamma\rangle$ with $x\in X$ and $\gamma$ a path in $T$, and $g=\langle(\tau,\eta')*\beta\rangle$ with $\eta'\in R$ and $\beta$ a path in $R$. The lemma on pushing a path into a higher stratum, applied to $\gamma$ followed by $(\tau,\eta')$, gives $g\circ f=\langle(\sigma,\sigma\cup x,\eta'')*\beta'\rangle=\langle(\sigma,\eta'')*\beta'\rangle$ with $\sigma\cup x\subseteq\eta''\in R$. So $Y=[\eta''\setminus\sigma]$, and $x$ is a face of $\eta''\setminus\sigma\in Y$.

(2) $\Leftrightarrow$ (3): by the theorem that local transport implies link-regularity, $\mathcal L_\sigma$ satisfies the frontier condition, so the generating relation of $\preceq$ is already transitive and equals $\preceq$. $\square$

An abstract polytope is a bounded poset: the empty face lies below every face and the polytope itself lies above every face. We now bound the incidence category in the same way and read off its local pieces: coslices, slices and intervals.

## The bounded incidence category

::: {.definition name="Bounded incidence category"}
The **bounded incidence category** $\widehat{\mathcal I}(\mathcal S)$ is obtained from $\mathcal I(\mathcal S)$ by adjoining two objects, the improper stratum $\varnothing$ and the **universe** $\mathbb U$, with exactly one morphism $\varnothing\to x$ and exactly one morphism $x\to\mathbb U$ for every object $x$, including $\varnothing\to\mathbb U$, and no other morphisms into $\varnothing$ or out of $\mathbb U$. Correspondingly,
$$
\widehat{\mathcal S}=\mathcal S\sqcup\{\varnothing,\mathbb U\}=\mathcal S^+\sqcup\{\mathbb U\},
$$
ordered by the frontier order on $\mathcal S^+$ with $\mathbb U$ as greatest element.
:::

So $\varnothing$ is an initial object and $\mathbb U$ is a terminal object of $\widehat{\mathcal I}(\mathcal S)$, and $\mathcal I^+(\mathcal S)$ of the section on the incidence category is the full subcategory without $\mathbb U$. The initial object is already present in $K$ as the empty simplex. The terminal object can be realized in the same way, by a cone point.

::: {.definition name="Cone stratification"}
Let $u$ be a new vertex. The **cone** $CK=K*\{u\}$ consists of the simplices $\tau$ and $\tau\cup\{u\}$ for $\tau\in K$. The **cone stratification** is
$$
C\mathcal S=\mathcal S\sqcup\{\mathbb U\},\qquad \mathbb U=\{\tau\cup\{u\}\mid\tau\in K\}.
$$
:::

In the realization, $|CK|$ is the cone on $|K|$, and $|\mathbb U|^\circ=|CK|\setminus|K|$ is the open cone, a neighbourhood of the apex that touches every point of $|K|$. If $K$ is infinite, $CK$ is not locally finite at $u$; we therefore state the following for finite $K$, and use $\widehat{\mathcal I}(\mathcal S)$ as a formal construction otherwise.

::: {.proposition name="The universe is a cone point"}
Let $K$ be finite.

1. $C\mathcal S$ is a combinatorial stratification of $CK$ with connected strata; its frontier order is that of $\mathcal S$ with $\mathbb U$ added as greatest element.
2. $C\mathcal S$ has the $\pi_0$-, local or homotopy transport property if $\mathcal S$ does.
3. $\mathcal I(\mathcal S)$ is the full subcategory of $\mathcal I(C\mathcal S)$ on the proper simplices of $K$, with the same monodromy groups. For every proper $\sigma\in K$ and every $\eta\in\mathbb U$ there is exactly one morphism $\sigma\to\eta$ in $\mathcal I(C\mathcal S)$, and there is none from $\eta$ to $\sigma$.

Consequently, a skeleton of $\mathcal I^+(C\mathcal S)$ is a skeleton of $\widehat{\mathcal I}(\mathcal S)$, with the stratum $\mathbb U$ of the cone as the universe.
:::

**Proof.**
(1) Every simplex of $\mathbb U$ contains $u$, so $\mathbb U$ has the least element $\{u\}$ and is connected; its closure is all of $CK$, and the closure of a stratum $S\in\mathcal S$ is unchanged and does not meet $\mathbb U$. Hence the frontier condition holds, the strata of $\mathcal S$ keep their order, and $S<\mathbb U$ for all $S$.

(2) Let $\sigma\in K$ be proper. Its link in the cone is $\operatorname{lk}_{CK}(\sigma)=\operatorname{lk}_K(\sigma)*\{u\}$, and $C\mathcal S(\sigma\cup\tau)=\mathcal S(\sigma\cup\tau)$, $C\mathcal S(\sigma\cup\tau\cup\{u\})=\mathbb U$ for $\tau\in\operatorname{lk}_K(\sigma)$. So for $T\in\mathcal S$ the fibre of $T$ at $\sigma$ and the restriction maps are those of $\mathcal S$, and the fibre of $\mathbb U$,
$$
F_\sigma(\mathbb U)=\{\tau\cup\{u\}\mid\tau\in\operatorname{lk}_K(\sigma)\},
$$
has the least element $\{u\}$ and is contractible. Transport maps between contractible fibres are homotopy equivalences. For the stratum $\mathbb U$ there is nothing to check, since no stratum lies above it.

(3) The proper simplices of $K$ form the down-set of $C\mathcal S$ consisting of the strata of $\mathcal S$, so by the basic properties of the exit-path category, $\operatorname{Ex}(\mathcal S)$ is the full subcategory of $\operatorname{Ex}(C\mathcal S)$ on them. The incidence set of $\sigma$ in the cone is $\Phi(\sigma)\sqcup\Lambda_\sigma(\mathbb U)$, where $\Lambda_\sigma(\mathbb U)$ is a single point by (2), and every morphism acts on that point as the identity. So the incidence equivalence is the same, and $\mathcal I(\mathcal S)$ is a full subcategory with the same monodromy groups. The poset $\mathbb U$ has a least element, so $\pi_1(\mathbb U)$ is trivial and $\operatorname{Aut}(\eta)$ is trivial for $\eta\in\mathbb U$. By the structure theorem of the incidence category, $\operatorname{Hom}(\sigma,\eta)/\operatorname{Aut}(\eta)\cong\Lambda_\sigma(\mathbb U)$ is a point, hence so is $\operatorname{Hom}(\sigma,\eta)$; and $\operatorname{Hom}(\eta,\sigma)$ is empty, since $\mathbb U\not\leq\mathcal S(\sigma)$. $\square$

For instance, if $K$ triangulates the boundary sphere of a convex polytope $P$, then $|CK|\cong P$, and $\mathbb U$ is the interior of $P$: the universe is the polytope itself, its greatest face.

## Underlying posets

The incidence category is not a poset, but it has one in its shadow. Call a category **directed** if, whenever there are morphisms $x\to y$ and $y\to x$, every morphism between $x$ and $y$ is an isomorphism; in particular every endomorphism is an automorphism. By the structure theorem, $\mathcal I(\mathcal S)$ is directed, and so is $\widehat{\mathcal I}(\mathcal S)$.

::: {.definition name="Underlying poset"}
The **underlying poset** $\lfloor\mathcal C\rfloor$ of a directed category $\mathcal C$ is the set of isomorphism classes of objects, with $[x]\leq[y]$ if $\operatorname{Hom}(x,y)\neq\varnothing$.
:::

This is a partial order: reflexivity and transitivity come from identities and composition, and antisymmetry is directedness. It forgets how many morphisms there are, and which. For the bounded incidence category, the structure theorem gives at once:

::: {.proposition name="The underlying poset is the frontier order"}
$\lfloor\widehat{\mathcal I}(\mathcal S)\rfloor\cong\widehat{\mathcal S}$, the frontier poset of the strata with the improper stratum and the universe adjoined.
:::

**Proof.**
Two simplices of one stratum are isomorphic, since the stratum is connected and paths inside a stratum are invertible; simplices of different strata are not isomorphic, by the structure theorem. Morphisms between strata exist exactly when $S\leq T$, by the same theorem, and $\varnothing$ and $\mathbb U$ are least and greatest. $\square$

The extra information of $\widehat{\mathcal I}(\mathcal S)$ sits in the local pieces, which we now describe. In a poset these are the upper sets $\{y\geq x\}$, the lower sets $\{y\leq x\}$ and the intervals; in a category they become coslices, slices and categories of factorizations, which are again directed when $\mathcal C$ is.

## Coslices are links

::: {.definition name="Coslice"}
For an object $x$ of a category $\mathcal C$, the **coslice** $x/\mathcal C$ has as objects the morphisms $f:x\to y$, and as morphisms $f\to f'$ the morphisms $g$ of $\mathcal C$ with $g\circ f=f'$.
:::

If $\mathcal C=\widehat{\mathcal I}(\mathcal S)$ and $g:f\to f'$, $g':f'\to f$ are morphisms of the coslice, then the targets of $f$ and $f'$ lie in one stratum, $g$ is invertible in $\mathcal C$, and $g^{-1}$ is its inverse in the coslice. So the coslice is directed. Its underlying poset is the incidence structure of the link. For a proper simplex $\sigma$ with $S=\mathcal S(\sigma)$, write
$$
\operatorname{lk}_{>S}(\sigma)=\{\tau\in\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}\mid\mathcal S(\sigma\cup\tau)>S\}
$$
for the part of the link lying in strata above $S$; it is an up-set of the link, and its pieces in $\mathcal L_\sigma$ are the local incidences $\Lambda_\sigma(T)$, $T>S$.

::: {.theorem name="Coslices are links"}
Let $\sigma$ be a proper simplex with $S=\mathcal S(\sigma)$. Then
$$
\lfloor\sigma/\widehat{\mathcal I}(\mathcal S)\rfloor\;\cong\;\Phi(\sigma)\sqcup\{\mathbb U\},
$$
where $\Phi(\sigma)=\{*_S\}\sqcup\coprod_{T>S}\Lambda_\sigma(T)$ is ordered by the incidence order $\preceq$ of the link partition on the local incidences, $*_S$ is least and $\mathbb U$ is greatest. In other words, the underlying poset of the coslice is the poset of pieces of $\operatorname{lk}_{>S}(\sigma)$, with a least element for $\sigma$'s own stratum and a greatest element adjoined. For the improper stratum, $\varnothing/\widehat{\mathcal I}(\mathcal S)=\widehat{\mathcal I}(\mathcal S)$.
:::

**Proof.**
Send an object $f:\sigma\to\tau$ with $\tau$ proper to $\Phi(f)(*_{\mathcal S(\tau)})$, that is, to $\operatorname{inc}(f)$ if $\mathcal S(\tau)>S$ and to $*_S$ if $\mathcal S(\tau)=S$, and send $\sigma\to\mathbb U$ to $\mathbb U$.

Isomorphism classes. If $\mathcal S(\tau)=S$, then $f$ is invertible and $f:\operatorname{id}_\sigma\to f$ is an isomorphism of the coslice, so all such objects form the class of $\operatorname{id}_\sigma$. If $\mathcal S(\tau)=T>S$, then $f\cong f'$ in the coslice exactly when $f'=a\circ f$ for an isomorphism $a$, and by the structure theorem of the incidence category this happens exactly when $\operatorname{inc}(f)=\operatorname{inc}(f')$. Every local incidence occurs, as $\operatorname{inc}\langle(\sigma,\sigma\cup x)\rangle=[x]$. So the classes correspond to $\Phi(\sigma)\sqcup\{\mathbb U\}$.

Order. The class of $\operatorname{id}_\sigma$ is least and $\sigma\to\mathbb U$ is terminal in the coslice. For $f$ and $f'$ with $\operatorname{inc}(f)=X$ and $\operatorname{inc}(f')=Y$, there is a morphism $f\to f'$ if and only if $X\preceq Y$: if $g\circ f=f'$, this is the theorem on incidences out of a simplex; conversely, that theorem gives $g$ with $\operatorname{inc}(g\circ f)=Y$, so $f'=a\circ g\circ f$ for an isomorphism $a$, and $a\circ g:f\to f'$. $\square$

This is the counterpart of the co-face $F_n/F$ of a face $F$ of a polytope, which is the vertex figure when $F$ is a vertex. The coslice remembers more than its underlying poset: its automorphisms are the stabilizers of $\operatorname{Aut}(\tau)$ on morphisms out of $\sigma$.

::: {.corollary name="Connected links"}
The underlying poset of $\sigma/\widehat{\mathcal I}(\mathcal S)$ minus its least and greatest elements is connected if and only if $\operatorname{lk}_{>S}(\sigma)$ is nonempty and connected.
:::

**Proof.**
The pieces of $\operatorname{lk}_{>S}(\sigma)$ are connected, so it is connected if and only if the graph on its pieces, joining $X$ and $Y$ when some simplex of one is a face of some simplex of the other, is connected. By the theorem on incidences out of a simplex, $X$ and $Y$ are joined exactly when $X\preceq Y$ or $Y\preceq X$. $\square$

## Slices: a stratum seen from inside

::: {.definition name="Slice"}
For an object $y$ of a category $\mathcal C$, the **slice** $\mathcal C/y$ has as objects the morphisms $f:x\to y$, and as morphisms $f\to f'$ the morphisms $g$ of $\mathcal C$ with $f'\circ g=f$.
:::

As for coslices, the slices of $\widehat{\mathcal I}(\mathcal S)$ are directed. The slice over $\tau\in T$ is the closure of $T$ as seen from inside $T$: a boundary stratum appears once for each way in which $T$ approaches it, up to motion along the boundary stratum. Choose a base simplex $\sigma_S$ in every stratum.

::: {.proposition name="Slices"}
Let $\tau$ be a proper simplex in the stratum $T$. The elements of $\lfloor\widehat{\mathcal I}(\mathcal S)/\tau\rfloor$ are $\varnothing$, the class of $\operatorname{id}_\tau$, and, for every $S<T$, the orbit set
$$
\operatorname{Hom}_{\mathcal I}(\sigma_S,\tau)/\Gamma_{\sigma_S},
$$
where $\Gamma_{\sigma_S}=\operatorname{Aut}(\sigma_S)$ acts by pre-composition. The map $\operatorname{inc}$ induces a surjection of this orbit set onto the set $\Lambda_{\sigma_S}(T)/\Gamma_{\sigma_S}$ of monodromy orbits of local incidences, which is a bijection if $\Gamma_\tau$ is trivial.
:::

**Proof.**
Every object $f:x\to\tau$ with $x$ in $S$ is isomorphic in the slice to one with source $\sigma_S$, by pre-composing with a path from $\sigma_S$ to $x$. Two objects $f,f':\sigma_S\to\tau$ are isomorphic in the slice exactly when $f'=f\circ n$ for an automorphism $n$ of $\sigma_S$. For $S=T$ all objects are isomorphic to $\operatorname{id}_\tau$. The map $f\mapsto\operatorname{inc}(f)$ is surjective, by the structure theorem, and $\operatorname{inc}(f\circ n)$ is the monodromy of $n$ applied to $\operatorname{inc}(f)$, so it induces a surjection onto monodromy orbits. If $\operatorname{inc}(f')=\operatorname{inc}(f\circ n)$, then $f'=a\circ f\circ n$ with $a\in\operatorname{Aut}(\tau)=\Gamma_\tau$; if $\Gamma_\tau$ is trivial, $f'=f\circ n$. $\square$

This is the counterpart of the face $F/F_{-1}$ of a polytope, the poset of faces below $F$.

::: {.example name="A sphere with a meridian"}
Stratify a triangulated $2$-sphere by the two poles $N$ and $N'$, the open meridian arc $A$ joining them, and the open disk $D$ of the remaining points. All strata are contractible, so all monodromy groups are trivial. At a simplex of $A$ the disk $D$ approaches from two sides, so $\Lambda_a(D)$ has two elements; at a pole the link is a circle with one vertex in $A$, and $D$ approaches in one arc. Hence the slice over $D$ has underlying poset
$$
\varnothing<N,N'<A_1,A_2<D,
$$
with both copies $A_1,A_2$ of the arc above both poles: seen from inside, the disk is a digon bounded by two copies of the meridian. This is the face poset of a digon, which satisfies the diamond condition, while the frontier poset $\varnothing<N,N'<A<D$ does not.
:::

::: {.example name="Möbius band and the cylinder with a tube, seen from inside"}
In the Möbius band, $\Gamma_T$ is trivial and $\Gamma_C=\mathbb Z/2$ swaps the two sides of the core, so the slice over the open annulus $T$ contains the core once and the boundary once: seen from inside, $T$ is an annulus with two boundary circles, one of which double covers the core. In the cylinder with a tube, $\Gamma_C$ is trivial and the slice over $T'$ contains the core twice, once for each side.
:::

## Intervals

::: {.definition name="Interval"}
The **interval** of a morphism $\varphi:x\to y$ of a category $\mathcal C$ is its category of factorizations $\operatorname{Fact}(\varphi)$: objects are pairs $(g,h)$ with $h\circ g=\varphi$, and morphisms $(g,h)\to(g',h')$ are the morphisms $k$ with $k\circ g=g'$ and $h'\circ k=h$.
:::

Equivalently, $\operatorname{Fact}(\varphi)$ is the slice of the coslice $x/\mathcal C$ over its object $\varphi$; it is again directed in $\widehat{\mathcal I}(\mathcal S)$, with least element $(\operatorname{id},\varphi)$ and greatest element $(\varphi,\operatorname{id})$. In a poset it is the interval $[x,y]$; in a polytope it is the section $G/F$. Geometrically, its proper part describes the link of the source inside the closure of the incidence $\varphi$.

::: {.proposition name="Intervals"}
Let $\varphi:\sigma\to\tau$ be a morphism of $\widehat{\mathcal I}(\mathcal S)$.

1. If $\tau=\mathbb U$, that is, $\varphi$ is the morphism to the universe, then $\operatorname{Fact}(\varphi)\cong\sigma/\widehat{\mathcal I}(\mathcal S)$. If $\sigma=\varnothing$, then $\operatorname{Fact}(\varphi)\cong\widehat{\mathcal I}(\mathcal S)/\tau$.
2. If $\sigma$ is proper, then $(g,h)\mapsto[g]$ is an order-preserving surjection
   $$
   \lfloor\operatorname{Fact}(\varphi)\rfloor\longrightarrow\{X\in\lfloor\sigma/\widehat{\mathcal I}(\mathcal S)\rfloor\mid X\leq[\varphi]\}
   $$
   onto the down-set of $[\varphi]$ in the coslice.
:::

**Proof.**
(1) The morphisms into $\mathbb U$ and out of $\varnothing$ are unique, so a factorization is determined by its first, respectively second, component.

(2) A morphism $k:(g,h)\to(g',h')$ satisfies $k\circ g=g'$, so $[g]\leq[g']$, and $[g]\leq[\varphi]$ because $h\circ g=\varphi$. For surjectivity, let $X\leq[\varphi]$ and choose $g$ with $[g]=X$. By the theorem that coslices are links there is $h'$ with $[h'\circ g]=[\varphi]$, so $\varphi=a\circ h'\circ g$ for an isomorphism $a$, and $(g,a\circ h')$ is a factorization of $\varphi$ over $X$. $\square$

The surjection in (2) need not be injective: a factorization through $X$ also records which way the second leg enters $\tau$'s stratum. This is where the category keeps more than the posets of its links.

## Regular cell complexes

The polytopes themselves, and more generally regular CW complexes, are exactly the case in which nothing beyond the poset is left.

::: {.proposition name="Regular cell complexes"}
Let $K$ be a finite simplicial complex in which a family of subcomplexes, the closed cells, is given such that every closed cell is a PL ball whose boundary sphere is a union of closed cells, and let $\mathcal S$ be the partition into the open cells. Then $\mathcal S$ has the homotopy transport property, every $\Lambda_\sigma(T)$ with $\mathcal S(\sigma)<T$ is a point, and all monodromy groups are trivial. Hence $\widehat{\mathcal I}(\mathcal S)$ is equivalent to the bounded face poset $\widehat{\mathcal S}$ of the regular CW complex. In particular, if $K$ triangulates the boundary of a convex polytope $P$ with every face a subcomplex, then $\widehat{\mathcal I}(\mathcal S)$ is equivalent to the face lattice of $P$.
:::

**Proof.**
The closure of an open cell $T$ is the closed cell $\overline T$, by hypothesis, so the frontier condition holds. Let $\sigma$ be a proper simplex in an open cell $S<T$, so that $\sigma\subseteq\partial\overline T$. The link of $\sigma$ in the PL ball $\overline T$ is a PL ball $B$ whose boundary is the link of $\sigma$ in $\partial\overline T$, and the fibre $F_\sigma(T)$ is the poset of simplices of $B$ not in $\partial B$. The order complex of this poset is a deformation retract of $|B|\setminus|\partial B|$, an open ball, so every fibre is contractible. Transport maps between contractible fibres are homotopy equivalences, every $\Lambda_\sigma(T)$ is a point, and the open cells are open balls, so the monodromy groups are trivial. By the proposition on when the incidence category is a poset, a skeleton of $\mathcal I(\mathcal S)$ is the frontier poset, which for a regular CW complex is the face poset. For the polytope, $\mathbb U$ is $P$ itself, by the proposition on the universe as a cone point. $\square$

So the bounded incidence category generalizes the face lattice of a polytope, or the CW poset of a regular CW complex [Björner, *Posets, regular CW complexes and Bruhat order*, 1984], to stratifications in which strata may be incident in several locally different ways, including to themselves, and may carry monodromy.

When the monodromy groups are trivial, the bounded incidence category is close to the bounded acyclic categories of the earlier draft.

::: {.corollary name="Trivial monodromy"}
If all monodromy groups are trivial, then a skeleton of $\widehat{\mathcal I}(\mathcal S)$ is a bounded acyclic category: its objects are $\widehat{\mathcal S}$, the morphisms $S\to T$ for $S<T$ proper are the local incidences $\Lambda_{\sigma_S}(T)$, and composition is computed by transport and restriction of local incidences.
:::

**Proof.**
With $\operatorname{Aut}(\sigma_T)=\Gamma_{\sigma_T}$ trivial, item (4) of the structure theorem identifies $\operatorname{Hom}(\sigma_S,\sigma_T)$ with $\Lambda_{\sigma_S}(T)$. There are no nonidentity endomorphisms, and morphisms in both directions exist only between equal objects of the skeleton, so the skeleton is acyclic; it is bounded by $\varnothing$ and $\mathbb U$. The composite of $X\in\Lambda_{\sigma_S}(T)$ and $Y\in\Lambda_{\sigma_T}(R)$ is obtained by moving $\sigma_T$ inside $T$ to a simplex $\sigma_S\cup x$ with $x\in X$, transporting $Y$ along this path, and restricting from $\sigma_S\cup x$ to $\sigma_S$, by the lemma that composition is restriction. $\square$

## Examples

::: {.example name="Möbius band and the cylinder with a tube"}
In the Möbius band of the section on the exit-path category, $\Phi(v)$ for a vertex $v$ of the core $C$ consists of $*_C$ and the two sides of the core, and the generator of $\pi_1(C)$ swaps the two sides. Hence $\Gamma_C=\mathbb Z/2$, there are two morphisms $C\to T$ in $\mathcal I(\mathcal S)$, and $\Gamma_C$ exchanges them. The top stratum $T$ has $\Phi=\{*_T\}$, so $\Gamma_T=1$: its hole is forgotten. For the cylinder with a tube, $\Gamma_C=1$ and there are again two morphisms $C\to T'$, now not related by any automorphism. The two incidence categories are not equivalent.
:::

::: {.example name="Crescent"}
Triangulate a closed disk containing two circles $C_1$ and $C_2$, with $C_2$ inside $C_1$ and tangent to it at one point $p$, so that both circles are subcomplexes. The strata are $p$, the open arcs $A_1=C_1\setminus p$ and $A_2=C_2\setminus p$, the crescent $Q$ between the circles, the open disk $D$ inside $C_2$, and the region $O$ outside $C_1$. All strata are contractible except $O$, an annulus, which is maximal; hence all monodromy groups are trivial. Near $p$, the crescent tapers to two cusps, so a small circle around $p$ meets $Q$ in two arcs and $\Lambda_p(Q)$ has two elements (likewise each arc $A_i$ approaches $p$ from two sides, so $\Lambda_p(A_i)$ has two elements). The incidence category has two morphisms $p\to Q$, while the frontier order only records $p<Q$. These are the two locally distinct incidences of the introduction.
:::

::: {.example name="A triangulated crescent"}
The crescent can be triangulated as a strip. Let $n\geq 6$ be even, take vertices $0,1,\ldots,n-1$ with indices modulo $n$, and let $K$ consist of the triangles $\{i,i+1,i+2\}$ for $0\leq i\leq n-2$ and their faces. The edges $\{i,i+2\}$ and the edges $\{0,1\}$, $\{n-1,0\}$ lie in one triangle each and form the boundary: the even vertices span a circle $0,2,\ldots,n-2,0$ and the odd ones, with $0$, a circle $0,1,3,\ldots,n-1,0$, the two circles meeting only at $0$. Stratify by $P=\{\{0\}\}$, the open arcs $C_1$ (the even circle without $0$) and $C_2$ (the odd circle without $0$), and $Q$, the triangles together with the interior edges $\{i,i+1\}$, $1\leq i\leq n-2$. So $P<C_1,C_2<Q$, and all strata are contractible.

The link of $0$ consists of the edges $\{1,2\}$ and $\{n-2,n-1\}$. Its vertices $2$ and $n-2$ are labelled $C_1$, its vertices $1$ and $n-1$ are labelled $C_2$, and both edges are labelled $Q$. Hence $\Lambda_0(C_1)$, $\Lambda_0(C_2)$ and $\Lambda_0(Q)$ have two elements each, a right one ($\{2\}$, $\{1\}$, $\{1,2\}$) and a left one ($\{n-2\}$, $\{n-1\}$, $\{n-2,n-1\}$), and the incidence order of the link places the right incidences of $C_1$ and $C_2$ below the right incidence of $Q$, and similarly on the left. At a simplex of $C_1$ or $C_2$, the fibre of $Q$ is a path, so there is one local incidence, and the local transport property holds. Thus the incidence category has two morphisms $P\to C_1$, two $P\to C_2$, two $P\to Q$, one $C_i\to Q$, and the composites satisfy
$$
(P\xrightarrow{r}C_1\to Q)=(P\xrightarrow{r}C_2\to Q),\qquad(P\xrightarrow{l}C_1\to Q)=(P\xrightarrow{l}C_2\to Q).
$$
The part $\operatorname{lk}_{>P}(0)$ of the link is the union of two disjoint edges, so the coslice at $P$ has a disconnected proper part: the crescent violates strong connectedness at its cusp.
:::

::: {.example name="A collar"}
Let $S$ be the boundary circle of a closed annulus $S^1\times[0,1]$ and $T=S^1\times(0,1)$, with the other boundary circle a third stratum. At every simplex of $S$ there is one local incidence of $T$, so $\pi_1(S)\cong\mathbb Z$ acts trivially, $\Gamma_S=1$ and $\operatorname{Hom}_{\mathcal I}(S,T)$ has one element. In the exit-path category, by contrast, $\operatorname{Aut}(S)\cong\mathbb Z$ and $\operatorname{Hom}(S,T)$ is infinite. The hole of the annulus is invisible to the incidences and disappears.
:::

::: {.remark name="A finer quotient"}
The relation $\approx$ identifies two morphisms as soon as they act in the same way on local incidences. One may instead quotient only by loops $n$ at $\sigma$ such that $f\circ n=b\circ f$ with $b$ again such a loop at the target, for every exit $f$, recursively from the maximal strata downwards. This kills fewer loops when restriction maps $\Lambda_\tau(R)\to\Lambda_\sigma(R)$ fail to be injective, but its congruence property and finiteness require further work. We use $\Phi$, which is canonical, and for which these properties are immediate.
:::

<!-- rewrite3 TODO (stage 4): (1) compare with the recursive kernel above and decide which one the paper keeps; (2) describe Hom_I(sigma,tau) exactly (stabilizers of Aut(tau)); (3) the Möbius example written out with a concrete triangulation (the crescent is done). -->


# Abstract Incidence Category

An abstract polytope is not built from a geometric polytope: it is a poset with axioms, extracted from the properties that face lattices of polytopes have. In the same way, we now define an abstract incidence category by axioms only, extracted from the properties of the bounded incidence categories $\widehat{\mathcal I}(\mathcal S)$ of the previous section. The axioms are chosen so that the construction can be reversed: an abstract incidence category should be the incidence category of some stratified complex.

## Definition

::: {.definition name="Abstract incidence category"}
An **abstract incidence category** is a category $\mathcal C$ satisfying the following axioms.

1. **Bounded:** $\mathcal C$ has an initial object $\varnothing$ and a terminal object $\mathbb U$. Objects not isomorphic to $\varnothing$ or $\mathbb U$ are **proper**.
2. **Directed:** if there are morphisms $x\to y$ and $y\to x$, then every morphism between $x$ and $y$ is an isomorphism.
3. **Locally finite:** for every proper object $x$, the coslice $x/\mathcal C$ has finitely many isomorphism classes of objects.
4. **Separated by incidences:** two parallel morphisms $f,f':x\to y$ are equal if $[g\circ f]=[g\circ f']$ in $\lfloor x/\mathcal C\rfloor$ for every morphism $g$ out of $y$.
:::

Axiom 2 makes the underlying poset $\lfloor\mathcal C\rfloor$ well defined and makes every endomorphism an automorphism. Axiom 4 says that a morphism $f:x\to y$ is determined by the map
$$
f^*:\lfloor y/\mathcal C\rfloor\longrightarrow\lfloor x/\mathcal C\rfloor,\qquad[g]\longmapsto[g\circ f],
$$
which is well defined because $[a\circ g\circ f]=[g\circ f]$ for an isomorphism $a$. Taking $g=\operatorname{id}_y$ shows that the class $[f]$ is part of this data. Applied to automorphisms, axiom 4 says that $\operatorname{Aut}(x)$ acts faithfully on the finite set $\lfloor x/\mathcal C\rfloor$; in particular, automorphism groups of proper objects are finite, and so are the Hom-sets between proper objects, since $\operatorname{Hom}(x,y)/\operatorname{Aut}(y)$ embeds into $\lfloor x/\mathcal C\rfloor$.

The axioms compare with those of a bounded poset as follows, following the earlier draft:

- **Reflexivity, antisymmetry, transitivity** become identities, axiom 2 and composition. A poset allows at most one relation between two elements; a category may have several parallel morphisms, the several ways in which two strata are incident, and automorphisms, their monodromy.
- **Least and greatest elements** become an initial and a terminal object: there is exactly one morphism out of $\varnothing$ and exactly one into $\mathbb U$. In the geometric setting, the uniqueness of $\varnothing\to x$ expresses that strata are connected.
- **Local finiteness** is the counterpart of finite sections; here it is required only of coslices, as $K$ is locally finite.
- **Separation** has no counterpart for posets, where it holds trivially. It says that the only information carried by a morphism is how it acts on incidences, which is exactly how the incidence category was obtained from the exit-path category.

A bounded poset, regarded as a thin category, is an abstract incidence category as soon as its upper sets $\{y\geq x\}$ are finite for proper $x$; in particular the face lattice of every finite abstract polytope is one. An abstract incidence category with trivial automorphism groups is a bounded acyclic category, the structure proposed in the earlier draft, and for these axiom 4 holds automatically, by taking $g=\operatorname{id}_y$.

## Incidence categories are abstract

::: {.theorem name="Incidence categories are abstract incidence categories"}
Let $\mathcal S$ be a combinatorial stratification of a locally finite simplicial complex with the $\pi_0$-transport property, that is, a branch-stratified complex, and connected strata. Then $\widehat{\mathcal I}(\mathcal S)$ is an abstract incidence category, whose underlying poset is $\widehat{\mathcal S}$.
:::

**Proof.**
Axiom 1 holds by construction. Axiom 2 is item (2) of the structure theorem of the incidence category, together with the uniqueness of morphisms out of $\varnothing$ and into $\mathbb U$. For a proper simplex $\sigma$, the theorem that coslices are links identifies $\lfloor\sigma/\widehat{\mathcal I}(\mathcal S)\rfloor$ with $\Phi(\sigma)\sqcup\{\mathbb U\}$, which is finite; this is axiom 3. Under this identification, the class of $g:\tau\to\eta$ is $\Phi(g)(*)$, the point of $\Phi(\tau)$ that $g$ picks out, and by functoriality of $\Phi$,
$$
\Phi(f)\bigl(\Phi(g)(*)\bigr)=\Phi(g\circ f)(*),
$$
so $f^*$ is $\Phi(f)$, extended by $\mathbb U\mapsto\mathbb U$. Two parallel morphisms of $\mathcal I(\mathcal S)$ with $\Phi(f)=\Phi(f')$ are equal by the definition of the incidence category, which is axiom 4; for morphisms involving $\varnothing$ or $\mathbb U$ it holds because these are unique. The underlying poset is the proposition that the underlying poset is the frontier order. $\square$

Each axiom is therefore necessary for realization: the theorem shows that no stratified complex has an incidence category violating one of them. For example, a category with a maximal proper object $x$ and $\operatorname{Aut}(x)=\mathbb Z/2$ satisfies axioms 1 to 3 but not 4, since $\lfloor x/\mathcal C\rfloor$ consists of $[\operatorname{id}_x]$ and $\mathbb U$ only and so cannot see the automorphism; geometrically, the loops of a maximal stratum have no incidences to act on, and are forgotten.

## Realization

The converse asks for a stratified complex with a given abstract incidence category. For acyclic categories, the nerve provides one, in the same way as the order complex realizes a poset.

::: {.theorem name="Realization of acyclic incidence categories"}
Let $\mathcal C$ be a finite abstract incidence category with trivial automorphism groups, that is, a finite bounded acyclic category. Then there are a finite simplicial complex $K$ and a stratification $\mathcal S$ with the homotopy transport property and connected, contractible strata, such that $\widehat{\mathcal I}(\mathcal S)$ is equivalent to $\mathcal C$.
:::

**Proof (sketch).**
Let $\mathcal C^\circ$ be the full subcategory of proper objects, and let $N$ be its nerve, with the nondegenerate simplices the chains $c=(x_0\to x_1\to\cdots\to x_k)$ of composable nonidentity morphisms. Since $\mathcal C^\circ$ is acyclic, $N$ is a regular $\Delta$-complex, and its barycentric subdivision $K$ is a simplicial complex [Kozlov, *Combinatorial Algebraic Topology*, ch. 10]. Label a simplex of $K$, a chain $c_0<\cdots<c_m$ of simplices of $N$, by the last object $t(c_m)$ of its top simplex; equivalently, the stratum $S_x$ consists of the open cells of $N$ ending at $x$. A face of $c$ ends at an object $x_i$ with a morphism $x_i\to t(c)$, so the labelling is order-preserving, and it is open, since a chain ending at $x$ extends by any morphism $x\to y$. By the proposition on stratifications as labellings, we obtain a stratification with frontier poset $\lfloor\mathcal C^\circ\rfloor$.

The stratum $S_x$ is the open cone, with apex the vertex $(x)$, on the nerve of the proper part of the slice $\mathcal C^\circ/x$, so it is connected and contractible, and all monodromy groups are trivial. Let $c$ be a cell ending at $x$ and $y$ an object with a morphism $x\to y$. A cell $d$ containing $c$ and ending at $y$ contains $x$, and the part of $d$ from $x$ to $y$ composes to a morphism $f(d):x\to y$. The cells over $y$ near $c$ fall into the classes $f(d)=f$, one for every $f\in\operatorname{Hom}(x,y)$, and each class has the least element obtained by appending $f$ to $c$. So each local incidence is contractible, $\Lambda_c(y)\cong\operatorname{Hom}(x,y)$, and restriction along the stratum preserves $f$; hence transport maps are homotopy equivalences. By the structure theorem of the incidence category, $\operatorname{Hom}_{\mathcal I}(x,y)\cong\operatorname{Hom}_{\mathcal C}(x,y)$, and composition agrees by the lemma that composition is restriction: the face $x\to z$ of the $2$-simplex $x\xrightarrow{f}y\xrightarrow{g}z$ is $g\circ f$. Adjoining $\varnothing$ and $\mathbb U$ gives $\widehat{\mathcal I}(\mathcal S)\simeq\mathcal C$. $\square$

<!-- rewrite3 TODO (realization): the sketch works on the cells of the Delta-complex N; write the fibres and transport maps out on the simplices of K = sd N (or prove that local incidences and transport are invariant under barycentric subdivision). -->

For a finite bounded poset, $N$ is already the order complex of its proper part, and $S_x$ consists of the chains with maximum $x$. Hence every finite abstract polytope is the bounded incidence category of a stratified complex, namely of its own order complex, the barycentric subdivision of the polytope, stratified by the maximal face of each chain. This is the precise form of the slogan of the earlier draft that the incidence structure of a geometric object is related to the geometry of its incidence structure.

With nontrivial automorphisms the nerve does not suffice: the nerve of a category with a nontrivial finite automorphism group is infinite, and its strata have the automorphism groups themselves as fundamental groups, without regard to their action. The incidence category needs less. Only the image $\Gamma_x$ of $\pi_1$ in the permutations of the incidences matters, so a stratum can be any finite complex whose fundamental group maps onto $\operatorname{Aut}(x)$, for instance a wedge of circles, one for each generator, with the higher strata attached along it so that going around a circle permutes the incidences as the generator does. The Möbius band is the simplest instance: one circle, with the two sides of the core exchanged.

::: {.conjecture name="Realization"}
Every finite abstract incidence category is equivalent to $\widehat{\mathcal I}(\mathcal S)$ for some stratification $\mathcal S$ of a finite simplicial complex with the homotopy transport property.
:::

<!-- rewrite3 TODO (realization): construct the realization with nontrivial automorphism groups, by induction from the maximal objects downwards, attaching to each stratum a bundle of its normal links over a wedge of circles; axiom 4 should be exactly what makes the monodromy of the constructed bundle equal to Aut(x). Decide whether further axioms are needed. -->

## Comparison with abstract polytopes

An abstract polytope is a thin abstract incidence category with three further properties. We discuss their counterparts; none of them is imposed, but each can be added as an axiom to single out a smaller class.

**Grading.** Strata carry no dimension, and even when they do, a morphism need not factor through objects of every intermediate dimension: a disk with one marked interior point $p$ has the strata $p<D$ and nothing between them. An abstract incidence category is **graded** if it has a rank function $\operatorname{rank}:\operatorname{Ob}\mathcal C\to\mathbb Z$, constant on isomorphism classes, such that every maximal chain of nonidentity composable morphisms between non-isomorphic objects raises the rank by one at each step.

**Diamond condition.** The diamond condition counts the intermediate faces of an interval of rank two. In a category the right count is that of factorizations up to isomorphism, that is, the elements of $\lfloor\operatorname{Fact}(\varphi)\rfloor$ other than its least and greatest. Say that $\varphi$ is a **diamond** if there are exactly two of them, and they are incomparable. In a graded abstract incidence category, the **diamond condition** asks every morphism raising the rank by two to be a diamond.

::: {.example name="A cell attached to itself"}
Triangulate a closed disk and stratify it by a boundary vertex $v$, the open arc $e$ formed by the rest of the boundary circle, and the open disk $D$; so $v<e<D$, as for a $2$-cell attached along a single loop edge. All strata are contractible, and all monodromy groups are trivial. The link of $v$ is an arc whose interior lies in $D$ and whose two endpoints lie in $e$, so $\Lambda_v(e)$ has two elements, while $\Lambda_v(D)$ and $\Lambda_a(D)$, for $a\in e$, have one. Hence there are two morphisms $v\to e$, one morphism $v\to D$, one morphism $e\to D$, and both composites $v\to e\to D$ equal $v\to D$. The interval of $v\to D$ has exactly two intermediate elements, the two ends of the loop edge, so $v\to D$ is a diamond. In the frontier poset, the interval $[v,D]$ has the single intermediate element $e$, and the diamond condition fails.
:::

At the boundary of a manifold, as in Björner's subthin posets, an interval ending at the universe has only one intermediate element: in the disk above, the morphism $e\to\mathbb U$ factors only through $D$. Configurations such as a sword in the stone, an edge of a triangle touching the interior of a disk, violate the diamond condition altogether, which is why it is not imposed.

**Strong connectedness.** For polytopes, every section of rank at least three has a connected proper part. The counterpart asks the underlying poset of every coslice of a proper object, without its least and greatest elements, to be connected unless it is empty. By the corollary on connected links, for $\widehat{\mathcal I}(\mathcal S)$ this says that $\operatorname{lk}_{>S}(\sigma)$ is connected for every proper simplex $\sigma$ outside the maximal strata. Two cones joined at their apex $v$ violate it: $\operatorname{lk}_{>S}(v)$ is disconnected, and the incidence category records the two sides as two local incidences. Strong connectedness is the condition that excludes local separation of this kind.

::: {.remark name="Related structures"}
Acyclic categories as generalized posets are studied in [Kozlov, *Combinatorial Algebraic Topology*, 2008], where the nerve and the order complex play the same roles as for posets; categories in which every endomorphism is invertible are known as EI categories. For cell complexes whose cells are attached by maps that are not embeddings, Tamaki's face category of a cellular stratified space has one morphism for every way a cell lies in the boundary of another, as in the example of a cell attached to itself [Tamaki, *Cellular stratified spaces I: face categories and classifying spaces*, arXiv:1106.3772]. We expect $\widehat{\mathcal I}(\mathcal S)$ to agree with Tamaki's face category for triangulated totally normal cellular stratified spaces, and leave the comparison for later.
:::

<!-- rewrite3 TODO (stage 5): (1) verify the claimed agreement with Tamaki's face category; (2) is Fact(phi) determined by the incidence category of a link (coslice of coslice = coslice, as (S_sigma)_tau = S_{sigma cup tau})? (3) flags = maximal chains of nondegenerate composable morphisms; their relation to top simplices of sd K. -->

