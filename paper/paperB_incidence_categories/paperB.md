---
title: Incidence Categories of Stratified Simplicial Complexes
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

    \theoremstyle{definition}
    \newtheorem{definition}[theorem]{Definition}
    \newtheorem{example}[theorem]{Example}

    \theoremstyle{remark}
    \newtheorem{remark}[theorem]{Remark}
    ```

abstract: |
    We describe the incidence structure of a stratified space by a category whose morphisms are local incidences rather than order relations. The space is a locally finite simplicial complex with a combinatorial stratification, and at a simplex the components of the link lying in a higher stratum are the local incidences, or local branches, of that stratum, so that a stratum may meet another in several locally different ways, or meet itself. When these branches are carried bijectively along each stratum, the exit-path category is the localization of the face poset at the inclusions inside strata. Forgetting, from the maximal strata downwards, the loops that have no effect on incidences gives the incidence category, a directed category with finite monodromy groups. To see morphisms in links, we require that incidences, including their dependence on loops, are transported bijectively along each stratum. This one condition is added to branch, homology or homotopy transport alike; at the homotopy level it is automatic, and at the homology level it can be decided by a finite computation. Every partition of a finite complex has a coarsest refinement of each kind. Then chains of morphisms correspond to nested chains of simplices, and the morphisms out of a simplex form the incidence category of its link. Bounded by the empty simplex and a cone point, the incidence category plays the role of the face lattice of an abstract polytope: coslices are links, slices are strata seen from inside, intervals are sections, and the diamond condition holds for cells attached to themselves. For regular cell complexes it reduces to the face poset. Extracting axioms, we define abstract incidence categories, in analogy with abstract polytopes, and show that the finite ones are exactly the incidence categories of finite stratified simplicial complexes.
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

The paper is organized as follows. Section 2 recalls combinatorial stratifications, links, local incidences and the transport properties from the companion paper [Huang, *Branch-, Homologically and Homotopically Stratified Simplicial Complexes*], which we refer to as [A]. Section 3 introduces exit paths and constructs the exit-path category as a localization of the face poset; local incidences become a functor on it, and loops in a stratum act on them by monodromy. Section 4 forgets the loops that have no effect on incidences, which gives the incidence category. It introduces local incidence transport, under which morphisms and chains of morphisms can be read off in links, adds it to each of the transport properties of [A] in the same way, shows that coarsest refinements with these properties exist, bounds the incidence category by the empty simplex and a cone point, and describes its coslices, slices and intervals. Section 5 extracts axioms from these properties, defining abstract incidence categories in the way abstract polytopes are defined, shows that incidence categories satisfy them, realizes all finite ones by stratified complexes, and compares them with abstract polytopes. Section 6 will refine the incidence category by the homology of the local incidences, and Section 7 discusses further directions.

# Preliminaries

We recall the notions of [A] used in this paper; proofs are given there, and we refer to the results below by the names they carry in [A].

**Complexes and stratifications.** $K$ is a locally finite abstract simplicial complex, identified with the poset of its simplices including the empty simplex $\varnothing$, with the Alexandrov topology in which open sets are up-sets; $U_\sigma=\{\tau\supseteq\sigma\}$ is the minimal open neighborhood of $\sigma$, finite for proper $\sigma$, and $\overline A$ is the down-set generated by $A$. A **combinatorial stratification** is a partition $\mathcal S$ of the proper simplices into **strata** satisfying the **frontier condition**: if $S\cap\overline T\neq\varnothing$ then $S\subseteq\overline T$. The **frontier order** $S\leq T\iff S\subseteq\overline T$ is a partial order. Adding the **improper stratum** $\{\varnothing\}$ as least element gives $\mathcal S^+$. The **label functions** $\mathcal S:K\setminus\{\varnothing\}\to\mathcal S$ and $\mathcal S^+:K\to\mathcal S^+$ send a simplex to its stratum; they are order-preserving (*the lemma that strata are monotone along faces*). A **labelling** is an order-preserving map $f:K\setminus\{\varnothing\}\to P$; it is **open** if it maps up-sets onto up-sets of its image, and then its fibres form a stratification isomorphic to the image (*the proposition on stratifications as labellings*). Every partition $\mathcal P$ has a coarsest stratified refinement $\mathcal P^\natural$ and a coarsest one $\mathcal P^{c}$ with connected strata. Strata need not be connected.

**Paths.** A **path** is a sequence of proper simplices in which consecutive simplices are comparable. Two paths with the same endpoints are **homotopic** if they are related by a finite sequence of elementary moves and their inverses: duplication removal, which deletes a repeated simplex, and face insertion, which inserts between two consecutive simplices a simplex comparable with both. Connected subsets of $K\setminus\{\varnothing\}$ are path-connected (*the lemma that connectedness implies path-connectedness*), and the homotopy classes of paths in $A\subseteq K\setminus\{\varnothing\}$ form a groupoid $\Pi(A)$, isomorphic to the fundamental groupoid of $|\operatorname{sd}A|$ restricted to the barycenters of the simplices of $A$ (*the proposition on combinatorial and topological path classes*). For a stratum $S$, which is locally closed, $|\operatorname{sd}S|$ is a deformation retract of the union $|S|^\circ$ of the open simplices of $S$ (*the proposition on locally closed sets in the realization*).

**Links.** The **link** of $\sigma\in K$ is $\operatorname{lk}_K(\sigma)=\{\tau\mid\tau\cap\sigma=\varnothing,\ \sigma\cup\tau\in K\}$, and $\tau\mapsto\sigma\cup\tau$ identifies it with $U_\sigma$. The **labelled link** is the labelling $\mathcal S_\sigma(\tau)=\mathcal S(\sigma\cup\tau)$ of its proper simplices; it is a stratification of the link, and labelled links are hereditary: $(\mathcal S_\sigma)_\tau=\mathcal S_{\sigma\cup\tau}$. The **tangential link** $\operatorname{lk}^\parallel(\sigma)$ consists of $\varnothing$ and the simplices labelled $\mathcal S(\sigma)$; every other proper simplex of the link carries a label strictly above $\mathcal S^+(\sigma)$. A chain $\sigma=\sigma_0\subsetneq\cdots\subsetneq\sigma_n$ corresponds to the chain $\sigma_i\setminus\sigma$ in the link, by the isomorphism $\tau\mapsto\sigma\cup\tau$.

**Fibres and local incidences.** For $T>\mathcal S^+(\sigma)$, the **fibre** $F_\sigma(T)=\mathcal S_\sigma^{-1}(T)$ is a subposet of the link, and its connected components are the **local incidences** (the branches of [A]) of $T$ at $\sigma$; their set is $\Lambda_\sigma(T)=\pi_0F_\sigma(T)$. $T$ is **locally separated** at $\sigma$ if $\lvert\Lambda_\sigma(T)\rvert>1$. For $\sigma=\varnothing$, $\Lambda_\varnothing(T)=\pi_0(T)$. The **link partition** $\pi_0\mathcal S_\sigma$ divides the proper simplices of the link into the local incidences of the strata above $\mathcal S^+(\sigma)$ and the components of the tangential link without $\varnothing$, ordered by the **incidence order**: $X\preceq Y$ if some simplex of $X$ is a face of some simplex of $Y$, closed under transitivity.

**Restriction and transport.** For $\sigma\subseteq\sigma'$ and $T>\mathcal S^+(\sigma')$, the **restriction map**
$$
F_{\sigma'}(T)\longrightarrow F_\sigma(T),\qquad\tau\longmapsto(\sigma'\setminus\sigma)\cup\tau,
$$
is an injective map of posets, functorial in $\sigma\subseteq\sigma'$, and induces a map on components
$$
r_{\sigma'\sigma}:\Lambda_{\sigma'}(T)\longrightarrow\Lambda_\sigma(T).
$$
In [A], $r_{\sigma'\sigma}$ denotes the restriction map itself and $\pi_0r_{\sigma'\sigma}$ the induced map; we mostly need the latter and reserve the short symbol for it. For $x\in\operatorname{lk}_K(\sigma)$, the image of $r_{\sigma\cup x,\sigma}$ consists of the local incidences containing a simplex with face $x$ (*the lemma on properties of restriction*). When $\sigma,\sigma'$ lie in one stratum, restriction maps and the maps they induce are called **transport maps**. For a set $\mathcal U$ of strata above $\mathcal S^+(\sigma')$, the same formula defines the restriction map $F_{\sigma'}(\mathcal U)\to F_\sigma(\mathcal U)$ between the unions $F_\rho(\mathcal U)=\bigcup_{T\in\mathcal U}F_\rho(T)$ of fibres.

The transport properties ask that nothing changes along a stratum. A stratum $S$ has

- the **local frontier property** if $r_{\sigma'\sigma}:\Lambda_{\sigma'}(T)\to\Lambda_\sigma(T)$ is surjective, for all $\sigma\subseteq\sigma'$ in $S$ and all $T>S$;
- the **local branch transport property** if these maps are bijective;
- the **local homology transport property** if $F_{\sigma'}(\mathcal U)\to F_\sigma(\mathcal U)$ is an integral homology isomorphism, for all $\sigma\subseteq\sigma'$ in $S$ and every chain $\mathcal U$ of strata above $S$ in the frontier order;
- the **local homotopy transport property** if $F_{\sigma'}(T)\to F_\sigma(T)$ is a homotopy equivalence, for all $\sigma\subseteq\sigma'$ in $S$ and all $T>S$.

A stratification has one of these properties if all its strata do, and $K$ is then a **branch-stratified**, **homologically stratified** or **homotopically stratified complex** in the last three cases. In [A] the properties are defined by restriction over arbitrary sets of branches; the forms given here are equivalent to those (*the proposition on reduction to whole strata*). Each property implies the one before it. At the homology level it is not enough to test one stratum $T$ at a time, which gives only the *weak* local homology transport property of [A]. We use:

- *The local frontier property implies link-regularity*: under the local frontier property, for every $\sigma\in K$, the link partition $\pi_0\mathcal S_\sigma$ is a combinatorial stratification of the link with frontier order $\preceq$; for $\sigma=\varnothing$, $\pi_0\mathcal S$ is a stratification.
- *Transport is hereditary*: the link stratification $(\operatorname{lk}_K(\sigma),\pi_0\mathcal S_\sigma)$ inherits each of the four properties.
- *Transport along a stratum*: under the local branch transport property, a path in $S$ gives a bijection $\Lambda_\sigma(T)\cong\Lambda_{\sigma'}(T)$ by composing transport maps and their inverses; it may depend on the path, and around a loop it permutes the local incidences (the **monodromy**).

Throughout, $\mathcal S$ is a combinatorial stratification of a locally finite simplicial complex $K$.

# Exit-Path Category

The local incidences and their transport along a stratum were recalled in the previous section. In this section they are assembled into one category. Its objects are proper simplices, its morphisms are exit paths up to homotopy through exit paths, and it is the localization of the face poset at the inclusions inside a stratum. Local incidences become morphisms, transport becomes composition with isomorphisms, and monodromy becomes an action of automorphisms. Throughout, $P=K\setminus\{\varnothing\}$ denotes the poset of proper simplices.

## Exit paths and chains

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
By the isomorphism between the link and $U_\sigma$, $\sigma_i\mapsto\tau_i=\sigma_i\setminus\sigma$ identifies chains from $\sigma$ with chains in $\operatorname{lk}_K(\sigma)$, and $\mathcal S(\sigma_n)=T$ means $\tau_n\in \mathcal S_\sigma^{-1}(T)$. The map is therefore defined on chains.

It is constant on classes: move (1) does not change $\tau_n$. Move (2) replaces the last simplex by a comparable one, $\sigma_{n+1}\supsetneq\sigma_n$ or $\sigma_{n-1}\subsetneq\sigma_n$, and since the result lies in $\mathcal C_\sigma(T)$, the new last simplex is again in $T$. So $\tau_n$ is replaced by a comparable simplex of the same fibre, which lies in the same component.

It is surjective: for $\tau\in \mathcal S_\sigma^{-1}(T)$, the chain $(\sigma,\sigma\cup\tau)$ maps to the component of $\tau$; it is strict because $\tau\neq\varnothing$.

It is injective: by move (1), every chain is equivalent to the two-element chain $(\sigma,\sigma_n)$. If $\tau_n$ and $\tau_n'$ lie in one component of $\mathcal S_\sigma^{-1}(T)$, they are joined by a path in that fibre, by the lemma that connectedness implies path-connectedness. Each step of this path compares two simplices $\tau\subsetneq\tau'$ of the fibre, in one direction or the other. The chains $(\sigma,\sigma\cup\tau)$ and $(\sigma,\sigma\cup\tau')$ are related by appending $\sigma\cup\tau'$ (move (2)) and then deleting the intermediate simplex $\sigma\cup\tau$ (move (1)), or by the reverse. Every chain along the way lies in $\mathcal C_\sigma(T)$, because $\sigma\subsetneq\sigma\cup\tau$. $\square$

Thus the local incidences of $T$ at $\sigma$ are counted by chains, with no further constraint: a chain starting at $\sigma$ cannot return below $\sigma$, because it stays in the finite up-set $U_\sigma$, and $U_\sigma$ has the minimum $\sigma$. This is the combinatorial reason why no condition corresponding to strict exit paths in a topological neighborhood is needed.

## Exit paths and the localization

::: {.lemma name="Exit paths descend only inside strata"}
A path $p=(\sigma_0,\ldots,\sigma_n)$ is an exit path if and only if every descending step $\sigma_i\supsetneq\sigma_{i+1}$ satisfies $\mathcal S(\sigma_i)=\mathcal S(\sigma_{i+1})$.
:::

**Proof.**
By the lemma that strata are monotone along faces, an ascending or stationary step $\sigma_i\subseteq\sigma_{i+1}$ always satisfies $\mathcal S(\sigma_i)\leq \mathcal S(\sigma_{i+1})$. A descending step $\sigma_i\supsetneq\sigma_{i+1}$ satisfies $\mathcal S(\sigma_{i+1})\leq \mathcal S(\sigma_i)$, so the exit condition $\mathcal S(\sigma_i)\leq \mathcal S(\sigma_{i+1})$ holds for it if and only if $\mathcal S(\sigma_i)=\mathcal S(\sigma_{i+1})$, by antisymmetry of the frontier order. $\square$

Thus an exit path is a zigzag that moves freely up the face poset, and moves down only within a single stratum. Equivalently, it is a path in which descents are confined to the subsets $S\in\mathcal S$.

::: {.definition name="Exit homotopy"}
Two exit paths with the same endpoints are **exit homotopic** if they are homotopic through exit paths, that is, by a sequence of elementary moves (duplication removal, face insertion, and their inverses) in which every intermediate path is an exit path. We write $\langle p\rangle$ for the exit-homotopy class of $p$.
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

Let $F:P\to\mathcal C$ be a functor inverting $W$. For a step $(a,b)$ of an exit path put $\phi(a,b)=F(a\subseteq b)$ if $a\subseteq b$, and $\phi(a,b)=F(b\subseteq a)^{-1}$ if $b\subsetneq a$, which is defined because then $b\subseteq a$ lies in $W$. For an exit path $p=(\sigma_0,\ldots,\sigma_n)$ put $\tilde F(p)=\phi(\sigma_{n-1},\sigma_n)\circ\cdots\circ\phi(\sigma_0,\sigma_1)$. A duplicated simplex contributes $F(\operatorname{id})=\operatorname{id}$. A face insertion replaces a step $(\rho,\eta)$ by $(\rho,\tau,\eta)$, where $\{\rho,\tau,\eta\}$ is a chain and every descending step involved lies inside a stratum; the identity $\phi(\tau,\eta)\circ\phi(\rho,\tau)=\phi(\rho,\eta)$ follows in each of the six possible orderings of the chain from $F(a\subseteq c)=F(b\subseteq c)\circ F(a\subseteq b)$, for the three elements $a\subseteq b\subseteq c$ of the chain, by composing with the inverses of the inclusions traversed downward. Hence $\tilde F$ is constant on exit-homotopy classes and defines a functor $E\to\mathcal C$ extending $F$. It is unique, because every exit path is a concatenation of one-step paths, whose classes are images of arrows of $P$ or inverses of images of arrows of $W$. Thus $E$ has the universal property of $P[W^{-1}]$. $\square$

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
(1) The strata along an exit path are nondecreasing. (2) The strata along an exit path from $\sigma$ to $\tau$ are nondecreasing and begin and end at $S$, so they are all $S$ by antisymmetry. The same applies to every intermediate path of an exit homotopy, so exit homotopies between such paths are homotopies through paths in $S$. Conversely, every path in $S$ is an exit path, and every homotopy through paths in $S$ is an exit homotopy. The identification with the fundamental group is the proposition on combinatorial and topological path classes, with the one on locally closed sets in the realization. (3) An endomorphism lies in $\Pi(S)(\sigma,\sigma)$ by (2), and $\Pi(S)$ is a groupoid. If morphisms exist in both directions, then $\mathcal S(\sigma)=\mathcal S(\tau)$ by (1) and antisymmetry, and (2) applies. (4) An exit path ending in $P_D$ has all its strata below a stratum of $D$, so it lies in $P_D$, and so does every intermediate path of an exit homotopy. Hence morphisms and exit homotopies between simplices of $P_D$ are those of the theorem applied to $P_D$. $\square$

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
Suppose $\mathcal S$ has the local branch transport property, that is, every transport map is bijective on components; this holds in particular under the local homology and the local homotopy transport property. Then for every $T\in\mathcal S$, $\Lambda^T$ inverts $W\cap P_{\leq T}$ and induces a functor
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

Transport along a stratum assigns a bijection to every path; the theorem shows that it depends only on the homotopy class of the path, so monodromy is an action of $\pi_1(S)$ on the local incidences. Only the bijectivity of transport on components is used here; the homology and homotopy parts of the transport properties are not needed for monodromy.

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
where the last move deletes $\rho_1$ from the chain $\rho_1\subseteq\rho_0\subseteq\eta_0$; the path $(\rho_0,\rho_1,\eta_0)$ is an exit path because its descent stays in $R$. Take $\gamma=\delta*\gamma_1$. A stationary step is deleted by duplication removal. $\square$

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

In the incidence category, and under one more condition, these are the only loops with this property; see the theorem that morphisms are local.

## Skeleton and the improper stratum

Assume the local branch transport property. By the theorem that the local frontier property implies link-regularity, applied at $\sigma=\varnothing$, the components of the strata form a stratification $\mathcal S^{c}=\pi_0\mathcal S$; it has the same exit paths, since a path inside a stratum stays inside one component, and the same local incidences, since local incidences are already connected. We may therefore assume that the strata are connected.

Choose a base simplex $\sigma_S\in S$ for every stratum. Since $S$ is connected, every simplex of $S$ is joined to $\sigma_S$ by a path in $S$, which is an isomorphism in $\operatorname{Ex}(\mathcal S)$. Hence the full subcategory $\operatorname{Ex}_0(\mathcal S)$ on the base simplices is a skeleton of $\operatorname{Ex}(\mathcal S)$, up to the choice of base points. Its objects are the strata, and:

- $\operatorname{Aut}(S)=\pi_1(S,\sigma_S)$, and $\operatorname{Hom}(S,T)\neq\varnothing$ if and only if $S\leq T$, by existence of exit paths;
- for $S<T$, the orbit set $\operatorname{Hom}(S,T)/\operatorname{Aut}(T)$ is $H_{\sigma_S}(T)\cong\Lambda_{\sigma_S}(T)$, the local incidences of $T$ along $S$;
- $\operatorname{Aut}(S)$ acts on $\operatorname{Hom}(S,T)/\operatorname{Aut}(T)$ by pre-composition, and under the bijection with $\Lambda_{\sigma_S}(T)$ this is the monodromy action.

The improper stratum is added as an initial object: $\operatorname{Ex}^+(\mathcal S)$ is $\operatorname{Ex}(\mathcal S)$ with one more object $\varnothing$ and exactly one morphism $\varnothing\to\sigma$ for every proper $\sigma$. This matches $\Lambda_\varnothing(T)=\pi_0(T)$, a single point for connected $T$.

::: {.example name="Möbius band"}
Let $K$ triangulate a closed Möbius band $M$, with strata the core circle $C$, the boundary circle $B$, and the rest $T=M\setminus(C\cup B)$, an open annulus; then $C,B<T$, and $C$, $B$ are incomparable. At a vertex $v$ of $C$, the link is a circle in which the two neighbors of $v$ on $C$ cut off two arcs labelled $T$, so $\Lambda_v(T)$ has two elements, the two sides of the core; at an edge of $C$, the fibre consists of the two opposite vertices. All local incidences are contractible and transport matches them bijectively, so the local homotopy transport property holds. Transporting the two sides once around $C$ exchanges them, because $M$ is not orientable. Hence in the skeleton, $\operatorname{Aut}(C)=\pi_1(C)\cong\mathbb Z$, $\operatorname{Hom}(C,T)/\operatorname{Aut}(T)$ has two elements, and the generator of $\operatorname{Aut}(C)$ swaps them. For the boundary, $\operatorname{Hom}(B,T)/\operatorname{Aut}(T)$ is a single element.

For comparison, consider the cylinder $S^1\times[-1,1]$ with core $C=S^1\times\{0\}$ and boundary circles $B_1=S^1\times\{-1\}$ and $B_2=S^1\times\{1\}$. Here the complement of $C\cup B_1\cup B_2$ has two components, so the two sides of the core lie in different strata. To make the comparison fair, perform a surgery away from $C$ and $B$: remove a small open disk from each side and glue in a tube joining the two circles so created. The resulting surface $M'$ is orientable, the strata are $C$, $B_1$, $B_2$ and the connected complement $T'$, with $C,B_1,B_2<T'$, and the links along $C$ are unchanged, so $\Lambda_v(T')$ still has two elements, the two sides of the core. Now transporting them around $C$ returns each side to itself, so $\operatorname{Aut}(C)$ acts trivially on the two-element set $\operatorname{Hom}(C,T')/\operatorname{Aut}(T')$. At each of $B_1$ and $B_2$ there is a single local incidence, as at $B$ in the Möbius band. Thus $C<T$ in $M$ and $C<T'$ in $M'$ have the same local incidences along $C$, and only the monodromy records that the two sides of the core are exchanged in the Möbius band.
:::


# Incidence Category

The exit-path category remembers every hole of every stratum: its automorphism groups are the fundamental groups of the strata. For the incidence structure we keep only the part of a loop that can be seen in the incidences with higher strata. Whether a loop is seen depends on which loops of the higher strata have been forgotten before, so the definition proceeds from the maximal strata downwards.

Throughout this section we assume the local branch transport property, that is, $K$ is a branch-stratified complex, and that the strata are connected; by the section on the skeleton of the exit-path category, the second assumption can always be arranged by passing to $\mathcal S^{c}=\pi_0\mathcal S$. This suffices to define the incidence category and to prove that it is finite. For its morphisms and chains of morphisms to be visible in the link of each simplex, branch transport has to be strengthened to the local incidence transport property introduced below. This is the same condition whatever transport class $\mathcal E$ of [A] is used for the shape of the branches, and we call a complex with both properties incidence-$\mathcal E$-stratified. We are mainly interested in the homology level, where both properties can be decided by a finite computation.

## The incidence category

Only finitely many strata lie above a given stratum, since they all meet the star of any of its simplices, which is finite. So the following definition by recursion makes sense.

::: {.definition name="Invisible loops"}
Let $\sigma$ be a proper simplex with $S=\mathcal S(\sigma)$, and suppose that $K_\tau\subseteq\pi_1(\mathcal S(\tau),\tau)$ is defined for all $\tau$ with $\mathcal S(\tau)>S$. A loop $n\in\pi_1(S,\sigma)=\operatorname{Aut}_{\operatorname{Ex}}(\sigma)$ is **invisible** if for every morphism $f:\sigma\to\tau$ of $\operatorname{Ex}(\mathcal S)$ with $\mathcal S(\tau)>S$ there is a $k\in K_\tau$ with
$$
f\circ n=k\circ f .
$$
The set of invisible loops at $\sigma$ is denoted $K_\sigma$.
:::

If $S$ is maximal, there is no such $f$, and every loop is invisible.

::: {.lemma name="Invisible loops"}
1. $K_\sigma$ is a normal subgroup of $\pi_1(S,\sigma)$, and $\alpha K_\sigma\alpha^{-1}=K_{\sigma'}$ for every morphism $\alpha:\sigma\to\sigma'$ inside $S$.
2. For parallel morphisms of $\operatorname{Ex}(\mathcal S)$ put $f\approx f'$ if $f'=k\circ f$ for some $k\in K_\tau$, where $\tau$ is their target. This is a congruence.
:::

**Proof.**
(1) We argue by induction from the maximal strata. If $f\circ n=k\circ f$ and $f\circ n'=k'\circ f$, then $f\circ n\circ n'=kk'\circ f$ and $f\circ n^{-1}=k^{-1}\circ f$, so $K_\sigma$ is a subgroup. Let $n\in K_\sigma$ and $f:\sigma'\to\tau$ with $\mathcal S(\tau)>S$. Then $f\circ\alpha:\sigma\to\tau$, so $f\circ\alpha\circ n=k\circ f\circ\alpha$ with $k\in K_\tau$, and $f\circ(\alpha n\alpha^{-1})=k\circ f$. Hence $\alpha K_\sigma\alpha^{-1}\subseteq K_{\sigma'}$, and equality follows with $\alpha^{-1}$. For $\sigma'=\sigma$ this is normality.

(2) $\approx$ is an equivalence relation, since $K_\tau$ is a group. Let $f'=k\circ f$ with $k\in K_\tau$, $h:\rho\to\sigma$ and $g:\tau\to\eta$. Then $f'\circ h=k\circ(f\circ h)$. If $\mathcal S(\eta)>\mathcal S(\tau)$, then $g\circ k=k'\circ g$ with $k'\in K_\eta$ by definition; if $\mathcal S(\eta)=\mathcal S(\tau)$, the same holds with $k'=gkg^{-1}$, by (1). So $g\circ f'=k'\circ g\circ f\approx g\circ f$. $\square$

::: {.definition name="Incidence category"}
The **incidence category** of $\mathcal S$ is the quotient
$$
\mathcal I(\mathcal S)=\operatorname{Ex}(\mathcal S)/{\approx}.
$$
For a proper simplex $\sigma$ in $S$, the **monodromy group** of $S$ at $\sigma$ is $\Gamma_\sigma=\pi_1(S,\sigma)/K_\sigma$.
:::

It has the same objects as $\operatorname{Ex}(\mathcal S)$. By the theorem that transport factors through the exit-path category, $\operatorname{inc}$ is constant on classes, and we use the same notation for morphisms of $\mathcal I(\mathcal S)$.

::: {.theorem name="Structure of the incidence category"}
1. $\operatorname{Hom}_{\mathcal I}(\sigma,\tau)\neq\varnothing$ if and only if $\mathcal S(\sigma)\leq\mathcal S(\tau)$.
2. $\mathcal I(\mathcal S)$ is an EI category, and morphisms in both directions exist only within one stratum, where all morphisms are invertible.
3. For $S=\mathcal S(\sigma)<T=\mathcal S(\tau)$, the map $\operatorname{inc}$ induces a bijection
   $$
   \operatorname{Hom}_{\mathcal I}(\sigma,\tau)/\operatorname{Aut}_{\mathcal I}(\tau)\;\cong\;\Lambda_\sigma(T),
   $$
   and under it the action of $\operatorname{Aut}_{\mathcal I}(\sigma)$ by pre-composition is the monodromy action.
4. $\operatorname{Aut}_{\mathcal I}(\sigma)=\Gamma_\sigma$, and for $\sigma,\sigma'$ in one stratum, $\Gamma_\sigma\cong\Gamma_{\sigma'}$ by conjugation with any path in the stratum. $\Gamma_\sigma$ acts faithfully by pre-composition on the set of all morphisms of $\mathcal I(\mathcal S)$ from $\sigma$ to simplices of higher strata.
5. All sets $\operatorname{Hom}_{\mathcal I}(\sigma,\tau)$ are finite. In particular the monodromy groups are finite.
:::

**Proof.**
(1) The quotient has the same nonempty Hom-sets as $\operatorname{Ex}(\mathcal S)$, and $\operatorname{Ex}(\sigma,\tau)\neq\varnothing$ if and only if $\mathcal S(\sigma)\leq\mathcal S(\tau)$: one direction is the basic properties of the exit-path category, the other the existence of exit paths together with paths inside the connected strata.

(2) Every morphism of $\mathcal I(\mathcal S)$ is the class of a morphism of $\operatorname{Ex}(\mathcal S)$, and images of isomorphisms are isomorphisms, so the statement follows from the basic properties of the exit-path category.

(3) The map is surjective, since $\operatorname{inc}\langle(\sigma,\sigma\cup x)\rangle=[x]$, and it is invariant under post-composition with automorphisms of $\tau$. If $\operatorname{inc}(f)=\operatorname{inc}(f')$, then by the remark after the corollary on local incidences as morphisms, $f'=g\circ f$ in $\operatorname{Ex}(\mathcal S)$ for a loop $g$ at $\tau$, so the classes of $f$ and $f'$ lie in one $\operatorname{Aut}_{\mathcal I}(\tau)$-orbit. Finally, $\operatorname{inc}(f\circ n)=\Lambda^T(n)(\operatorname{inc}(f))$ is the monodromy of $n$ applied to $\operatorname{inc}(f)$.

(4) Two loops $n,n'$ at $\sigma$ are identified exactly when $n'\in K_\sigma n$, which gives the first statement; the second is the lemma. If $f\circ n\approx f$ for all $f:\sigma\to\tau$ into higher strata, then $n$ is invisible by definition, so its class is the identity.

(5) By induction from the maximal strata, let the statement hold for all simplices in strata above $S$. For $\tau$ in such a stratum $T$, $\operatorname{Hom}_{\mathcal I}(\sigma,\tau)$ is a union of orbits of the finite group $\Gamma_\tau$, as many as there are elements of $\Lambda_\sigma(T)$, and this set is finite because $\operatorname{lk}_K(\sigma)$ is. Morphisms to other simplices of $T$ are obtained by composing with isomorphisms, so $\Gamma_\sigma$ acts faithfully already on the finite set $\coprod_{T>S}\operatorname{Hom}_{\mathcal I}(\sigma,\sigma_T)$, with one simplex $\sigma_T$ chosen in each $T$. Hence $\Gamma_\sigma$ is finite, and so is $\operatorname{Hom}_{\mathcal I}(\sigma,\sigma')$ for $\sigma'\in S$, being a coset of it. $\square$

So, in a skeleton with one base simplex $\sigma_S$ for each stratum, the incidence category has the strata as objects, the finite monodromy groups $\Gamma_S=\Gamma_{\sigma_S}$ as automorphism groups, and, up to the automorphisms of the target, the local incidences $\Lambda_{\sigma_S}(T)$ as morphisms $S\to T$, permuted by $\Gamma_S$. The holes of a stratum survive only through their effect on incidences. As for the exit-path category, the improper stratum is added as an initial object, giving $\mathcal I^+(\mathcal S)$.

Item (4) characterizes the incidence category: it is the coarsest quotient of the exit-path category by loops.

::: {.proposition name="The coarsest quotient by loops"}
Let $N_\sigma\trianglelefteq\pi_1(\mathcal S(\sigma),\sigma)$ be normal subgroups, compatible with conjugation by paths in strata, such that $f\sim k\circ f$, $k\in N_\tau$, is a congruence on $\operatorname{Ex}(\mathcal S)$. Then $N_\sigma\subseteq K_\sigma$ for all $\sigma$, and equality holds for all $\sigma$ if and only if automorphisms act faithfully on the morphisms to higher strata in the quotient.
:::

**Proof.**
Let $n\in N_\sigma$ and let $f:\sigma\to\tau$ lead to a higher stratum. Since $n\sim\operatorname{id}$ and $\sim$ is a congruence, $f\circ n=k\circ f$ with $k\in N_\tau$, and $N_\tau\subseteq K_\tau$ by induction from the maximal strata. So $n\in K_\sigma$. If equality holds, automorphisms act faithfully by the theorem. Conversely, let them act faithfully, and let $N_\tau=K_\tau$ for all $\tau$ in strata above $\mathcal S(\sigma)$. A loop $n\in K_\sigma$ satisfies $f\circ n\in K_\tau\circ f=N_\tau\circ f$ for all such $f$, so it acts trivially in the quotient, and $n\in N_\sigma$. $\square$

::: {.proposition name="When the incidence category is a poset"}
The following are equivalent:

1. every $\Lambda_\sigma(T)$ with $\mathcal S(\sigma)<T$ has exactly one element, that is, no stratum is locally separated anywhere;
2. a skeleton of $\mathcal I(\mathcal S)$ is the frontier poset $(\mathcal S,\leq)$.
:::

**Proof.**
Let (1) hold. By induction from the maximal strata, all $\Gamma_\tau$ with $\mathcal S(\tau)>\mathcal S(\sigma)$ are trivial, so by item (3) of the theorem $\operatorname{Hom}_{\mathcal I}(\sigma,\tau)$ has exactly one element, and $\Gamma_\sigma$, acting faithfully on such sets, is trivial. So a skeleton has exactly one morphism $S\to T$ when $S\leq T$ and none otherwise. Conversely, if the skeleton is a poset, all automorphism groups are trivial and the bijection of item (3) shows $\lvert\Lambda_{\sigma_S}(T)\rvert=1$; by transport the same holds at every simplex of $S$. $\square$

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
The simplex $\sigma\cup x$ can be deleted from the chain $\sigma\subseteq\sigma\cup x\subseteq\sigma\cup x\cup y$. The local incidence of $(\sigma,\sigma\cup x\cup y)$ is $[x\cup y]$, and $x\cup y$ is the image of $y$ under the restriction map $F_{\sigma\cup x}(R)\to F_\sigma(R)$. $\square$

::: {.theorem name="Incidences out of a simplex"}
Let $\sigma$ be proper with $S=\mathcal S(\sigma)$, and let $X\in\Lambda_\sigma(T)$ and $Y\in\Lambda_\sigma(R)$ with $T,R>S$. The following are equivalent:

1. for some, equivalently every, morphism $f$ out of $\sigma$ with $\operatorname{inc}(f)=X$, there is a morphism $g$ with $\operatorname{inc}(g\circ f)=Y$;
2. some simplex of $X$ is a face of some simplex of $Y$;
3. $X\preceq Y$ in the incidence order of the link partition.

Hence the local incidences at $\sigma$, ordered by "$X$ is followed by $Y$", form the poset $(\pi_0\mathcal S_\sigma,\preceq)$ restricted to the pieces over strata above $S$: the incidences out of $\sigma$ in the incidence category are the incidence structure of the link of $\sigma$.
:::

**Proof.**
Two morphisms with the same local incidence into $T$ differ by an isomorphism of their targets, by the structure theorem, so "some" and "every" agree in (1).

\(2) $\Rightarrow$ (1): if $x\in X$ is a face of $y\in Y$, put $f=\langle(\sigma,\sigma\cup x)\rangle$ and $g=\langle(\sigma\cup x,\sigma\cup y)\rangle$; by the lemma, $\operatorname{inc}(g\circ f)=[y]=Y$.

\(1) $\Rightarrow$ (2): if $T=R$, motion inside $T$ does not change the local incidence, so $Y=X$. Otherwise, by straightening, $f=\langle(\sigma,\sigma\cup x)*\gamma\rangle$ with $x\in X$ and $\gamma$ a path in $T$, and $g=\langle(\tau,\eta')*\beta\rangle$ with $\eta'\in R$ and $\beta$ a path in $R$. The lemma on pushing a path into a higher stratum, applied to $\gamma$ followed by $(\tau,\eta')$, gives $g\circ f=\langle(\sigma,\sigma\cup x,\eta'')*\beta'\rangle=\langle(\sigma,\eta'')*\beta'\rangle$ with $\sigma\cup x\subseteq\eta''\in R$. So $Y=[\eta''\setminus\sigma]$, and $x$ is a face of $\eta''\setminus\sigma\in Y$.

\(2) $\Leftrightarrow$ (3): by the theorem that the local frontier property implies link-regularity, $\pi_0\mathcal S_\sigma$ satisfies the frontier condition, so the generating relation of $\preceq$ is already transitive and equals $\preceq$. $\square$

## Incidence transport

By the structure theorem, the morphisms $\sigma\to\tau$ with local incidence $X$ form one orbit of $\Gamma_\tau$. The orbit may have several elements, which differ by loops in $T=\mathcal S(\tau)$, and we now ask when the link of $\sigma$ knows how many. The incidences that the link can see are the following. Fix $\tau_T\in T$. For $\rho$ with $\mathcal S(\rho)\leq T$ let $H_T(\rho)$ be the set of pairs $(\mu,u)$ with
$$
\rho\subseteq\mu\in T,\qquad u\in\operatorname{Hom}_{\mathcal I}(\mu,\tau_T),
$$
modulo the equivalence relation generated by $(\mu,u)\sim(\mu',u')$ if $\mu\subseteq\mu'$ and $u=u'\circ\langle(\mu,\mu')\rangle$. For $\rho\subseteq\rho'$ there is a map $H_T(\rho')\to H_T(\rho)$, $[\mu,u]\mapsto[\mu,u]$. If one forgets $u$, then $H_T(\sigma)$ becomes $\Lambda_\sigma(T)$ for $\sigma\notin T$, and the map becomes the transport map.

::: {.definition name="Incidence transport"}
A stratum $S$ has the **local incidence transport property** if
$$
H_T(\sigma')\longrightarrow H_T(\sigma)
$$
is bijective for all $\sigma\subseteq\sigma'$ in $S$ and all $T>S$. Let $\mathcal E$ be the transport class of the branch, homology or homotopy level. An **incidence-$\mathcal E$-stratified complex** is a complex with a stratification all of whose strata have the local $\mathcal E$-transport property of [A] and the local incidence transport property.
:::

So $\mathcal E$ says how much of the shape of the branches is preserved along a stratum, and incidence transport says that the incidences are preserved. The second part does not depend on $\mathcal E$, because a loop acts on incidences by permuting them, and incidences are components. The definition uses only morphisms inside strata above $S$.

Incidence transport can be split into branch transport and a condition on loops. For $x\in X\in\Lambda_\sigma(T)$ and $\tau=\sigma\cup x$, let
$$
\Gamma_X\subseteq\Gamma_\tau
$$
be the image of $\pi_1(X,x)$ under $y\mapsto\sigma\cup y$. By the lemma on incidence moves, $\Gamma_X$ fixes the morphism $\langle(\sigma,\sigma\cup x)\rangle$. If $\sigma\subseteq\sigma'$ lie in one stratum and the transport map sends $X'\in\Lambda_{\sigma'}(T)$ to $X\in\Lambda_\sigma(T)$, then at $\tau=\sigma'\cup x$ with $x\in X'$ we have $\Gamma_{X'}\subseteq\Gamma_X$, because $X'$ is embedded in $X$ by the restriction map.

::: {.lemma name="Incidences with their loops"}
Let $\mathcal S(\sigma)=S<T$.

1. $\Gamma_{\tau_T}$ acts on $H_T(\sigma)$ by post-composition. The orbits correspond to the $X\in\Lambda_\sigma(T)$, and the stabilizer of $[\sigma\cup x,u]$ is $u\,\Gamma_X\,u^{-1}$.
2. $S$ has the local incidence transport property if and only if it has the local branch transport property and satisfies the **loop condition**: $\Gamma_{X'}=\Gamma_X$ for all $\sigma\subseteq\sigma'$ in $S$, all $T>S$, and all $X'\in\Lambda_{\sigma'}(T)$ with image $X\in\Lambda_\sigma(T)$.
:::

**Proof.**
(1) The simplices $\mu$ of an equivalence class stay in one component of the simplices of $T$ containing $\sigma$, that is, in one $X$, and any two simplices $\sigma\cup x$, $\sigma\cup y$ of $X$ are joined by a path $\delta$ in $X$, along which $(\sigma\cup y,u)\sim(\sigma\cup x,u\circ\langle\delta\rangle)$. So every class over $X$ is represented over a fixed $\sigma\cup x$, two pairs $(\sigma\cup x,u)$ and $(\sigma\cup x,u')$ are equivalent if and only if $u'=u\circ l$ with $l\in\Gamma_X$, and $\Gamma_{\tau_T}$ acts transitively on the $u$.

(2) The map $H_T(\sigma')\to H_T(\sigma)$ is $\Gamma_{\tau_T}$-equivariant and covers the transport map $\Lambda_{\sigma'}(T)\to\Lambda_\sigma(T)$ on orbits. So if it is bijective, then so is the transport map. Let the transport map be bijective. On the orbit of $X'$ the map is a surjection of transitive sets whose stabilizers at $[\sigma'\cup x,u]$ are $u\Gamma_{X'}u^{-1}\subseteq u\Gamma_Xu^{-1}$, so it is bijective if and only if these are equal. $\square$

So a branch-stratified complex is incidence-$\mathcal E$-stratified if and only if it is $\mathcal E$-stratified and satisfies the loop condition. At the branch level, the first part of the definition follows from the second.

Strata and branches may have homotopy groups in all degrees, but in all of this only components and fundamental groups occur. The reason is that a single incidence has no shape: the incidences at a simplex form a set. Transport along $S$ is a local system of sets, and a local system of sets is determined by the action of loops; spheres of dimension at least two in $S$ cannot act on a set. The same holds for the incidences that enter a given branch.

::: {.proposition name="Incidences depend only on components and loops"}
Let $\mathcal S(\sigma)<T$, and let $E_T(\sigma)$ be the homotopy fibre over $\tau_T$ of the map $F_\sigma(T)\to T$, $x\mapsto\sigma\cup x$.

1. $H_T(\sigma)$ is the quotient of the set of components $\pi_0E_T(\sigma)$ by the group $K_{\tau_T}$ of invisible loops.
2. For $x\in X\in\Lambda_\sigma(T)$ and $\tau_T=\sigma\cup x$ there is an exact sequence
   $$
   \pi_1(X,x)\longrightarrow\pi_1(T,\tau_T)\longrightarrow\pi_0E_T(\sigma)\longrightarrow\Lambda_\sigma(T)\longrightarrow *.
   $$
   So the elements of $H_T(\sigma)$ over $X$ correspond to the cosets $\Gamma_{\tau_T}/\Gamma_X$.

In particular $H_T(\sigma)$ depends only on the set $\Lambda_\sigma(T)$, the group $\Gamma_{\tau_T}$ and its subgroups $\Gamma_X$.
:::

**Proof.**
A point of the homotopy fibre is a simplex $\mu\in T$ containing $\sigma$ together with a path in $T$ from $\mu$ to $\tau_T$. Two points lie in one component if and only if $\mu$ can be moved through cofaces of $\sigma$ in $T$ so that the paths become homotopic. So $\pi_0E_T(\sigma)$ is given by pairs $(\mu,u)$ as in the definition of $H_T(\sigma)$, with $u$ in $\operatorname{Ex}(\mu,\tau_T)$ instead of $\operatorname{Hom}_{\mathcal I}(\mu,\tau_T)=K_{\tau_T}\backslash\operatorname{Ex}(\mu,\tau_T)$. This gives (1). The sequence in (2) is the end of the long exact sequence of the fibration, where $T$ is connected; dividing by $K_{\tau_T}$ gives the cosets, by the lemma. $\square$

The sequence ends here because a morphism is a component of a space of ways to go from $\sigma$ to $\tau_T$. The groups $\pi_k(X)$ and $\pi_k(T)$ with $k\geq2$ enter only the homotopy groups of $E_T(\sigma)$ in positive degrees, that is, the deformations between such ways and not the ways themselves. They matter for the shape of the branches, which is the subject of $\mathcal E$, and would matter for a higher category with spaces of morphisms, but not for the incidence category. This is also why incidence transport is the same condition for every $\mathcal E$, and why homology transport alone does not suffice: homology sees $\pi_1(X)$ only through its abelianization, while the subgroup $\Gamma_X$ may be nonabelian.

::: {.theorem name="Morphisms are local"}
Let $\mathcal S$ have the local incidence transport property. For $\mathcal S(\sigma)<T$,
$$
H_T(\sigma)\longrightarrow\operatorname{Hom}_{\mathcal I}(\sigma,\tau_T),\qquad[\mu,u]\longmapsto u\circ\langle(\sigma,\mu)\rangle,
$$
is a bijection. Equivalently, for every $X\in\Lambda_\sigma(T)$ and $x\in X$, the stabilizer of $\langle(\sigma,\sigma\cup x)\rangle$ in $\Gamma_{\sigma\cup x}$ is exactly $\Gamma_X$.
:::

**Proof.**
The map $e$ of the theorem is well defined, and it is surjective by straightening. Now $H_T$ is a functor on $P_{\leq T}^{\mathrm{op}}$. It inverts the inclusions inside strata below $T$ by incidence transport. For $\rho\in T$ every class has a unique representative $(\rho,u)$, so $H_T(\rho)=\operatorname{Hom}_{\mathcal I}(\rho,\tau_T)$, and inclusions inside $T$ are inverted as well. So $H_T$ extends to $\operatorname{Ex}(\mathcal S)_{\leq T}^{\mathrm{op}}$. For $f\in\operatorname{Ex}(\sigma,\tau_T)$ put $e'(f)=H_T(f)(\operatorname{id})\in H_T(\sigma)$, where $\operatorname{id}\in H_T(\tau_T)=\Gamma_{\tau_T}$. If $k\in K_{\tau_T}$, then $H_T(k)$ is composition with $k$, which is the identity on $\Gamma_{\tau_T}$, so $e'(k\circ f)=e'(f)$, and $e'$ is defined on $\operatorname{Hom}_{\mathcal I}(\sigma,\tau_T)$. If $f=u\circ\langle(\sigma,\mu)\rangle$ with $\mu\in T$, then $H_T(u)(\operatorname{id})=[\mu,u]\in H_T(\mu)$, and its image in $H_T(\sigma)$ is $[\mu,u]$. So $e'\circ e=\operatorname{id}$, and $e$ is injective.

Since $e$ is $\Gamma_{\tau_T}$-equivariant, the stabilizers of $[\sigma\cup x,u]$ and of $u\circ\langle(\sigma,\sigma\cup x)\rangle$ agree; by the lemma the first is $u\Gamma_Xu^{-1}$. $\square$

So under incidence transport the number of morphisms $S\to T$ entering through $X$ is the index $[\Gamma_T:\Gamma_X]$, which can be read off in the link of any simplex of $S$. Without it, $\Gamma_X$ can be smaller at some simplices of $S$ than at others, and then the link of a simplex need not show the true number of morphisms.

::: {.proposition name="Incidence transport and stabilizers"}
$\mathcal S$ has the local incidence transport property if and only if, for all $\sigma$, all $X\in\Lambda_\sigma(T)$ with $T>\mathcal S(\sigma)$ and all $x\in X$, the stabilizer of $\langle(\sigma,\sigma\cup x)\rangle$ in $\Gamma_{\sigma\cup x}$ is $\Gamma_X$.
:::

**Proof.**
One direction is the theorem. For the other, let $\sigma\subseteq\sigma'$ in $S$, let $X'\in\Lambda_{\sigma'}(T)$ have image $X\in\Lambda_\sigma(T)$, and put $\tau=\sigma'\cup x$ with $x\in X'$. Then $\langle(\sigma,\tau)\rangle=\langle(\sigma',\tau)\rangle\circ\langle(\sigma,\sigma')\rangle$, and the last factor is invertible, so both steps into $\tau$ have the same stabilizer in $\Gamma_\tau$. By assumption it is $\Gamma_X$ and $\Gamma_{X'}$, so these are equal. This is the loop condition, and branch transport is assumed throughout the section. $\square$

Thus incidence transport is not only sufficient but necessary for morphisms to be visible in links. Since $\Gamma_X$ is always contained in the stabilizer, it holds in particular if every $\Gamma_\tau$ acts freely on the morphisms from lower strata to $\tau$.

::: {.remark name="The loop condition in other quotients"}
The loop condition can be stated for any quotient by loops as in the proposition on the coarsest quotient, with the images of $\pi_1(X')$ and $\pi_1(X)$ in $\pi_1(T)/N_T$ in place of $\Gamma_{X'}$ and $\Gamma_X$. If it holds for one quotient, it holds for every further one, since equal images stay equal. So the incidence category, being the coarsest, is where it is easiest to satisfy: if it fails there, it fails in all these quotients, including the exit-path category itself.

The loop condition and the faithfulness of automorphisms are thus different properties, although both concern the loops of $T$ that have been kept. Faithfulness looks from $T$ to higher strata and holds in the incidence category by construction. The loop condition looks at $T$ from lower strata and can fail there, as an example below shows. Conversely, for the collar in the examples at the end of this section the loop condition holds in the exit-path category, by local homotopy transport, but automorphisms do not act faithfully there: the open annulus is maximal and has nontrivial loops.
:::

## When incidence transport holds

::: {.proposition name="Sufficient conditions"}
A branch-stratified complex has the local incidence transport property in each of the following cases.

1. It has the local homotopy transport property.
2. It has the local homology transport property, and all monodromy groups are nilpotent, for instance abelian or $p$-groups.
3. It has the local homology transport property, and $\dim K\leq2$, or $\dim K\leq3$ and the link of every vertex embeds in the $2$-sphere, for instance if $|K|$ is a $3$-manifold with or without boundary.
:::

**Proof.**
We verify the loop condition. Let $X'\to X$ be as there, with $X$ a local incidence of $T$.

(1) $X'\to X$ is a homotopy equivalence of connected posets, so it is surjective on $\pi_1$.

(2) $H_1(X')\to H_1(X)$ is surjective, and the abelianization of $\Gamma_X$ is a quotient of $H_1(X)$. Hence $\Gamma_{X'}[\Gamma_X,\Gamma_X]=\Gamma_X$. As a subgroup of a nilpotent group, $\Gamma_X$ is nilpotent, and in a finite nilpotent group the commutator subgroup lies in every maximal subgroup. So $\Gamma_{X'}$ lies in no maximal subgroup, that is, $\Gamma_{X'}=\Gamma_X$.

(3) We show that $X'\to X$ is a homotopy equivalence. On order complexes it is the inclusion of a subcomplex. If $\dim K\leq2$, or if $\sigma$ is not a vertex, these are finite connected graphs. A connected subgraph of a connected graph with the same $H_1$ is obtained by removing trees, each attached at one point, so the inclusion is a homotopy equivalence. If $\sigma$ is a vertex and its link embeds in the $2$-sphere, then $X'\subseteq X$ are connected subcomplexes of a triangulated $2$-sphere. If $X$ is the whole sphere, then so is $X'$, because $H_2(X')\cong H_2(X)$. Otherwise choose regular neighborhoods $N'\subset\operatorname{int}N$ of $X'$ and $X$, which are compact connected planar surfaces with $H_*(N,N')=0$. Let $D$ be one of the disks into which $N'$ divides the rest of the sphere. Every component of $N\cap D$ meets $\partial D$, since $N$ is connected, so $N\cap D$ is a connected planar surface, and by excision its homology relative to $\partial D$ vanishes. Hence it is an annulus, and $N$ retracts to $N'$. $\square$

So at the homotopy level the definition of an incidence-$\mathcal E$-stratified complex adds nothing to [A]. At the homology level, if all monodromy groups have order at most two, as in all examples below, homology transport suffices. In general it does not: a homology isomorphism need not be surjective on fundamental groups, and the difference can be visible.

::: {.example name="Homology transport without incidence transport"}
Let $X'$ be the wedge of two circles $a,m$, and let $X$ be obtained from $X'$ by adding a circle $t$ and a disk attached along $tmt^{-1}at$. The permutations
$$
a=(0\,1\,2\,3\,4),\qquad m=(1\,2\,4\,3),\qquad t:\ 0\mapsto3,\ 1\mapsto4,\ 2\mapsto0,\ 3\mapsto2,\ 4\mapsto1
$$
satisfy $tmt^{-1}at=1$. They define coverings $\widetilde X\to X$ and $\widetilde X'\to X'$ with five sheets. The subgroup generated by $a$ and $m$ is the group $F_{20}$ of affine maps of $\mathbb Z/5$, of order $20$, while $a,m,t$ generate $S_5$.

The inclusion $X'\to X$ is a homology isomorphism, since the only additional cells are $t$ and the disk, and the total exponent of $t$ in $tmt^{-1}at$ is $1$. So is $\widetilde X'\to\widetilde X$: here the boundary map on the additional cells is a $5\times5$ integer matrix, whose determinant is $\pm1$.

Let $L$ be the mapping cylinder of $\widetilde X\to X$, let $L'\subset L$ be that of $\widetilde X'\to X'$, and
$$
K=v*(L\cup w*L')
$$
with new vertices $v,w$, suitably triangulated. The strata are $S=\{v,w,vw\}$, then $T$, consisting of the other simplices whose vertices outside $\{v,w\}$ lie in $X$, and $R$, the rest. Along $v\subset vw$ the fibres are, up to homotopy, $X'\to X$ for $T$, $\widetilde X'\to\widetilde X$ for $R$, and $L'\to L$ for $\{T,R\}$, all of them homology isomorphisms. At a simplex of $T$, the stratum $R$ has five local incidences, permuted by the monodromy of the covering, so $\Gamma_T\cong S_5$. There is one local incidence of $T$ at $v$ and one at $vw$, but
$$
\Gamma_X=S_5\ \text{ at }v,\qquad\Gamma_{X'}=F_{20}\ \text{ at }vw .
$$
So $K$ is homologically stratified, but the loop condition fails, and with it incidence transport. From the link of $vw$ one would expect $[S_5:F_{20}]=6$ morphisms $S\to T$, but there is only one, because the missing loops become available at $v$. We checked this example by computer on a triangulation with $6559$ simplices (`experiments/homology_vs_loops.py`): it is a stratification, homology transport holds, and the loop condition fails.
:::

Conversely, incidence transport does not imply homology transport, since it is the same as branch transport when all monodromy groups are trivial, for instance for the ball with a pinched cavity of [A]. So homology transport and incidence transport are independent refinements of branch transport, and a homology-level theory of incidences needs both.

## Computing the incidence category

For finite $K$ incidence transport and the monodromy groups are computed along the recursion that defines them. When a stratum $S$ is reached, $\Gamma_T$ is known for every $T>S$ as a finite permutation group, together with the permutation given by each inclusion inside $T$. For a local incidence $X$ of $T$, a spanning tree and the remaining inclusions give generators of $\Gamma_X$. The loop condition compares two such subgroups, one contained in the other. If it holds, the sets $H_T(\sigma)$ give the morphisms out of $\sigma$, and a spanning tree of $S$ and its remaining inclusions give generators of $\Gamma_S$ as permutations of them. Together with the finite test of homology transport in [A], the incidence-$\mathcal E$-stratified complexes of the branch and homology levels can be recognized by a finite computation, unlike those of the homotopy level, which cannot be recognized by an algorithm in general, by [A].

A complex that lacks the property can be refined until it has it, by the algorithm of [A]: starting from the maximal strata, one repeatedly takes a stratum $S$ all of whose strata above have the property, splits off the set of its **bad** simplices, those $\sigma$ for which the condition fails for some $\sigma'\supsetneq\sigma$ in $S$, and passes to the coarsest stratification with connected strata refining the result. The proof of termination and correctness in [A] applies without change, since a step does not affect the strata above $S$. That the output is the coarsest refinement needs an argument, because refining a stratum changes its monodromy group.

::: {.lemma name="Refinement and invisible loops"}
Let $\mathcal Q$ refine $\mathcal S$, both branch-stratified with connected strata. Then an invisible loop of $\mathcal Q$ is an invisible loop of $\mathcal S$, and $\operatorname{Ex}(\mathcal Q)\to\operatorname{Ex}(\mathcal S)$ induces a functor $\mathcal I(\mathcal Q)\to\mathcal I(\mathcal S)$.
:::

**Proof.**
The inclusions inside strata of $\mathcal Q$ are inside strata of $\mathcal S$, which gives the functor on exit-path categories. We argue by induction from the maximal strata of $\mathcal S$. Let $n$ be a loop at $\mu$ that is invisible for $\mathcal Q$, and let $f:\mu\to\nu$ be a morphism of $\operatorname{Ex}(\mathcal S)$ into a higher stratum. By straightening, $f=\beta\circ\langle(\mu,\nu')\rangle$ with $\beta$ inside the stratum of $\nu$. The stratum of $\nu'$ in $\mathcal Q$ is higher than that of $\mu$, so $\langle(\mu,\nu')\rangle\circ n=k\circ\langle(\mu,\nu')\rangle$ with $k$ invisible for $\mathcal Q$, hence for $\mathcal S$ by induction. So $f\circ n=(\beta k\beta^{-1})\circ f$, and $n$ is invisible for $\mathcal S$. The second statement follows. $\square$

::: {.proposition name="Bad pairs must be separated"}
Let $\mathcal S$ be a stratification with connected strata, $S\in\mathcal S$, and let all strata above $S$ have the local branch transport property. Let $\mathcal Q$ be a refinement of $\mathcal S$ with connected strata and the local incidence transport property. If $\sigma\subseteq\sigma'$ lie in $S$ and in one stratum of $\mathcal Q$, then $H_T(\sigma')\to H_T(\sigma)$, formed in $\mathcal S$, is bijective for every $T>S$.
:::

**Proof.**
The sets $H_T$ and the lemma above involve only strata of $\mathcal S$ above $S$, so they are defined. Let $T_i$ be the strata of $\mathcal Q$ contained in $T$, and let $M_i(\sigma)$ be the set of pairs $(\mu,u)$ as in the definition of $H_T(\sigma)$, but with $\mu\in T_i$ and with the relation generated by inclusions inside $T_i$. As in the lemma on incidences with their loops, $\Gamma_{\tau_T}$ acts on $M_i(\sigma)$, the orbits correspond to the local incidences $Y$ of $T_i$ at $\sigma$ in $\mathcal Q$, and the stabilizers are conjugate to the image of $\pi_1(Y)$ in $\Gamma_{\tau_T}$, which by the previous lemma is an image of $\Gamma_Y$. By incidence transport for $\mathcal Q$, in the form of branch transport and the loop condition, $M_i(\sigma')\to M_i(\sigma)$ is therefore bijective. The same holds for $M_j(\eta')\to M_j(\eta)$ if $\eta\subseteq\eta'$ lie in one stratum of $\mathcal Q$ below $T_j$.

$H_T(\sigma)$ is the quotient of $\coprod_iM_i(\sigma)$ by the relations $(\eta,u'\circ\langle(\eta,\eta')\rangle)\sim(\eta',u')$ for $\eta\subset\eta'$ in different $T_i,T_j$ with $\sigma\subseteq\eta$. It remains to show that each such relation is the image of one at $\sigma'$. Let $c\in M_i(\sigma)$ be the class of $(\eta,u'\circ\langle(\eta,\eta')\rangle)$ and $d\in M_j(\sigma)$ that of $(\eta',u')$. Since $M_i(\sigma')\to M_i(\sigma)$ is surjective, $c$ has a representative $(\eta_0,u_0)$ with $\sigma'\subseteq\eta_0$, joined to the given one by a path $\eta=\rho_0,\dots,\rho_m=\eta_0$ in $T_i$ through cofaces of $\sigma$, along which the second components are transported. Along this path the bijections between the sets $M_j(\rho_l)$ carry the class of $(\eta',u')$ to the class of some $(\eta_0',u_0')$ with $\eta_0\subset\eta_0'\in T_j$. These bijections are induced by the identity on pairs, so the class in $M_j(\sigma)$ does not change and is $d$; and they are compatible with $(\eta',u')\mapsto u'\circ\langle(\rho_l,\eta')\rangle$, so $u_0=u_0'\circ\langle(\eta_0,\eta_0')\rangle$. This is a relation at $\sigma'$ with image $c\sim d$. $\square$

::: {.theorem name="Coarsest refinements"}
Let $K$ be finite, and let $\mathcal E$ be the transport class of the branch, homology or homotopy level. Every partition of the proper simplices of $K$ has a coarsest refinement with connected strata that makes $K$ an incidence-$\mathcal E$-stratified complex. It is the output of the algorithm, which is effective at the branch and homology levels.
:::

**Proof.**
The output is such a refinement. Let $\mathcal Q$ be another one. We show that $\mathcal Q$ refines every state $\mathcal S$ of the algorithm, as in the theorem on coarsest connected refinements in [A]. Suppose a step splits the stratum $S$, and call a pair $\sigma\subsetneq\sigma'$ in $S$ bad if it violates $\mathcal E$-transport, or if $H_T(\sigma')\to H_T(\sigma)$ is not bijective for some $T>S$. The proof in [A] rests on three facts. First, a face in $S$ of a bad simplex is bad; this holds for $\mathcal E$ and for bijections, by cancellation. Second, a pair in one stratum of $\mathcal Q$ is not bad in $\mathcal S$; this is shown in [A] for $\mathcal E$-transport and in the proposition for $H_T$. Third, it follows from the second fact, closure under composition and left cancellation that a coface of a bad simplex in the same stratum of $\mathcal Q$ is bad (*the lemma that badness rises*); a bad simplex violates one of the two conditions, and the argument applies to this one. So a stratum of $\mathcal Q$ that meets the bad set of $S$ is contained in it, and $\mathcal Q$ refines the next state. $\square$

## Chains of morphisms

Monodromy makes it impossible to name the local incidences consistently along a stratum: transporting a name around a loop may change it. It is therefore not obvious which simplices realize a given chain $S_0\to S_1\to\cdots\to S_n$ of morphisms between strata, or when two chains of simplices, starting at different places, realize the same one. Incidence transport gives a complete answer.

::: {.definition name="Nested chains and ladders"}
Let $s=(S_0<S_1<\cdots<S_n)$ be a sequence of strata.

1. $N(s)$ is the poset of **nested chains** $\mu=(\mu_0\subsetneq\cdots\subsetneq\mu_n)$ with $\mu_i\in S_i$, ordered by $\mu\leq\mu'$ if $\mu_i\subseteq\mu'_i$ for all $i$. The simplex $\mu_0$ is the **foot** of $\mu$.
2. A **ladder** between two chains of morphisms $\sigma_0\xrightarrow{f_1}\cdots\xrightarrow{f_n}\sigma_n$ and $\sigma_0'\xrightarrow{f_1'}\cdots\xrightarrow{f_n'}\sigma_n'$ over $s$ is a family of isomorphisms $a_i:\sigma_i\to\sigma'_i$ with $f_i'\circ a_{i-1}=a_i\circ f_i$ for all $i$.
:::

A nested chain is regarded as the chain of the morphisms $\langle(\mu_{i-1},\mu_i)\rangle$. If $\mu\leq\mu'$, the inclusions $\mu_i\subseteq\mu_i'$ form a ladder, so a path in $N(s)$ gives a ladder between its ends.

::: {.lemma name="Moving the foot"}
Let $\mu\in N(s)$.

1. Every path in $S_0$ starting at $\mu_0$ is the path of feet of a path in $N(s)$ starting at $\mu$, up to repetitions.
2. Let $X$ be the local incidence of $S_1$ at $\mu_0$ containing $\mu_1\setminus\mu_0$. Every path in $S_1$ starting at $\mu_1$ through simplices $\mu_0\cup x$, $x\in X$, is the path of second entries of a path in $N(s)$ starting at $\mu$ with constant foot, up to repetitions.
:::

**Proof.**
By induction on $n$; for $n=0$ there is nothing to show. (2) is (1) for the chain $(\mu_1,\dots,\mu_n)$, since all simplices that occur contain $\mu_0$. For (1) it suffices to treat one step from $\mu_0$ to a comparable $\rho\in S_0$. If $\rho\subset\mu_0$, replace $\mu_0$ by $\rho$. If $\mu_0\subset\rho$, transport is surjective on components, so there is $\eta\in S_1$ with $\rho\subseteq\eta$ such that $\eta\setminus\mu_0$ and $\mu_1\setminus\mu_0$ lie in one local incidence $X$ at $\mu_0$. By (2) there is a path in $N(s)$ with constant foot from $\mu$ to some $(\mu_0,\eta,\dots)$, and there the foot may be replaced by $\rho$. $\square$

::: {.theorem name="Chains of morphisms are nested chains"}
Let $s=(S_0<\cdots<S_n)$.

1. Every chain of morphisms $\sigma_0\to\cdots\to\sigma_n$ of $\mathcal I(\mathcal S)$ over $s$ is joined to a nested chain with foot $\sigma_0$ by a ladder with $a_0=\operatorname{id}$.
2. If $\mathcal S$ has the local incidence transport property, every ladder in $\mathcal I(\mathcal S)$ between two nested chains is given by a path in $N(s)$.

Hence, under incidence transport, chains of morphisms over $s$ up to isomorphism correspond to the components of $N(s)$, and the automorphisms of a nested chain $\mu$ are the images of $\pi_1(N(s),\mu)$.
:::

**Proof.**
(1) By straightening, $f_1=\beta\circ\langle(\sigma_0,\mu_1)\rangle$ with $\beta:\mu_1\to\sigma_1$ inside $S_1$. Replace $\sigma_1$ by $\mu_1$ and $f_2$ by $f_2\circ\beta$, and continue with $f_2\circ\beta$.

(2) Let $(a_i)$ be a ladder from $\mu$ to $\mu'$. Represent $a_0$ by a path in $S_0$ and lift it to a path in $N(s)$ from $\mu$ to a nested chain with foot $\mu_0'$, by the lemma. Dividing by its ladder, we may assume $\mu_0=\mu_0'$ and $a_0=\operatorname{id}$. Then $a_1\circ\langle(\mu_0,\mu_1)\rangle=\langle(\mu_0,\mu'_1)\rangle$, so $\mu_1$ and $\mu_1'$ belong to one local incidence $X$ at $\mu_0$. Lifting a path in $X$ and dividing again, we may assume $\mu_1=\mu_1'$. Now $a_1$ fixes $\langle(\mu_0,\mu_1)\rangle$, so by the theorem that morphisms are local it lies in $\Gamma_X$ and is given by a loop in $X$. Lifting this loop with constant foot and dividing once more, we may assume $a_1=\operatorname{id}$. Continue in the same way with $a_2$, moving only $\mu_2,\dots,\mu_n$, and so on. $\square$

For $n=1$ and a fixed foot this is the correspondence between morphisms and local incidences. For larger $n$ a component of $N(s)$ contains more than a sequence of local incidences at the foot; see the Möbius band in the $3$-sphere below.

## The bounded incidence category

An abstract polytope is a bounded poset: the empty face lies below every face and the polytope itself lies above every face. We now bound the incidence category in the same way and read off its local pieces: coslices, slices and intervals.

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

In the realization, $|CK|$ is the cone on $|K|$, and $|\mathbb U|^\circ=|CK|\setminus|K|$ is the open cone, a neighborhood of the apex that touches every point of $|K|$. If $K$ is infinite, $CK$ is not locally finite at $u$; we therefore state the following for finite $K$, and use $\widehat{\mathcal I}(\mathcal S)$ as a formal construction otherwise.

::: {.proposition name="The universe is a cone point"}
Let $K$ be finite.

1. $C\mathcal S$ is a combinatorial stratification of $CK$ with connected strata; its frontier order is that of $\mathcal S$ with $\mathbb U$ added as greatest element.
2. $C\mathcal S$ has the local branch, homology or homotopy transport property if $\mathcal S$ does, and likewise the local incidence transport property.
3. $\mathcal I(\mathcal S)$ is the full subcategory of $\mathcal I(C\mathcal S)$ on the proper simplices of $K$, with the same monodromy groups. For every proper $\sigma\in K$ and every $\eta\in\mathbb U$ there is exactly one morphism $\sigma\to\eta$ in $\mathcal I(C\mathcal S)$, and there is none from $\eta$ to $\sigma$.

Consequently, a skeleton of $\mathcal I^+(C\mathcal S)$ is a skeleton of $\widehat{\mathcal I}(\mathcal S)$, with the stratum $\mathbb U$ of the cone as the universe.
:::

**Proof.**
(1) Every simplex of $\mathbb U$ contains $u$, so $\mathbb U$ has the least element $\{u\}$ and is connected; its closure is all of $CK$, and the closure of a stratum $S\in\mathcal S$ is unchanged and does not meet $\mathbb U$. Hence the frontier condition holds, the strata of $\mathcal S$ keep their order, and $S<\mathbb U$ for all $S$.

(2) Let $\sigma\in K$ be proper. Its link in the cone is $\operatorname{lk}_{CK}(\sigma)=\operatorname{lk}_K(\sigma)*\{u\}$, and $C\mathcal S(\sigma\cup\tau)=\mathcal S(\sigma\cup\tau)$, $C\mathcal S(\sigma\cup\tau\cup\{u\})=\mathbb U$ for $\tau\in\operatorname{lk}_K(\sigma)$. So for $T\in\mathcal S$ the fibre of $T$ at $\sigma$ and the restriction maps are those of $\mathcal S$, and the fibre of $\mathbb U$,
$$
F_\sigma(\mathbb U)=\{\tau\cup\{u\}\mid\tau\in\operatorname{lk}_K(\sigma)\},
$$
has the least element $\{u\}$ and is contractible. Transport maps between contractible fibres are homotopy equivalences, and bijective on components. This proves the branch and homotopy levels, which are tested one stratum at a time.

At the homology level, let $\mathcal U$ be a chain of strata of $C\mathcal S$ above $\mathcal S(\sigma)$. If $\mathbb U\notin\mathcal U$, the restriction maps over $\mathcal U$ are those of $\mathcal S$. If $\mathbb U\in\mathcal U$, then $F_\sigma(\mathcal U)$ is contractible: it contains $\tau\cup\{u\}$ for each of its elements $\tau$, since $F_\sigma(\mathbb U)\subseteq F_\sigma(\mathcal U)$, and
$$
\tau\;\subseteq\;\tau\cup\{u\}\;\supseteq\;\{u\}
$$
contracts it to $\{u\}$, as $\tau\mapsto\tau\cup\{u\}$ is order-preserving. So the restriction maps over $\mathcal U$ are maps between contractible posets, hence homology isomorphisms. For the stratum $\mathbb U$ there is nothing to check, since no stratum lies above it.

(3) The proper simplices of $K$ form the down-set of $C\mathcal S$ consisting of the strata of $\mathcal S$, so by the basic properties of the exit-path category, $\operatorname{Ex}(\mathcal S)$ is the full subcategory of $\operatorname{Ex}(C\mathcal S)$ on them. The poset $\mathbb U$ has a least element, so $\pi_1(\mathbb U)$ and $\operatorname{Aut}(\eta)$ are trivial for $\eta\in\mathbb U$. By the corollary on local incidences as morphisms, $\operatorname{Ex}(\sigma,\eta)$ is an orbit of $\pi_1(\mathbb U,\eta)$ for each element of $\Lambda_\sigma(\mathbb U)$, and by (2) this set is a point. So there is exactly one morphism $\sigma\to\eta$, already in the exit-path category. It is fixed by every loop at $\sigma$, so the morphisms into $\mathbb U$ put no condition on invisible loops, and by induction from the maximal strata of $\mathcal S$ the invisible loops at $\sigma$ are the same for $\mathcal S$ and $C\mathcal S$. Hence $\mathcal I(\mathcal S)$ is a full subcategory with the same monodromy groups; $\operatorname{Hom}(\eta,\sigma)$ is empty, since $\mathbb U\not\leq\mathcal S(\sigma)$. This also gives incidence transport in (2): the sets $H_T$ are unchanged for $T\in\mathcal S$, and $H_{\mathbb U}(\sigma)$ is a point, because $\Lambda_\sigma(\mathbb U)$ is a point and $\Gamma_{\mathbb U}$ is trivial. $\square$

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

If $\mathcal C=\widehat{\mathcal I}(\mathcal S)$ and $g:f\to f'$, $g':f'\to f$ are morphisms of the coslice, then the targets of $f$ and $f'$ lie in one stratum, $g$ is invertible in $\mathcal C$, and $g^{-1}$ is its inverse in the coslice. So the coslice is directed. We first describe its underlying poset, and then the whole coslice. For a proper simplex $\sigma$ with $S=\mathcal S(\sigma)$, write
$$
\operatorname{lk}_{>S}(\sigma)=\{\tau\in\operatorname{lk}_K(\sigma)\setminus\{\varnothing\}\mid\mathcal S(\sigma\cup\tau)>S\}
$$
for the part of the link lying in strata above $S$; it is an up-set of the link, and its pieces in $\pi_0\mathcal S_\sigma$ are the local incidences $\Lambda_\sigma(T)$, $T>S$.

::: {.theorem name="Underlying posets of coslices"}
Let $\sigma$ be a proper simplex with $S=\mathcal S(\sigma)$. Then
$$
\lfloor\sigma/\widehat{\mathcal I}(\mathcal S)\rfloor\;\cong\;\Phi(\sigma)\sqcup\{\mathbb U\},
$$
where $\Phi(\sigma)=\{*_S\}\sqcup\coprod_{T>S}\Lambda_\sigma(T)$ is ordered by the incidence order $\preceq$ of the link partition on the local incidences, $*_S$ is least and $\mathbb U$ is greatest. In other words, the underlying poset of the coslice is the poset of pieces of $\operatorname{lk}_{>S}(\sigma)$, with a least element for $\sigma$'s own stratum and a greatest element adjoined. For the improper stratum, $\varnothing/\widehat{\mathcal I}(\mathcal S)=\widehat{\mathcal I}(\mathcal S)$.
:::

**Proof.**
Send an object $f:\sigma\to\tau$ with $\tau$ proper to $\operatorname{inc}(f)$ if $\mathcal S(\tau)>S$ and to $*_S$ if $\mathcal S(\tau)=S$, and send $\sigma\to\mathbb U$ to $\mathbb U$.

Isomorphism classes. If $\mathcal S(\tau)=S$, then $f$ is invertible and $f:\operatorname{id}_\sigma\to f$ is an isomorphism of the coslice, so all such objects form the class of $\operatorname{id}_\sigma$. If $\mathcal S(\tau)=T>S$, then $f\cong f'$ in the coslice exactly when $f'=a\circ f$ for an isomorphism $a$, and by the structure theorem of the incidence category this happens exactly when $\operatorname{inc}(f)=\operatorname{inc}(f')$. Every local incidence occurs, as $\operatorname{inc}\langle(\sigma,\sigma\cup x)\rangle=[x]$. So the classes correspond to $\Phi(\sigma)\sqcup\{\mathbb U\}$.

Order. The class of $\operatorname{id}_\sigma$ is least and $\sigma\to\mathbb U$ is terminal in the coslice. For $f$ and $f'$ with $\operatorname{inc}(f)=X$ and $\operatorname{inc}(f')=Y$, there is a morphism $f\to f'$ if and only if $X\preceq Y$: if $g\circ f=f'$, this is the theorem on incidences out of a simplex; conversely, that theorem gives $g$ with $\operatorname{inc}(g\circ f)=Y$, so $f'=a\circ g\circ f$ for an isomorphism $a$, and $a\circ g:f\to f'$. $\square$

This holds for every branch-stratified complex. The coslice remembers more than its underlying poset: the automorphisms of an object $f:\sigma\to\tau$ are the stabilizer of $f$ in $\Gamma_\tau$. Under incidence transport these are the monodromy groups of the link. The link $\operatorname{lk}_K(\sigma)$ is itself a branch-stratified complex with connected strata, by heredity. Write $\mathcal I(\operatorname{lk}_{>S}(\sigma))$ for the full subcategory of its incidence category $\mathcal I(\pi_0\mathcal S_\sigma)$ on the simplices of $\operatorname{lk}_{>S}(\sigma)$, and $(\sigma/\mathcal I(\mathcal S))_{>S}$ for the full subcategory of the coslice on the morphisms into strata above $S$.

::: {.theorem name="Coslices are links"}
Let $\mathcal S$ have the local incidence transport property, and let $\sigma$ be a proper simplex with $S=\mathcal S(\sigma)$. Then the strata of the link in $\operatorname{lk}_{>S}(\sigma)$ have the local incidence transport property, and $x\mapsto\langle(\sigma,\sigma\cup x)\rangle$ induces an equivalence of categories
$$
\mathcal I(\operatorname{lk}_{>S}(\sigma))\;\simeq\;(\sigma/\mathcal I(\mathcal S))_{>S}.
$$
:::

**Proof.**
The link is branch-stratified by heredity, so for its incidence transport we have to show the loop condition. The isomorphism $x\mapsto\sigma\cup x$ of the link with $U_\sigma$ sends exit paths in $\operatorname{lk}_{>S}(\sigma)$ to exit paths, since each piece $X\in\Lambda_\sigma(T)$ goes into $T$. So it induces a functor $j$ from the exit-path category of $\operatorname{lk}_{>S}(\sigma)$ to $\operatorname{Ex}(\mathcal S)$. We write $K^\sigma$ and $\Gamma^\sigma$ for the invisible loops and monodromy groups of the link.

*Claim.* Let $X\in\Lambda_\sigma(T)$ and $x\in X$.

(a) A loop $n$ in $X$ at $x$ lies in $K^\sigma_x$ if and only if $j(n)\in K_{\sigma\cup x}$. So $j$ induces an isomorphism $\Gamma^\sigma_x\cong\Gamma_X\subseteq\Gamma_{\sigma\cup x}$.

(b) $X$ satisfies the loop condition in the link.

(c) $j$ induces injections $\operatorname{Hom}_{\mathcal I(\operatorname{lk})}(x,y)\to\operatorname{Hom}_{\mathcal I(\mathcal S)}(\sigma\cup x,\sigma\cup y)$ for all $y\in\operatorname{lk}_{>S}(\sigma)$.

We prove the claim by induction from the maximal pieces; let it hold for all pieces $Y\succ X$, say $Y\in\Lambda_\sigma(R)$. The local incidences of $Y$ at $x$ are the $Z\in\Lambda_{\sigma\cup x}(R)$ that are sent into $Y$ by restriction. By (a) for $Y$, the image of $\pi_1(Z)$ in $\Gamma^\sigma_Y$ is mapped isomorphically onto $\Gamma_Z\subseteq\Gamma_R$, taken at a simplex $\sigma\cup x\cup z$, $z\in Z$. So the loop condition for $T$ and $R$ gives the loop condition for $X$ and $Y$, which is (b).

For (c) with $y\in Y$, the map is well defined by (a) for $Y$. Let $h,h'$ be morphisms $x\to y$ of the link with $j(h)=j(h')$ in $\mathcal I(\mathcal S)$. By straightening in the link, $h=u\circ\langle(x,x\cup z)\rangle$ and $h'=u'\circ\langle(x,x\cup z')\rangle$ with $u,u'$ inside $Y$. As $j(h)$ and $j(h')$ have the same local incidence, $z$ and $z'$ lie in one $Z$, and changing $u'$ by a path in $Z$ we may assume $z=z'$. Then $j(u'^{-1}u)$ fixes $\langle(\sigma\cup x,\sigma\cup x\cup z)\rangle$, so it lies in $\Gamma_Z$ by the theorem that morphisms are local. By (a) for $Y$, $u'^{-1}u$ is the class of a loop in $Z$, which fixes $\langle(x,x\cup z)\rangle$. So $h=h'$.

For (a), let $j(n)$ be invisible. Then $j(h\circ n)=j(h)$ for every $h:x\to y$ into a higher piece, so $h\circ n=h$ in $\mathcal I(\operatorname{lk})$ by (c), and $n$ is invisible. Conversely, let $n$ be invisible in the link, and let $f:\sigma\cup x\to\tau$ be a morphism into a stratum $R>T$. By straightening, $f=\beta\circ j(e)$ with $e=\langle(x,x\cup z)\rangle$ and $\beta$ inside $R$. As $e\circ n=e$ in $\mathcal I(\operatorname{lk})$, we get $f\circ j(n)=f$ in $\mathcal I(\mathcal S)$. So $j(n)$ is invisible. Finally, (c) for $y\in X$ follows from (a). This proves the claim.

Now $x\mapsto f_x=\langle(\sigma,\sigma\cup x)\rangle$, $h\mapsto j(h)$ is a functor into the coslice: for a step $x\subseteq y$ or its inverse inside a piece, $j(h)\circ f_x=f_y$ because $\sigma\cup x$, respectively $\sigma\cup y$, can be deleted. It is faithful by (c). It is essentially surjective by straightening: every $f$ out of $\sigma$ into a higher stratum is $\beta\circ f_x$ with $\beta$ invertible. It is full: let $h:\sigma\cup x\to\sigma\cup y$ with $h\circ f_x=f_y$. If $h$ goes from $T$ to a higher stratum, write $h=\beta\circ j\langle(x,x\cup z)\rangle$ with $\beta$ inside that stratum; then $\beta\circ f_{x\cup z}=f_y$, and it suffices to treat $\beta$. So let $h$ lie inside $T$. Then $x$ and $y$ lie in one local incidence $X$. Let $c$ be a path in $X$ from $x$ to $y$. Now $j(c)^{-1}h$ fixes $f_x$, so it lies in $\Gamma_X$ and is the image of a loop in $X$, and $h$ is the image of a path in $X$. $\square$

Since $\mathcal E$-transport passes to links by [A], the strata of $\operatorname{lk}_{>S}(\sigma)$ are again as in the definition of an incidence-$\mathcal E$-stratified complex if those of $\mathcal S$ are.

This is the counterpart of the co-face $F_n/F$ of a face $F$ of a polytope, which is the vertex figure when $F$ is a vertex, and which is again a polytope. For the improper stratum there is nothing to prove, and for $\mathbb U$ one adjoins a terminal object on both sides. In the example of homology transport without incidence transport the theorem fails: at $vw$ the piece over $T$ has the monodromy group $F_{20}$ in the link, and $S_5$ in the coslice.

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

(2) A morphism $k:(g,h)\to(g',h')$ satisfies $k\circ g=g'$, so $[g]\leq[g']$, and $[g]\leq[\varphi]$ because $h\circ g=\varphi$. For surjectivity, let $X\leq[\varphi]$ and choose $g$ with $[g]=X$. By the theorem on underlying posets of coslices there is $h'$ with $[h'\circ g]=[\varphi]$, so $\varphi=a\circ h'\circ g$ for an isomorphism $a$, and $(g,a\circ h')$ is a factorization of $\varphi$ over $X$. $\square$

The surjection in (2) need not be injective: a factorization through $X$ also records which way the second leg enters $\tau$'s stratum. This is where the category keeps more than the posets of its links.

## Regular cell complexes

The polytopes themselves, and more generally regular CW complexes, are exactly the case in which nothing beyond the poset is left.

::: {.proposition name="Regular cell complexes"}
Let $K$ be a finite simplicial complex in which a family of subcomplexes, the closed cells, is given such that every closed cell is a PL ball whose boundary sphere is a union of closed cells, and let $\mathcal S$ be the partition into the open cells. Then $\mathcal S$ has the local homotopy transport property, every $\Lambda_\sigma(T)$ with $\mathcal S(\sigma)<T$ is a point, and all monodromy groups are trivial. Hence $\widehat{\mathcal I}(\mathcal S)$ is equivalent to the bounded face poset $\widehat{\mathcal S}$ of the regular CW complex. In particular, if $K$ triangulates the boundary of a convex polytope $P$ with every face a subcomplex, then $\widehat{\mathcal I}(\mathcal S)$ is equivalent to the face lattice of $P$.
:::

**Proof.**
The closure of an open cell $T$ is the closed cell $\overline T$, by hypothesis, so the frontier condition holds. Let $\sigma$ be a proper simplex in an open cell $S<T$, so that $\sigma\subseteq\partial\overline T$. The link of $\sigma$ in the PL ball $\overline T$ is a PL ball $B$ whose boundary is the link of $\sigma$ in $\partial\overline T$, and the fibre $F_\sigma(T)$ is the poset of simplices of $B$ not in $\partial B$. The order complex of this poset is a deformation retract of $|B|\setminus|\partial B|$, an open ball, so every fibre is contractible. Transport maps between contractible fibres are homotopy equivalences, every $\Lambda_\sigma(T)$ is a point, and the open cells are open balls, so the monodromy groups are trivial. By the proposition on when the incidence category is a poset, a skeleton of $\mathcal I(\mathcal S)$ is the frontier poset, which for a regular CW complex is the face poset. For the polytope, $\mathbb U$ is $P$ itself, by the proposition on the universe as a cone point. $\square$

So the bounded incidence category generalizes the face lattice of a polytope, or the CW poset of a regular CW complex [Björner, *Posets, regular CW complexes and Bruhat order*, 1984], to stratifications in which strata may be incident in several locally different ways, including to themselves, and may carry monodromy.

When the monodromy groups are trivial, the bounded incidence category reduces to a bounded acyclic category.

::: {.corollary name="Trivial monodromy"}
If all monodromy groups are trivial, then a skeleton of $\widehat{\mathcal I}(\mathcal S)$ is a bounded acyclic category: its objects are $\widehat{\mathcal S}$, the morphisms $S\to T$ for $S<T$ proper are the local incidences $\Lambda_{\sigma_S}(T)$, and composition is computed by transport and restriction of local incidences.
:::

**Proof.**
With $\operatorname{Aut}(\sigma_T)=\Gamma_{\sigma_T}$ trivial, item (3) of the structure theorem identifies $\operatorname{Hom}(\sigma_S,\sigma_T)$ with $\Lambda_{\sigma_S}(T)$. There are no nonidentity endomorphisms, and morphisms in both directions exist only between equal objects of the skeleton, so the skeleton is acyclic; it is bounded by $\varnothing$ and $\mathbb U$. The composite of $X\in\Lambda_{\sigma_S}(T)$ and $Y\in\Lambda_{\sigma_T}(R)$ is obtained by moving $\sigma_T$ inside $T$ to a simplex $\sigma_S\cup x$ with $x\in X$, transporting $Y$ along this path, and restricting from $\sigma_S\cup x$ to $\sigma_S$, by the lemma that composition is restriction. $\square$

## Examples

::: {.example name="Möbius band and the cylinder with a tube"}
In the Möbius band of the section on the exit-path category, the top stratum $T$ is maximal, so all its loops are invisible and $\Gamma_T=1$: its hole is forgotten. Hence there are two morphisms $C\to T$ in $\mathcal I(\mathcal S)$, the two sides of the core. The generator of $\pi_1(C)$ swaps them, so $\Gamma_C=\mathbb Z/2$. For the cylinder with a tube, $\Gamma_C=1$ and there are again two morphisms $C\to T'$, now not related by any automorphism. The two incidence categories are not equivalent.
:::

::: {.example name="Crescent"}
Triangulate a closed disk containing two circles $C_1$ and $C_2$, with $C_2$ inside $C_1$ and tangent to it at one point $p$, so that both circles are subcomplexes. The strata are $p$, the open arcs $A_1=C_1\setminus p$ and $A_2=C_2\setminus p$, the crescent $Q$ between the circles, the open disk $D$ inside $C_2$, and the region $O$ outside $C_1$. All strata are contractible except $O$, an annulus, which is maximal; hence all monodromy groups are trivial. Near $p$, the crescent tapers to two cusps, so a small circle around $p$ meets $Q$ in two arcs and $\Lambda_p(Q)$ has two elements (likewise each arc $A_i$ approaches $p$ from two sides, so $\Lambda_p(A_i)$ has two elements). The incidence category has two morphisms $p\to Q$, while the frontier order only records $p<Q$. These are the two locally different ways in which $p$ lies at the boundary of $Q$.
:::

::: {.example name="A triangulated crescent"}
The crescent can be triangulated as a strip. Let $n\geq 6$ be even, take vertices $0,1,\ldots,n-1$ with indices modulo $n$, and let $K$ consist of the triangles $\{i,i+1,i+2\}$ for $0\leq i\leq n-2$ and their faces. The edges $\{i,i+2\}$ and the edges $\{0,1\}$, $\{n-1,0\}$ lie in one triangle each and form the boundary: the even vertices span a circle $0,2,\ldots,n-2,0$ and the odd ones, with $0$, a circle $0,1,3,\ldots,n-1,0$, the two circles meeting only at $0$. Stratify by $P=\{\{0\}\}$, the open arcs $C_1$ (the even circle without $0$) and $C_2$ (the odd circle without $0$), and $Q$, the triangles together with the interior edges $\{i,i+1\}$, $1\leq i\leq n-2$. So $P<C_1,C_2<Q$, and all strata are contractible.

The link of $0$ consists of the edges $\{1,2\}$ and $\{n-2,n-1\}$. Its vertices $2$ and $n-2$ are labelled $C_1$, its vertices $1$ and $n-1$ are labelled $C_2$, and both edges are labelled $Q$. Hence $\Lambda_0(C_1)$, $\Lambda_0(C_2)$ and $\Lambda_0(Q)$ have two elements each, a right one ($\{2\}$, $\{1\}$, $\{1,2\}$) and a left one ($\{n-2\}$, $\{n-1\}$, $\{n-2,n-1\}$), and the incidence order of the link places the right incidences of $C_1$ and $C_2$ below the right incidence of $Q$, and similarly on the left. At a simplex of $C_1$ or $C_2$, the fibre of $Q$ is a path, so there is one local incidence, and the local homotopy transport property holds. Thus the incidence category has two morphisms $P\to C_1$, two $P\to C_2$, two $P\to Q$, one $C_i\to Q$, and the composites satisfy
$$
(P\xrightarrow{r}C_1\to Q)=(P\xrightarrow{r}C_2\to Q),\qquad(P\xrightarrow{l}C_1\to Q)=(P\xrightarrow{l}C_2\to Q).
$$
The part $\operatorname{lk}_{>P}(0)$ of the link is the union of two disjoint edges, so the coslice at $P$ has a disconnected proper part: the crescent violates strong connectedness at its cusp.
:::

::: {.example name="A collar"}
Let $S$ be the boundary circle of a closed annulus $S^1\times[0,1]$ and $T=S^1\times(0,1)$, with the other boundary circle a third stratum. $T$ is maximal, so $\Gamma_T=1$. At every simplex of $S$ there is one local incidence of $T$, so $\operatorname{Hom}_{\mathcal I}(S,T)$ has one element, $\pi_1(S)\cong\mathbb Z$ acts trivially on it, and $\Gamma_S=1$. In the exit-path category, by contrast, $\operatorname{Aut}(S)\cong\mathbb Z$ and $\operatorname{Hom}(S,T)$ is infinite. The hole of the annulus is invisible to the incidences and disappears.
:::

::: {.example name="Möbius band in the 3-sphere"}
Let $K$ be the boundary of the $4$-simplex on the vertices $0,\dots,4$, and let $M$ be the subcomplex of the five triangles $\{i,i+1,i+2\}$, indices modulo $5$, which is a Möbius band. The strata are $B=\partial M$, consisting of the vertices and the edges $\{i,i+2\}$, the interior $M^\circ$, consisting of the triangles and the edges $\{i,i+1\}$, and the complement $R$; so $B<M^\circ<R$. This is a homologically stratified complex, and its monodromy groups are $\Gamma_R=1$, $\Gamma_{M^\circ}=\mathbb Z/2$, exchanging the two sides of $M$, and $\Gamma_B=1$.

At a simplex of $B$ there is one local incidence of $M^\circ$, a contractible one, so $\Gamma_X=1$, and there are $[\Gamma_{M^\circ}:\Gamma_X]=2$ morphisms $B\to M^\circ$, exchanged by $\Gamma_{M^\circ}$. There are two morphisms $M^\circ\to R$, the two sides, and one morphism $B\to R$, since at the boundary the two sides are connected around the edge of $M$. A loop around $B$ runs twice around the core, so it does not exchange the sides, and $\Gamma_B=1$.

At every simplex $\sigma$ of $B$, the nested chains $\sigma\subset\rho\subset\eta$ over $B<M^\circ<R$ form two components, one for each side of $M$. They have the same local incidences of $M^\circ$ and of $R$ at $\sigma$. The two morphisms $B\to M^\circ$ are needed to tell them apart: in the incidence category there are two isomorphism classes of chains $B\to M^\circ\to R$, as the theorem on chains of morphisms requires.
:::

::: {.remark name="A coarser quotient"}
Let $\Phi(f)$ denote the action of a morphism $f:\sigma\to\tau$ on local incidences, $\Lambda^T(f):\Lambda^T(\tau)\to\Lambda^T(\sigma)$ for all $T\geq\mathcal S(\tau)$. One could identify morphisms $f,f'$ with $\Phi(f)=\Phi(f')$. This is simpler to define, but too coarse. In the previous example it identifies the two morphisms $B\to M^\circ$, so that the two sides of $M$ give the same chain, and $\operatorname{Aut}(M^\circ)=\mathbb Z/2$ fixes the morphism $B\to M^\circ$, although the piece over $M^\circ$ in the link of a simplex of $B$ is contractible. So neither the theorem on chains of morphisms nor the theorem that coslices are links holds for it.
:::


# Abstract Incidence Category

An abstract polytope is not built from a geometric polytope: it is a poset with axioms, extracted from the properties that face lattices of polytopes have. In the same way, we now define an abstract incidence category by axioms only, extracted from the properties of the bounded incidence categories $\widehat{\mathcal I}(\mathcal S)$ of the previous section. The axioms are chosen so that the construction can be reversed: an abstract incidence category should be the incidence category of some stratified complex.

## Definition

::: {.definition name="Abstract incidence category"}
An **abstract incidence category** is a category $\mathcal C$ satisfying the following axioms.

1. **Bounded:** $\mathcal C$ has an initial object $\varnothing$ and a terminal object $\mathbb U$. Objects not isomorphic to $\varnothing$ or $\mathbb U$ are **proper**.
2. **Directed:** if there are morphisms $x\to y$ and $y\to x$, then every morphism between $x$ and $y$ is an isomorphism.
3. **Locally finite:** for every proper object $x$, the coslice $x/\mathcal C$ has finitely many isomorphism classes of objects.
4. **No invisible automorphisms:** for every proper object $x$, an automorphism $a$ of $x$ is the identity if $f\circ a=f$ for every morphism $f$ from $x$ to a proper object not isomorphic to $x$.
:::

Axiom 2 makes the underlying poset $\lfloor\mathcal C\rfloor$ well defined and makes every endomorphism an automorphism. Axiom 4 says that $\operatorname{Aut}(x)$ acts faithfully on the morphisms from $x$ to higher proper objects. In particular, a maximal proper object has no nontrivial automorphisms.

::: {.proposition name="Finiteness"}
In an abstract incidence category, all sets $\operatorname{Hom}(x,y)$ with $x,y$ proper are finite.
:::

**Proof.**
By axiom 3, finitely many isomorphism classes of objects lie above a proper object $x$; we argue by induction on their number. Let $y$ be proper with $[y]>[x]$. By induction $\operatorname{Aut}(y)$ is finite. Two morphisms $f,f':x\to y$ are isomorphic in the coslice exactly when they lie in one orbit of $\operatorname{Aut}(y)$, so by axiom 3 there are finitely many orbits, and $\operatorname{Hom}(x,y)$ is finite. By axiom 4, $\operatorname{Aut}(x)$ acts faithfully on the finite union of these sets over representatives $y$ of the classes above $x$, so it is finite. $\square$

The axioms compare with those of a bounded poset as follows:

- **Reflexivity, antisymmetry, transitivity** become identities, axiom 2 and composition. A poset allows at most one relation between two elements; a category may have several parallel morphisms, the several ways in which two strata are incident, and automorphisms, their monodromy.
- **Least and greatest elements** become an initial and a terminal object: there is exactly one morphism out of $\varnothing$ and exactly one into $\mathbb U$. In the geometric setting, the uniqueness of $\varnothing\to x$ expresses that strata are connected.
- **Local finiteness** is the counterpart of finite sections; here it is required only of coslices, as $K$ is locally finite.
- **Axiom 4** has no counterpart for posets, where it holds trivially. It says that an automorphism carries no information besides its effect on incidences, which is exactly how the incidence category was obtained from the exit-path category.

A bounded poset, regarded as a thin category, is an abstract incidence category as soon as its upper sets $\{y\geq x\}$ are finite for proper $x$; in particular the face lattice of every finite abstract polytope is one. An abstract incidence category with trivial automorphism groups is a bounded acyclic category, and for these axiom 4 is empty.

The co-face of a face of an abstract polytope is an abstract polytope. The same holds here.

::: {.proposition name="Coslices are abstract incidence categories"}
For every proper object $x$ of an abstract incidence category $\mathcal C$, the coslice $x/\mathcal C$ is an abstract incidence category.
:::

**Proof.**
The object $\operatorname{id}_x$ is initial and $x\to\mathbb U$ is terminal; by axiom 2, the objects isomorphic to $\operatorname{id}_x$ are the isomorphisms $x\to y$, so the proper objects are the $f:x\to y$ with $y$ proper and $[y]>[x]$. Let $g:f\to f'$ and $g':f'\to f$. Then $g$ is an isomorphism of $\mathcal C$ by axiom 2, and hence of the coslice. The coslice of $x/\mathcal C$ at $f:x\to y$ is $y/\mathcal C$, which gives axiom 3. An automorphism of $f$ is an automorphism $a$ of $y$ with $a\circ f=f$. Every morphism $g:y\to z$ with $z$ proper and $[z]>[y]$ is a morphism $f\to g\circ f$ of the coslice. So if $a$ fixes all morphisms from $f$ to higher proper objects of the coslice, it fixes all these $g$, and $a=\operatorname{id}$ by axiom 4 for $\mathcal C$. $\square$

## Incidence categories are abstract

::: {.theorem name="Incidence categories are abstract incidence categories"}
Let $\mathcal S$ be a combinatorial stratification of a locally finite simplicial complex with the local branch transport property, that is, a branch-stratified complex, and connected strata. Then $\widehat{\mathcal I}(\mathcal S)$ is an abstract incidence category, whose underlying poset is $\widehat{\mathcal S}$.
:::

**Proof.**
Axiom 1 holds by construction. Axiom 2 is item (2) of the structure theorem of the incidence category, together with the uniqueness of morphisms out of $\varnothing$ and into $\mathbb U$. For a proper simplex $\sigma$, the theorem on underlying posets of coslices identifies $\lfloor\sigma/\widehat{\mathcal I}(\mathcal S)\rfloor$ with $\Phi(\sigma)\sqcup\{\mathbb U\}$, which is finite; this is axiom 3. Axiom 4 is item (4) of the structure theorem. The underlying poset is the proposition that the underlying poset is the frontier order. $\square$

Each axiom is therefore necessary for realization: no stratified complex has an incidence category violating one of them. For example, a category with a maximal proper object $x$ and $\operatorname{Aut}(x)=\mathbb Z/2$ satisfies axioms 1 to 3 but not 4; geometrically, the loops of a maximal stratum have no incidences to act on, and are forgotten.

## Realization

The converse holds for finite categories: every finite abstract incidence category is the bounded incidence category of a finite stratified complex. For a poset, the order complex of its proper part provides one. For a category with automorphisms the nerve is infinite, and its strata would have the automorphism groups as fundamental groups. We need less: a stratum may have any finite complex with a fundamental group that maps onto $\operatorname{Aut}(x)$, since the loops acting trivially are forgotten. So we keep only a finite part of the nerve.

::: {.theorem name="Realization"}
Let $\mathcal C$ be a finite abstract incidence category. Then there are a finite simplicial complex $K$ and a stratification $\mathcal S$ of $K$ with connected strata and the local homotopy transport property, such that $\widehat{\mathcal I}(\mathcal S)$ is equivalent to $\mathcal C$.
:::

By the proposition on sufficient conditions, $K$ is then incidence-$\mathcal E$-stratified for each of the three classes $\mathcal E$. So the axioms describe exactly the finite bounded incidence categories of finite incidence-$\mathcal E$-stratified complexes, up to equivalence, and these are the same at the branch, homology and homotopy levels, and also the same as those of finite branch-stratified complexes.

*Construction.* We may assume that $\mathcal C$ is skeletal. Let $\mathcal C^\circ$ be the full subcategory of proper objects, and write $x<y$ if $x\neq y$ and $\operatorname{Hom}(x,y)\neq\varnothing$. Consider chains
$$
c=(x_0\xrightarrow{f_1}x_1\xrightarrow{f_2}\cdots\xrightarrow{f_k}x_k)
$$
of nonidentity morphisms of $\mathcal C^\circ$ in which no two consecutive morphisms are automorphisms. There are finitely many. A **face** of $c$ is obtained by choosing a nonempty subset of its positions and composing the morphisms in between. It is again such a chain: a composite of consecutive morphisms, not all automorphisms, is a morphism between different objects, so the automorphisms of a face are single automorphisms $f_i$ of $c$, and two consecutive ones would be consecutive in $c$.

Let $E$ be the category whose objects are these chains, and whose morphisms $c\to d$ are the choices of positions in $d$ that give the face $c$. It is a finite category without nonidentity endomorphisms, since a morphism $c\to d$ other than an identity makes the chain longer; there may be several morphisms $c\to d$, as for the two ends $(x)$ of the chain $x\xrightarrow{a}x$. Let $Q$ be the poset of sequences
$$
e=(c_0\to c_1\to\cdots\to c_m)
$$
of nonidentity morphisms of $E$, ordered by passing to subsequences with composed morphisms. Since the objects $c_i$ of a sequence are pairwise different, a subsequence is determined by its set of objects, and $Q$ is indeed a poset. Let $K$ be the order complex of $Q$. A proper simplex of $K$ is a chain $\kappa=(e^0<\cdots<e^r)$ in $Q$. Let $c(\kappa)$ be the last object of the sequence $e^r$, and let $t(\kappa)$ be the last object of the chain $c(\kappa)$. The strata are
$$
S_x=\{\kappa\mid t(\kappa)=x\},\qquad x\in\mathcal C^\circ .
$$

If $\kappa\subseteq\kappa'$, then $e^r\leq e'^{r'}$, so $c(\kappa)$ occurs in the sequence $e'^{r'}$, and the composite of the morphisms after it is a morphism $c(\kappa)\to c(\kappa')$ of $E$. This defines a functor $c:P\to E$ on the poset $P$ of proper simplices of $K$. A morphism $c\to d$ of $E$ sends the last position of $c$ to a position of $d$, and the composite of the morphisms of $d$ after this position is a morphism of $\mathcal C^\circ$ between the last objects. This defines a functor $E\to\mathcal C^\circ$, and we write
$$
\Psi:P\longrightarrow\mathcal C^\circ
$$
for the composite. It is $t$ on objects.

::: {.lemma name="Strata and fibres of the realization"}
1. The $S_x$ form a stratification of $K$ with connected strata and frontier order $\leq$. $\Psi$ induces a functor $\Psi:\operatorname{Ex}(\mathcal S)\to\mathcal C^\circ$, and $\Psi:\pi_1(S_x,\kappa)\to\operatorname{Aut}(x)$ is surjective.
2. Let $\kappa\in S_x$ and $x<y$. There is a homotopy equivalence of $F_\kappa(S_y)$ with the graph $G_{xy}$ with the vertex set $\operatorname{Hom}(x,y)$ and an edge from $f$ to $b\circ f$ for every $f$ and every nonidentity $b\in\operatorname{Aut}(y)$. Under it, the component of $\eta$ corresponds to the orbit of $\Psi(\kappa\subseteq\kappa\cup\eta)$ under $\operatorname{Aut}(y)$, and the value of $\Psi$ on a path is the product of the elements $b$, or their inverses, of the edges it runs through.
3. $\mathcal S$ has the local homotopy transport property.
:::

**Proof.**
We use two standard facts on finite posets and finite categories without nonidentity endomorphisms. If $\phi:A\to A$ is order-preserving with $\phi(a)\leq a$ for all $a$ and $\phi^2=\phi$, then $\phi:A\to\phi(A)$ is a homotopy equivalence; and a functor with a left or right adjoint induces a homotopy equivalence of nerves. The poset of simplices of the nerve of such a category, that is, of sequences as in the definition of $Q$, has the nerve as its realization.

*Reduction to $E$.* Let $\kappa=(e^0<\cdots<e^r)\in S_x$, $c=c(\kappa)$ and $x<y$. Let $A$ be the poset of all $e\in Q$ with $e>e^r$ whose last object ends in $y$. Sending $\eta\in F_\kappa(S_y)$ to the top element of $\kappa\cup\eta$ defines an order-preserving map $F_\kappa(S_y)\to A$. The preimage of $\{e'\in A\mid e'\leq e\}$ is contractible, by $\eta\subseteq\eta\cup\{e\}\supseteq\{e\}$. So the map is a homotopy equivalence by Quillen's fiber lemma. In a sequence $e\in A$, the objects ending in $y$ form a final segment, because the last object is nondecreasing along morphisms of $E$. Omitting from $e$ all objects that belong neither to $e^r$ nor to this segment is a map $\phi$ as above. Its image is the poset of nonempty sequences $c\to d_0\to\cdots\to d_k$ with all $d_i$ ending in $y$, that is, the poset of simplices of the nerve of the category $c/E_y$, whose objects are the morphisms $c\to d$ with $d$ ending in $y$. So
$$
F_\kappa(S_y)\;\simeq\;c(\kappa)/E_y .
$$
If $\kappa\subseteq\kappa'$ in $S_x$, the restriction map $F_{\kappa'}(S_y)\to F_\kappa(S_y)$ corresponds, up to a homotopy given by omitting objects, to the functor $c(\kappa')/E_y\to c(\kappa)/E_y$ given by composition with $c(\kappa)\to c(\kappa')$. In the same way, without $\kappa$, $S_x\simeq E_x$, the full subcategory of $E$ on the chains ending in $x$.

*Reduction to graphs.* Let $\theta:c\to d$ be an object of $c/E_y$. The positions of $d$ with object $y$ form a final segment, of one or two elements. Together with $\theta(c)$ they define a face $d'$ of $d$, and $c\to d'$ is an object of $c/E_y$. Every morphism to $c\to d$ from an object $c\to d''$ in which $d''$ consists of $c$ and positions with object $y$ factors uniquely through $d'$. So these objects form a full subcategory whose inclusion has a right adjoint, and it is homotopy equivalent to $c/E_y$. Its objects are
$$
c\xrightarrow{f}y\qquad\text{and}\qquad c\xrightarrow{f}y\xrightarrow{b}y,
$$
that is, $f\in\operatorname{Hom}(x,y)$, and pairs $(f,b)$ with $b\neq\operatorname{id}$ in $\operatorname{Aut}(y)$. The nonidentity morphisms are $f\to(f,b)$ and $b\circ f\to(f,b)$. So this is the category of vertices and edges of the graph $G_{xy}$, and its nerve is the subdivided graph. The functor to $\operatorname{Aut}(y)$ takes the value $b$ on $f\to(f,b)$ and the identity on $b\circ f\to(f,b)$, so it takes the value $b$ on the edge from $f$ to $b\circ f$. This proves (2). In the same way, $E_x$ is homotopy equivalent to the category with the objects $(x)$ and $x\xrightarrow{a}x$, $a\neq\operatorname{id}$, that is, to a graph with one vertex and one loop for every nonidentity $a\in\operatorname{Aut}(x)$, on which $\Psi$ takes the value $a$.

\(1) The map $t$ is order-preserving by the functor $\Psi$. It is open: if $x=t(\kappa)<y$, append a morphism $x\to y$ to $c(\kappa)$ to get a chain $d$, append $d$ to $e^r$, and add the result to $\kappa$. So the $S_x$ form a stratification with the frontier order $\leq$, by the proposition on stratifications as labellings. They are connected, and $\pi_1(S_x)\to\operatorname{Aut}(x)$ is surjective, by the description of $E_x$. $\Psi$ inverts the inclusions inside strata, since endomorphisms in $\mathcal C^\circ$ are invertible, so it is defined on $\operatorname{Ex}(\mathcal S)$.

\(3) Let $\kappa\subseteq\kappa'$ in $S_x$. The last position of $c(\kappa)$ goes to a position of $c(\kappa')$ with object $x$, and $\Psi(\kappa\subseteq\kappa')=a\in\operatorname{Aut}(x)$ is the composite after it. Under the equivalences above, the functor $c(\kappa')/E_y\to c(\kappa)/E_y$ becomes $f\mapsto f\circ a$, $(f,b)\mapsto(f\circ a,b)$, an automorphism of the graph $G_{xy}$. So transport maps are homotopy equivalences. $\square$

**Proof of the theorem.**
The functor $\Psi:\operatorname{Ex}(\mathcal S)\to\mathcal C^\circ$ is bijective on isomorphism classes of objects, by (1) of the lemma. We show that for $\kappa\in S_x$ and $\lambda\in S_y$ it induces a bijection
$$
\operatorname{Hom}_{\mathcal I}(\kappa,\lambda)\cong\operatorname{Hom}(x,y),
$$
by induction from the maximal objects $x$. Let this hold for all simplices in strata above $S_x$; in particular $\Gamma_\lambda\cong\operatorname{Aut}(y)$ for $y>x$, so that $K_\lambda$ is the kernel of $\Psi$ on $\pi_1(S_y,\lambda)$.

Let $y>x$. For $k\in K_\lambda$ we have $\Psi(k\circ f)=\Psi(f)$, so $\Psi$ is defined on $\operatorname{Hom}_{\mathcal I}(\kappa,\lambda)$. By (2) of the lemma, the components $X$ of $F_\kappa(S_y)$ correspond to the orbits of $\operatorname{Aut}(y)$ on $\operatorname{Hom}(x,y)$, and $f\mapsto\Psi(f)$ sends the morphisms with local incidence $X$ to the corresponding orbit. This map is equivariant for $\Gamma_\lambda\cong\operatorname{Aut}(y)$. Both sides are transitive, so it is surjective, and it is injective if the stabilizer of $f$ contains that of $\Psi(f)$. Since $\lambda$ may be replaced by any simplex of $S_y$, we may assume that $\lambda=\kappa\cup\eta$ and $f=\langle(\kappa,\lambda)\rangle$, where $\eta\in X$ is such that $c(\lambda)$ extends $c(\kappa)$ by the single morphism $\Psi(f):x\to y$; it corresponds to the vertex $\Psi(f)$ of $G_{xy}$. If $b\circ\Psi(f)=\Psi(f)$ with $b\neq\operatorname{id}$, there is a loop at the vertex $\Psi(f)$ of $G_{xy}$, the edge $(\Psi(f),b)$. So $b$ is the value of $\Psi$ on a loop in $X$, and such loops fix $f$ by the lemma on incidence moves.

Let $y=x$. By what was just proved, a loop $n\in\pi_1(S_x,\kappa)$ is invisible if and only if $g\circ\Psi(n)=g$ for all $g\in\operatorname{Hom}(x,y)$ with $y>x$ proper. By axiom 4 this means $\Psi(n)=\operatorname{id}$. So $K_\kappa$ is the kernel of the surjection $\pi_1(S_x,\kappa)\to\operatorname{Aut}(x)$, and $\Gamma_\kappa\cong\operatorname{Aut}(x)$.

Hence $\Psi$ induces an equivalence $\mathcal I(\mathcal S)\simeq\mathcal C^\circ$, and adjoining $\varnothing$ and $\mathbb U$ gives $\widehat{\mathcal I}(\mathcal S)\simeq\mathcal C$. $\square$

Axiom 4 is used exactly once, to see that no automorphism is lost. The Möbius band is the simplest instance with a nontrivial automorphism: one circle, with the two sides of the core exchanged.

For a finite bounded poset the order complex itself suffices, without subdivision.

::: {.proposition name="Order complexes"}
Let $\mathcal P$ be a finite bounded poset and $K$ the order complex of its proper part, stratified by the maximum of each chain. Then $K$ has the local homotopy transport property, and $\widehat{\mathcal I}(\mathcal S)$ is equivalent to $\mathcal P$.
:::

**Proof.**
The map $c\mapsto\max c$ is order-preserving, and open, since a chain with maximum $x$ can be extended by any $y>x$. If $c$ has maximum $x<y$, the simplices containing $c$ with maximum $y$ have the least element $c\cup\{y\}$. So all fibres are contractible, and every $\Lambda_c(S_y)$ is a point. The stratum of $x$ has the least element $\{x\}$, so it is connected. By the proposition on when the incidence category is a poset, a skeleton of $\mathcal I(\mathcal S)$ is the proper part of $\mathcal P$. $\square$

Hence every finite abstract polytope is the bounded incidence category of a stratified complex, namely of its own order complex, the barycentric subdivision of the polytope, stratified by the maximal face of each chain. So the geometry of an incidence structure, its order complex, has that incidence structure again.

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



# Decorated Incidence Category

<!-- paperB TODO (stage 8, not yet written; see notes/plan.md, B1): branch homology as a functor on morphisms (under the local homology transport property); decorated category I^H, defined by the same recursion as I but keeping the loops that act on branch homology, with comparison functor to I; cellular axiom (every branch a homology ball or sphere), reducing the decoration to type, dimension and a ±1 orientation character, with finite Gamma; examples (interior vs boundary point, pinched ball, twisted normal circle, Möbius); abstract decorated axioms and the updated realization conjecture; rank and diamond from branch dimensions; remark excluding higher monodromy (CP^1 in CP^2 vs S^2 x D^2) and on coefficients. -->

This section is not yet written. It will refine the incidence category by the homology of the local incidences, which distinguishes, for example, a marked interior point of a disk from a boundary point, and records the orientation of normal directions.

# Further Directions

**Comparison with topology.** The local incidences have a topological meaning: by [A] (*the proposition that local homotopy links are fibres*), $\Lambda_\sigma(T)$ is the set of path components of the local homotopy link of $T$ at a point of $\operatorname{int}\sigma$, that is, of the germs of exit paths from that point into $T$ up to homotopy. If the realization of a stratified complex is moreover conically stratified, it carries the topological exit-path category of Lurie [*Higher Algebra*, A.5]. In that case we expect the exit-path category of Section 3 to be equivalent to its homotopy category, and the incidence category to be its quotient by the loops that have no effect on incidences.

**Realization.** The theorem on realization concerns finite abstract incidence categories. For infinite ones, the construction gives a complex that need not be locally finite, since infinitely many objects may lie below a given one, and we do not know which of them are realized by locally finite complexes. It would also be interesting to realize a given abstract incidence category by a manifold, or by a complex with prescribed local incidences.

**Monodromy groups.** The loop condition is checked in finite groups, but we have no good bound for their order in terms of $K$. We also do not know whether homology transport implies incidence transport in dimension $3$; the example given above has dimension $4$.
