---
title: Abstract Orientable Incidence Structure and Algorithms for Finite Bounded Acyclic Categories. I. Incidence Structure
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
    A generalization of incidence relations in abstract polytope has been explored, and parameterized surfaces are used as primers.  The abstract orientable incidence structure is defined as an algebraic model of incidence relations, in which some algebraic properties in abtract polytope theory are generalized.  The geometric interpretation of abstract orientable incidence structure are also discussed.  The orientable incidence structure in a semi-regular normal CW complex are briefly investigated.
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

# Combinatorial Stratification

Rather than constructing an incidence structure directly from geometric objects, we build it upon an abstract simplicial complex equipped with a stratification. This approach allows the construction to apply to a broad class of triangulable spaces, without requiring their geometric pieces to satisfy the axioms of an abstract polytope. The simplicial complex provides the underlying combinatorial structure, while the stratification groups its simplices into pieces that represent the geometric strata of the space.

An additional advantage of this approach is that we can work with the poset topology of the simplicial complex, rather than relying exclusively on its geometric realization. This allows us to make use of existing combinatorial and topological structures. For example, the face poset provides smallest open neighborhoods in its Alexandroff topology, and its order complex gives the barycentric subdivision of the original simplicial complex. Other useful structures include local conical properties, sheaves represented by diagrams over the poset, and orientation data encoded by simplicial incidence numbers.

::: {.definition name="Combinatorial stratification"}
Let $K$ be an abstract simplicial complex. A partition with connected components $\mathcal S=\{S_\alpha\}_{\alpha\in A}$ of $K$, whose elements are called **strata**, is a **combinatorial stratification** if it satisfies

- **Frontier condition:** For any two strata $S_\alpha,S_\beta\in\mathcal S$, if $S_\alpha\cap\overline{S_\beta}\neq\varnothing$, then $S_\alpha\subseteq\overline{S_\beta}$.

The induced relation $S_\alpha\leq S_\beta$ is called **frontier order**.
:::

Since we are based on abstract simplicial complex, a lot of properties are included automatically. The connectedness of strata is required for constructing exit-path category. We don't constraint on the topology of interior of strata since it is irrelevant to the incidence structure, thus branches and singularities are allowed. By adding further constraint like manifold or homology manifold, those structures can be separated and studied.

::: {.definition name="Dimension of a stratum"}
Let $S$ be a stratum of an abstract simplicial complex $K$. The **(maximum) dimension** of $S$ is defined by
$$
\dim S=\max\{\dim\sigma\mid \sigma\in S\}.
$$
When all the maximal simplices of a stratum have the same dimension, we say that the stratum has **homogeneous dimension**.
:::

::: {.lemma name="Dimension decreases along the frontier order"}
Let $S_\alpha,S_\beta\in\mathcal S$ be distinct strata. Then
$$
S_\alpha\subseteq\overline{S_\beta}
\quad\Longrightarrow\quad
\dim S_\alpha<\dim S_\beta.
$$
:::

**Proof.**  
Since $S_\alpha$ and $S_\beta$ are distinct strata, they are disjoint. Choose any simplex $\sigma\in S_\alpha$.

By the inclusion
$$
S_\alpha\subseteq\overline{S_\beta},
$$
we have $\sigma\in\overline{S_\beta}$. In the poset topology, this means that every open neighborhood of $\sigma$ intersects $S_\beta$.

In particular, consider the smallest open neighborhood
$$
U_\sigma=\{\tau\in K\mid \sigma\subseteq\tau\}.
$$
There exists some $\tau\in S_\beta$ such that $\sigma\subseteq\tau$.
Since the strata are disjoint, $\sigma\neq\tau$, and therefore
$$
\dim\sigma<\dim\tau.
$$

Thus, for every $\sigma\in S_\alpha$, there exists $\tau\in S_\beta$ with $\dim\sigma<\dim\tau$. Taking the maximum over simplices in $S_\alpha$ gives
$$
\dim S_\alpha<\dim S_\beta.
$$
$\square$

::: {.proposition name="The frontier order is a partial order"}
The frontier order $\leq$ is a partial order on $\mathcal S$.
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
   If $S_\alpha\neq S_\beta$, by the dimension condition, this implies
   $$
   \dim S_\alpha<\dim S_\beta
   \quad\text{and}\quad
   \dim S_\beta<\dim S_\alpha,
   $$
   which is a contradiction. Therefore,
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
Every stratum $S_\alpha\in\mathcal S$ is locally closed in the poset topology of $K$.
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
Since $\mathcal S$ is a partition of $K$, it follows that
$$
\overline{S_\alpha}\setminus S_\alpha
=
\bigsqcup_{\substack{S_\beta\in\mathcal S\\S_\beta\neq S_\alpha\\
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
\bigcup_{\substack{S_\beta\in\mathcal S\\S_\beta\neq S_\alpha\\
S_\beta\subseteq\overline{S_\alpha}}}
\overline{S_\beta}.
$$

Since each $\overline{S_\beta}$ is a lower set in the face poset, their union is also a lower set, and therefore closed in the poset topology.

Thus, $S_\alpha$ is locally closed. $\square$

<!-- ::: {.definition name="Additional Conditions"}
1. **Local finiteness.** Every simplex of $K$ has a neighborhood that intersects only finitely many strata.

2. **Manifold condition.** Each stratum $S_\alpha$ is locally closed and connected, and its geometric realization is a topological $n_\alpha$-manifold. That is, the geometric realization of the star of each simplex in the stratum is homeomorphic to an $n_\alpha$-disk.

The local finiteness condition ensures that the stratification has finite local complexity: every simplex has a neighborhood meeting only finitely many strata. This is related in spirit to local finiteness conditions on abstract polytopes.
::: -->

The frontier condition induces an order relation on the strata and thereby provides a hierarchical description of their incidences.
This hierarchy resembles the face poset of an abstract polytope, but it is not required to satisfy all of its axioms. In particular, a poset can encode at most one order relation between any given pair of elements. It therefore cannot distinguish multiple locally distinct incidences between the same pair of strata. Consider, for example, two internally tangent circles and the crescent-shaped region between them. At the tangent point, the outer circle is incident to the crescent region through two distinct local directions. Although these incidences are geometrically different, the corresponding elements in a poset can express only a single order relation. To retain this information, we will use paths in the simplicial complex to describe incidences and distinguish their different local realizations.

::: {.definition name="Path"}
A **path** in an abstract simplicial complex $K$ is a finite sequence of simplices
$$
p=(\sigma_0,\sigma_1,\ldots,\sigma_n)
$$
such that, for every $0\leq i<n$, the two consecutive simplices are incident; that is,
$$
\sigma_i\subset\sigma_{i+1}
\quad\text{or}\quad
\sigma_{i+1}\subset\sigma_i
$$
The initial simplex $\sigma_0$ and terminal simplex $\sigma_n$ are called the **endpoints** of the path.
:::

::: {.proposition name="Connectedness implies path-connectedness"}
Let $K$ be an abstract simplicial complex, equipped with the poset topology induced by the face relation. If a subset $S\subseteq K$ is connected in this topology, then $S$ is path-connected; that is, any two simplices in $S$ can be joined by a path lying entirely in $S$.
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
such that each $p_{j+1}$ is obtained from $p_j$ by face insertion: replace a subpath $(\sigma_i, \sigma_{i+1})$ by $(\sigma_i,\sigma',\sigma_{i+1})$, or its inverse.

Each elementary transformation is required to produce a valid path, meaning that every pair of consecutive simplices satisfies the adjacency condition in the definition of a path.

The **homotopy class** of $p$ is denoted by $[p]_{\simeq}$.
:::

A path records a sequence of locally adjacent simplices, allowing movement through the face hierarchy of the simplicial complex. To compare such paths, we introduce a combinatorial notion of path homotopy based on elementary local transformations. Unlike the usual topological notion of path homotopy, which is defined by continuous deformation, our definition operates entirely on sequences of simplices. elementary transformations capture local changes in the combinatorial route without requiring an explicit geometric realization.

The resulting homotopy classes provide a combinatorial description of connectivity that can be used to distinguish different ways in which simplices are connected. We now use this construction to define exit paths between strata.

::: {.definition name="Exit path"}
An **exit path** from $S$ to $T$ is a path
$$
p=(\sigma_0,\ldots,\sigma_n)
$$
such that $\sigma_0\in S$, $\sigma_n\in T$, and the strata encountered along the path are nondecreasing with respect to the frontier order.
:::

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
Let $K$ be a simplicial complex equipped with a stratification. Suppose that $S<T$, then for every simplex $\sigma\in S$, there exists a strictly increasing exit path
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


We recall a standard decomposition of simplicial links in barycentric subdivisions.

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

We next recall some standard facts about barycentric subdivisions, which will be used in the subsequent study of induced stratifications on links.

::: {.definition name="Barycentric subdivision"}
Let $K$ be an abstract simplicial complex. Its **barycentric subdivision**, denoted by $\operatorname{sd}K$, is the abstract simplicial complex whose vertices correspond to the nonempty simplices of $K$, and whose simplices correspond to strictly increasing chains of simplices in $K$. More precisely,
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
Let $K$ be an abstract simplicial complex and let $\sigma$ be a nonempty simplex of $K$, regarded as a vertex of $\operatorname{sd}K$. Then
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

Recall that the vertices of $\operatorname{sd}K$ correspond to the nonempty simplices of $K$, and a collection of vertices spans a simplex if and only if the corresponding simplices form a strictly increasing chain under inclusion.

A simplex in $\operatorname{lk}_{\operatorname{sd}K}(\sigma)$ therefore corresponds to a chain of nonempty simplices of $K$ that can be extended by $\sigma$ to form a strictly increasing chain. Such a chain consists of proper faces and proper cofaces of $\sigma$.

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
where $F(\operatorname{lk}_K(\sigma))$ denotes the poset of nonempty simplices of $\operatorname{lk}_K(\sigma)$.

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
Let $K$ be an abstract simplicial complex and let $\sigma\in K$ be a nonempty simplex. The strictly increasing paths starting at $\sigma$,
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
where $\tau_i\in\operatorname{lk}_K(\sigma)$ is nonempty. Then
$$
\sigma_1\subsetneq\cdots\subsetneq\sigma_n
$$
if and only if
$$
\tau_1\subsetneq\cdots\subsetneq\tau_n.
$$
The latter chains correspond precisely to the simplices of $\operatorname{sd}(\operatorname{lk}_K(\sigma))$.

This is also the upper-link identification established in the proof of the preceding theorem. $\square$


In the usual point-wise exit-path construction, points are objects and paths between points determine morphisms; passing to a higher categorical structure can additionally retain homotopies between paths and higher homotopies between those homotopies. Exit paths allow movement freely within the same stratum, thereby retaining information about the topology and homotopy of individual strata. In our construction, however, we aim to quotient out this intra-stratum information and focus on the incidence relations between strata in their local neighborhoods. We therefore identify paths whose endpoints differ only by movement within their respective strata and focus on strict exit paths. Consequently, the objects represent entire strata, and the morphisms describe the local incidence and connectivity relations between them. This gives an ordinary category intended to capture stratum-level combinatorial information, without retaining point-wise data or higher homotopies as additional categorical structure.

::: {.definition name="Local transport of strict exit paths"}
Let $S,T\in\mathcal S$, and let $\mathcal P(S,T)$ denote the set of strict exit paths from $S$ to $T$.

Two strict exit paths $p,q\in \mathcal P(S,T)$ are said to be **locally transport-equivalent**, denoted by $p\sim q$, if there exists a finite sequence of strict exit paths in $\mathcal P(S,T)$,
$$
p=p_0,p_1,\ldots,p_m=q,
$$
such that each $p_{j+1}$ is obtained from $p_j$ by one of the following elementary transformations or its inverse:

1. **Exchange:** Replace a subpath $(\sigma_{i-1},\sigma_i,\sigma_{i+1})$ by $(\sigma_{i-1},\sigma_i',\sigma_{i+1})$.

2. **Extension:** Add a simplex $\sigma$ at the start or end of the path.

The sequence of initial simplices of $p_0,\ldots,p_m$, with consecutive repetitions removed, is called the **transport path** $\gamma$ associated with this sequence of transformations.
We say that the strict exit path $p$ is **transported along $\gamma$ to $q$**.

The equivalence class of a strict exit path $p$ is denoted by
$$
[p]_{\sim}
=
\{q\in \mathcal P(S,T)\mid q\sim p\}.
$$
:::

::: {.proposition name="Uniqueness of transported strict exit paths"}
Let $p\in\mathcal P(S,T)$ be a strict exit path starting at $\sigma_0$, and let
$$
\gamma=(\sigma_0,\ldots,\sigma_k)
$$
be a transport path along which $p$ can be transported.

If $q,q'\in\mathcal P(S,T)$ are both obtained by transporting $p$ along $\gamma$, then $q$ and $q'$ are locally transport-equivalent through a sequence of elementary transformations that fixes the initial simplex $\sigma_k$.
:::

**Proof.**  

We first consider the single-step path
$$
\gamma=(\sigma_0,\sigma_1),
\qquad \sigma_1<\sigma_0.
$$

Let
$$
p=(\sigma_0,\tau_1,\ldots,\tau_n)
$$
be the original strict exit path.

Since only extension and shrink operations change the start of exit paths, it must contain no shrink at the start and exactly one extension at the start which prepend $\sigma_1$ to the path.

Consequently, every transported path has the form
$$
q=(\sigma_1,\sigma_0,\tau_1,\ldots,\tau_n),
$$
can be decomposed into multiple single-step paths.
up to exchanges and extensions or shrinks at the end.

Thus, any two paths $q,q'$ obtained by transporting $p$ along $\gamma$ differ only by elementary transformations that preserve their initial simplex $\sigma_1$. Hence
$$
q\sim q'
$$
through a sequence of elementary transformations fixing $\sigma_1$.

For a general transport path
$$
\gamma=(\sigma_0,\ldots,\sigma_k),
$$
the result follows by applying the above argument successively to each consecutive pair of simplices. $\square$




::: {.remark name="Composition of exit paths"}
Let $[p]:S\to T$ and $[q]:T\to U$ be two morphisms represented by exit paths
$$
p:s_1\longrightarrow t_1,
\qquad
q:t_2\longrightarrow u_1.
$$
To concatenate them, choose a path $c:t_1\to t_2$ lying entirely in $T$, and define
$$
[q]\circ[p]=[p*c*q].
$$
However, this composition is not necessarily well-defined: different choices of $c$ may yield inequivalent exit paths. In particular, two connecting paths may differ by a nontrivial loop within $T$, which cannot necessarily be absorbed by the equivalence relation. The following property is required.
:::

::: {.definition name="Incidence interchange property"}
A combinatorial stratification satisfies the **incidence interchange property** if, for every exit path
$$
q:s\longrightarrow t
$$
from $S$ to $T$ and every path
$$
c:s\longrightarrow s
$$
lying entirely in $S$, there exist a path
$$
c':t\longrightarrow t
$$
lying entirely in $T$, such that
$$
c*q\simeq q*c'.
$$
:::

An abstract simplicial complex provides a local conical structure around each simplex. This local structure allows incidences to be transported locally between neighboring simplices. However, local transport does not necessarily extend to global transport along an arbitrary loop. In particular, transporting an incidence around a loop may result in a different local incidence when it returns to its starting point. This phenomenon is known as **monodromy**.

The following example shows that the incidence interchange property does not follow from the existence of a simplicial complex or its local conical structure.

::: {.example name="Mapping cylinder of a covering map"}
Consider the degree-two covering map
$$
f:S^1\longrightarrow S^1,
\qquad
f(z)=z^2.
$$
Let $X$ be its mapping cylinder:
$$
X=
\frac{S^1\times[0,1]\sqcup S^1}
{(z,0)\sim f(z)}.
$$
This space admits a triangulation. Consider the following stratification:

- $S$: the target circle $S^1$;
- $T$: the open cylinder $S^1\times(0,1)$;
- $R$: the upper boundary circle $S^1\times\{1\}$.

These strata are connected manifolds, and the stratification satisfies local finiteness and the frontier condition. In particular,
$$
S<R,\qquad S<T,\qquad R<T.
$$

Choose $s\in S$ and $t=(z_0,\varepsilon)\in T$, and let
$$
q:s\longrightarrow t
$$
be an exit path from $S$ to $T$. Let
$$
c:s\longrightarrow s
$$
be a loop going once around $S$.

If the incidence interchange property holds, there must exist a loop
$$
c':t\longrightarrow t
$$
lying entirely in $T$, such that
$$
c*q\simeq q*c'.
$$

However, this is impossible. The mapping cylinder $X$ deformation retracts onto its target circle $S$, so
$$
\pi_1(X)\cong\mathbb Z.
$$
The inclusion of the cylinder $T$ into $X$ induces the homomorphism
$$
\pi_1(T)\longrightarrow\pi_1(X),
\qquad
k\longmapsto 2k,
$$
because the lower boundary of the cylinder is attached to $S$ through the degree-two map $f$.

Consequently, the loop $c$ represents the generator $1\in\mathbb Z$, whereas every loop $c'$ in $T$ represents an even integer in $\mathbb Z$. The relation
$$
c*q\simeq q*c'
$$
would imply that these two loops represent the same element of $\pi_1(X)$, which is impossible.

Therefore, the incidence interchange property does not hold for this combinatorial stratification.
:::

Thus, local conical structure alone does not guarantee the incidence interchange property. The latter imposes an additional restriction on the global behavior of incidences, namely that loops in a source stratum can be transported across an exit incidence and represented by loops in the target stratum.
However, this doesn't mean strata cannot be incident in multiple ways, it requires that incidence relations should be identified globally with monodromy. To prevent from introducing nonlocal structure of strata, incidence interchange property is required in the following discussion.

Now we introduce stratum-level exit-path category.

::: {.proposition name="Stratum-level exit-path category"}
Suppose every stratum possess incidence interchange property. Then the equivalence classes of exit paths, with composition defined by concatenation through paths inside intermediate strata, form a category, called **Stratum-level exit-path category**.
:::

**Proof.**

Let $[p]:S\to T$ and $[q]:T\to U$ be two morphisms. Since $T$ is path-connected, there exists a path $c$ lying entirely in $T$ that connects the terminal endpoint of $p$ to the initial endpoint of $q$. Define
$$
[q]\circ[p]=[p*c*q].
$$

We verify that this composition is well-defined and satisfies the category axioms.

1. **Independence of the connecting path.** Suppose $c'$ is another path in $T$ with the same endpoints. Since $T$ has incidence interchange property,
   $$
   c*q=c'*(\bar{c'}*c)*q\simeq c'*q*c''.
   $$
   Therefore,
   $$
   p*c*q\simeq p*c'*q,
   $$
   and the resulting equivalence class is independent of the choice of connecting path.

2. **Independence of representatives.** Suppose $p\sim p'$ and $q\sim q'$. By definition, there exist endpoint paths $a,b,d,e$ such that
   $$
   p*b\simeq a*p',
   \qquad
   q*d\simeq e*q'.
   $$
   Combining these homotopies yields
   $$
   p*c*q
   \simeq \bar{a}*p*c*q*d
   \simeq p'*(\bar{b}*c*e)*q'.
   $$
   Hence the composition is independent of the chosen representatives.

3. **Identity.** For each stratum $S$, define its identity morphism as the equivalence class of a constant path at any simplex in $S$. Since $S$ is path-connected, this class is independent of the chosen simplex. Concatenation with this class leaves every morphism unchanged.

4. **Associativity.** For three composable morphisms represented by $p,q,r$, both parenthesizations yield the same concatenated path up to the choice of connecting paths inside intermediate strata. Since the composition is independent of those choices,
   $$
   ([r]\circ[q])\circ[p]
   =
   [r]\circ([q]\circ[p]).
   $$

Therefore, the construction defines a category. $\square$

To illustrate the construction of the stratum-level exit-path category, we consider the following non-trivial example.

::: {.example name="Crescent-shaped stratification"}
Consider a crescent-shaped abstract simplicial complex $K$, whose $2$-simplices are
$$
K_2=\left\{ \{i,i+1,i+2\} \mid 0\leq i\leq n-2 \right\},
$$
where $n$ is even and $0\sim n$.

We define the following stratification:

- $S=K_2 \cup \left\{ \{i,i+1\} \mid 1\leq i\leq n-2 \right\}$;
- $C_1=\left\{ \{2i,2i+2\} \mid 0\leq 2i\leq n-2 \right\} \cup \left\{ \{2i\} \mid 2\leq 2i\leq n-2 \right\}$;
- $C_2=\left\{ \{0,1\}, \{n-1,0\} \right\} \cup \left\{ \{2i+1,2i+3\} \mid 0 \leq 2i\leq n-4 \right\} \cup \left\{ \{2i+1\} \mid 0 \leq 2i\leq n-2 \right\}$;
- $P=\{0\}$.

In another words:

- $S$ contains all triangles and their shared edges.
- $C_1$ contains all even points and their connected edges, excluding 0.
- $C_2$ contains all odd points, 0 and their connected edges, excluding 0.
- $P$ is 0, the tangent point between $C_1$ and $C_2$.

Where $P < C_1 < S$ and $P < C_2 < S$.
However, there are two set of homotopy groups of exit paths from $P$ to $C_1$:

- $p_r = [(\{0\}, \{0,2\})]$
- $p_l = [(\{n\}, \{n-2,n\})]$

Similarly, there are also two homtopy groups of exit paths from $P$ to $C_2$:

- $q_r = [(\{0\}, \{0,1\})]$
- $q_l = (\{n\}, \{n-1,n\})$

Combine with exit paths from $C_1$, $C_2$ to $S$:

- $c_1 = [(\{0,2\},\{0,1,2\})]$
- $c_2 = [(\{0,1\},\{0,1,2\})]$

Get two homotopy groups from $P$ to $S$:

- $p_r * c_1 = [(\{0\}, \{0,2\}, \{0,1,2\})] = [(\{0\}, \{0,1\}, \{0,1,2\})] = q_r * c_2$
- $p_l * c_1 = [(\{n\}, \{n-2,n\}, \{n-2,n-1,n\})] = [(\{n\}, \{n-1,n\}, \{n-2,n-1,n\})] = q_l * c_2$

:::

This example demonstrates that the stratum-level exit-path category captures the hierarchical relationships between strata while retaining their individual identities. Different equivalence classes of paths give rise to distinct morphisms between the same pair of strata.

::: {.proposition name="Acyclicity of the stratum-level exit-path category"}
The stratum-level exit-path category is acyclic; that is, every endomorphism is an identity morphism, and there are no non-trivial cycles between distinct strata.
:::

**Proof.**
We first show that every exit path from a stratum to itself is equivalent to a path lying entirely within that stratum.

Let
$$
p=(\sigma_0,\sigma_1,\ldots,\sigma_n)
$$
be an exit path from $S$ to itself. Let $S_i$ denote the stratum containing $\sigma_i$.

By the definition of an exit path, the sequence of strata is nondecreasing in the frontier order:
$$
S_0\leq S_1\leq\cdots\leq S_n.
$$
Since $S_0=S_n=S$, antisymmetry gives
$$
S_i=S
\qquad\text{for every }i.
$$
Thus, $p$ lies entirely within $S$.

Since $S$ is path-connected, every path lying entirely within $S$ is equivalent, under the endpoint equivalence relation, to a constant path. Hence every endomorphism is an identity morphism.

Now suppose there is a cycle of morphisms between distinct strata:
$$
S_0\longrightarrow S_1\longrightarrow\cdots
\longrightarrow S_n=S_0.
$$
Each morphism is represented by an exit path, so
$$
S_0\leq S_1\leq\cdots\leq S_n=S_0.
$$
By antisymmetry, all these strata must be equal, contradicting the assumption that the cycle is non-trivial.

Therefore, the category is acyclic. $\square$

The acyclicity of the stratum-level exit-path category establishes a natural hierarchical structure among strata. Moreover, its morphisms retain information about the different ways in which strata are incident. These observations provide the foundation for the abstract algebraic framework.
The preceding discussion of abstract polytopes reveals several distinct properties underlying their incidence structure: grading, boundedness, strong connectedness, and the diamond condition. These properties, however, do not all arise from the same source. Grading and boundedness describe the hierarchical organization of faces, whereas strong connectedness and the diamond condition impose additional restrictions on how faces are assembled and how their boundaries behave.

In the setting of stratified spaces, we seek a more flexible notion of incidence structure. In particular, strata need not be manifolds, and their incidence relations need not satisfy the diamond condition or the boundary identity $\partial^2=0$. For example, a configuration such as a sword in the stone, in which an edge of a triangle touches the interior of a disk, does not necessarily admit the usual manifold-like boundary structure. Requiring the diamond condition would therefore exclude configurations that are perfectly admissible as stratifications.

On the other hand, the acyclicity proposition established above shows that the stratum-level exit-path category already provides a natural hierarchical structure: morphisms encode directed incidence relations between strata, and non-trivial cycles are impossible. This suggests taking a bounded acyclic category as the underlying algebraic structure of incidence, retaining the directional and bounded nature of face relations while allowing more general incidence patterns.

We are thus led to the following definition.

::: {.definition name="Bounded category"}
A category $\mathcal{C}$ is **bounded** if it has exactly one initial object $\varnothing$ and exactly one terminal object $\mathbb{U}$. These are called the **improper objects** of $\mathcal{C}$, while all other objects are called **proper objects**.
:::

::: {.definition name="Abstract incidence structure"}
An **abstract incidence structure** is a bounded acyclic category $\mathcal{F}$.
:::

The correspondence between a bounded poset and a bounded acyclic category can be understood by comparing their defining properties:

1. **Irreflexivity:** In a poset, $a \not< a$. In an acyclic category, every endomorphism is an identity morphism.

2. **Asymmetry:** In a poset, if $a < b$, then $b \not< a$. Similarly, an acyclic category cannot have non-identity morphisms in both directions between two objects.

3. **Transitivity:** In a poset, if $a < b$ and $b < c$, then $a < c$. In a category, this corresponds to the composition of morphisms: given $\phi : P \to F$ and $\psi : F \to S$, their composite $\psi \circ \phi : P \to S$ exists.

4. **Least element / Initial object:** A bounded poset has a unique least element $\varnothing$, satisfying $\varnothing < a$ for every $a \neq \varnothing$. In a bounded acyclic category, this becomes a unique initial object $\varnothing$, with exactly one morphism $\varnothing \to F$ for every object $F$.

5. **Greatest element / Terminal object:** Similarly, a bounded poset has a unique greatest element $\mathbb{U}$, satisfying $a < \mathbb{U}$ for every $a \neq \mathbb{U}$. In a bounded acyclic category, this becomes a unique terminal object $\mathbb{U}$, with exactly one morphism $F \to \mathbb{U}$ for every object $F$.

The essential difference is that a poset allows at most one relation between any two elements, whereas a category may have multiple distinct morphisms between the same pair of objects. A bounded poset is therefore a **thin bounded acyclic category**. Conversely, by forgetting the distinctions between parallel morphisms, a bounded acyclic category induces an underlying bounded poset. In this sense, bounded acyclic categories generalize bounded posets.

The initial and terminal objects are introduced to provide a more consistent algebraic structure, analogous to the least and greatest elements of an abstract polytope.

The **initial object** $\varnothing$ can be interpreted as the stratum corresponding to the empty set, just as in an abstract polytope. The **terminal object** $\mathbb{U}$, however, requires a different interpretation. In an abstract polytope, the greatest face represents the polytope itself. This interpretation does not directly extend to our setting, since we do not restrict ourselves to a single uniform object; a stratified space may instead describe a more general configuration of objects. Nevertheless, we retain the terminal object for the sake of structural consistency. Its interpretation as a universe will be discussed later, in the context of additional structures.

Furthermore, we require the morphisms from the initial object and to the terminal object to be unique. This requirement is motivated by the connectedness condition imposed on strata in our geometric setting. As will be established later, when an incidence structure is constructed from a stratification and subsequently augmented with initial and terminal objects, the uniqueness of these morphisms captures the connectedness of the corresponding strata. Conversely, this provides a categorical characterization of connectedness through the incidence structure, without requiring connectedness to be stated as an independent categorical condition.

# Stratum-Level Exit-Path Category

# Local Incidence Structure
<!-- 
::: {.definition name="Locally conical stratification"}
A combinatorial stratification $\mathcal S$ of an abstract simplicial complex $K$ is **locally conical** if, for every point $x$ in a stratum $S$, there exist a neighborhood $U$ of $x$, a stratified space $L$, and a stratified homeomorphism
$$
\phi: U \longrightarrow B^m\times C(L),
$$
here, $B^m$ denotes an open ball in $\mathbb R^m$, and $C(L)$ denotes the open cone over $L$.
where $m=\dim S$, such that:

1. $\phi(S\cap U)=B^m\times\{v\}$, where $v$ is the cone vertex of $C(L)$.

2. The stratification on $U$ corresponds to the product stratification on $B^m\times C(L)$ induced by the stratification of $L$.

The stratified space $L$ is called a **link** of $S$ at $x$.
:::


::: {.definition name="Stratum link"}
Let $S$ be a stratum of a locally conical stratification $\mathcal S$.

For any point $x\in S$, choose a local conical neighborhood
$$
U\cong B^m\times C(L),
$$
where $m=\dim S$.

The stratified space $L$ is called the **link of $S$ at $x$**, denoted by
$$
\operatorname{Lk}_S(x).
$$

The strata of $\operatorname{Lk}_S(x)$ are induced by the strata of $\mathcal S$ incident to $S$.
In particular, a stratum $T$ with $S<T$ induces a stratum in $\operatorname{Lk}_S(x)$.

If the stratified homeomorphism type of $\operatorname{Lk}_S(x)$ is independent of $x\in S$, we call it the **link of $S$**, denoted by
$$
\operatorname{Lk}(S).
$$
:::


::: {.definition name="Local separation"}
Let $S<T$ be two strata, and let $x\in S$.

The stratum $T$ is said to be **locally separated by $S$ at $x$** if the stratum of $\operatorname{Lk}_S(x)$ induced by $T$ has more than one connected component.

If this property holds at every point of $S$, we simply say that $T$ is **locally separated by $S$**.
:::
 -->
