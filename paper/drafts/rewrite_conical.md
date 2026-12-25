---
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
...

## Conical stratified space

::: {.definition name="Stratification"}
Let $X$ be a Hausdorff topological space. A **(manifold) stratification** of $X$ is a locally finite partition
$$
\mathcal S=\{S_\alpha\}_{\alpha\in A}
$$
satisfying the following conditions:

1. **Manifold condition.** Each stratum $S_\alpha$ is a connected, locally closed topological manifold without boundary.

2. **Frontier condition.** For any $S_\alpha,S_\beta\in\mathcal S$,
   $$
   S_\alpha\cap\overline{S_\beta}\neq\varnothing
   \quad\Longrightarrow\quad
   S_\alpha\subseteq\overline{S_\beta}.
   $$

Here, closures are taken in $X$, and local finiteness means that every point of $X$ has a neighborhood intersecting only finitely many strata.

The frontier condition induces a partial order on $\mathcal S$:
$$
S_\alpha\leq S_\beta
\quad\Longleftrightarrow\quad
S_\alpha\subseteq\overline{S_\beta}.
$$
:::

::: {.definition name="Conically stratified space"}
Let $X$ be a finite-dimensional, paracompact Hausdorff space equipped with a locally finite stratification $\mathcal S$.

We say that $(X,\mathcal S)$ is **conically stratified** if, for every point $x\in S\in\mathcal S$, there exist:

- an open neighborhood $U$ of $x$;
- a nonnegative integer $d=\dim S$;
- a compact Hausdorff stratified space $(L,\mathcal T)$;
- a stratification-preserving homeomorphism
  $$
  \phi:U\longrightarrow\mathbb R^d\times C(L),
  $$
  such that $S\cap U$ is mapped onto $\mathbb R^d\times\{v\}$, where $v$ is the cone vertex of $C(L)$.

Here, the open cone is defined by
$$
C(L):=(L\times[0,1))/(L\times\{0\}),
$$
and its stratification is induced by the stratification of $L$.

In particular, the local stratification of $U$ is the product stratification of $\mathbb R^d$ and $C(L)$.
:::

::: {.remark name="Link"}
The space $L$ is called a **link** of the stratum at $x$. The conical condition requires the neighborhood of each point to be locally modeled on a product of a Euclidean space and a cone over a lower-dimensional stratified space.
:::

::: {.definition name="Exit path"}
Let $(X,\mathcal S)$ be a stratified space. A continuous path $\gamma:[0,1]\to X$ is an **exit path** if
$$
t\leq t'
\quad\Longrightarrow\quad
S(\gamma(t))\leq S(\gamma(t')),
$$
where $S(x)$ denotes the unique stratum containing $x$.
:::

::: {.definition name="Point-level exit-path category"}
Let $(X,\mathcal S)$ be a stratified space. Its **point-level exit-path category**, denoted by $\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)$, is defined as follows:

1. **Objects.** Points $x\in X$.

2. **Morphisms.** Morphisms from $x$ to $y$ are homotopy classes, relative to endpoints, of exit paths $\gamma:[0,1]\to X$ satisfying
   $$
   \gamma(0)=x,\qquad\gamma(1)=y.
   $$

3. **Composition.** Composition is induced by concatenation of paths.
:::

::: {.definition name="Constructible sheaf"}
A sheaf $\mathcal F$ of sets on $X$ is **$\mathcal S$-constructible** if its restriction to every stratum $S\in\mathcal S$ is locally constant.
:::

::: {.theorem name="Exit-path theorem"}
Let $(X,\mathcal S)$ be a conically stratified space. Then the category of $\mathcal S$-constructible sheaves of sets is equivalent to the category of functors from the point-level exit-path category to $\mathbf{Set}$:
$$
\operatorname{Sh}_{\mathcal S}(X)
\simeq
\operatorname{Fun}\bigl(
\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S),
\mathbf{Set}
\bigr).
$$
:::

::: {.definition name="Skeleton"}
A **skeleton** of a category $\mathcal C$ is a full subcategory $\mathcal C_0\subseteq\mathcal C$ containing exactly one object from each isomorphism class of objects of $\mathcal C$.

The inclusion functor
$$
\mathcal C_0\hookrightarrow\mathcal C
$$
is an equivalence of categories.
:::

::: {.lemma}
Suppose every stratum of $(X,\mathcal S)$ is path-connected. Two objects $x,y$ of $\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)$ are isomorphic if and only if they belong to the same stratum.
:::

**Proof.**  
Suppose $x$ and $y$ belong to the same stratum. Since the stratum is path-connected, there exists a path $\gamma$ within that stratum from $x$ to $y$. Both $\gamma$ and its reverse are exit paths, and their homotopy classes are mutually inverse.

Conversely, suppose $x$ and $y$ are isomorphic. Then there exist exit paths from $x$ to $y$ and from $y$ to $x$. The frontier condition implies
$$
S(x)\leq S(y)
\quad\text{and}\quad
S(y)\leq S(x).
$$
Since the induced relation is a partial order, we obtain $S(x)=S(y)$. $\square$

::: {.proposition name="Skeleton of the point-level exit-path category"}
Suppose every stratum of $(X,\mathcal S)$ is path-connected. Choose a representative point $x_S\in S$ for each stratum $S\in\mathcal S$. Then the full subcategory
$$
\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)_0
$$
whose objects are the chosen representatives is a skeleton of $\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)$.
:::

**Proof.**  
This follows directly from Lemma 8 and the definition of a skeleton. $\square$


## Stratum-level exit-path category

Throughout, let $(X,\mathcal S)$ be a conically stratified space. We write
$$
S\leq T
$$
if $S\subseteq\overline T$.

::: {.definition name="Holink"}
For $x\in S$ and $T\in\mathcal S$ with $S\leq T$, define
$$
\operatorname{Hol}(x,T)
=
\left\{
\gamma:[0,1]\to X
\;\middle|\;
\gamma(0)=x,\quad
\gamma((0,1])\subseteq T
\right\}.
$$
We equip this space with the compact-open topology.
:::

::: {.lemma name="Local holink transport"}
Let $S,T\in\mathcal S$, and let $q:[0,1]\to S$ be a path from $x$ to $y$.

Then there exists a homeomorphism
$$
q_*:\operatorname{Hol}(x,T)
\xrightarrow{\cong}
\operatorname{Hol}(y,T).
$$

Moreover, transport satisfies
$$
(\operatorname{id}_x)_*=\operatorname{id}
$$
and
$$
(q_2*q_1)_*=(q_2)_*\circ(q_1)_*.
$$
:::

**Proof.**

We first consider the case in which $q$ is contained in a single conical chart
$$
U\cong V\times C(L),
$$
where $V\subseteq S$ is an open ball and the source stratum corresponds to
$$
V\times\{\text{cone point}\}.
$$

The product structure gives a family of stratum-preserving homeomorphisms of $U$ moving points of $V$ while leaving the transverse cone coordinate unchanged.

After shrinking the chart if necessary, these homeomorphisms can be chosen to be supported in $U$. They therefore extend by the identity outside $U$.

In particular, a homeomorphism carrying $x$ to $y$ induces a homeomorphism
$$
\operatorname{Hol}(x,T)\longrightarrow
\operatorname{Hol}(y,T),
$$
by applying it pointwise to paths.

For a general path $q$, compactness of $[0,1]$ allows us to choose a subdivision
$$
0=t_0<t_1<\cdots<t_n=1
$$
such that each subpath
$$
q|_{[t_{i-1},t_i]}
$$
is contained in a conical chart.

Composing the corresponding local homeomorphisms gives the required transport.

The identity and composition properties follow from the corresponding properties of the local transports.
$\square$

::: {.remark name="Dependence on the transport path"}
The homeomorphism $q_*$ need not be independent of the choice of $q$.

For two paths $q_0,q_1:x\to y$, the difference between their transports is measured by the monodromy of the loop
$$
q_0*q_1^{-1}.
$$

This is precisely why we will impose trivial monodromy when defining morphisms between strata.
:::

::: {.lemma name="Holink-chain straightening"}
Let $S,T,R\in\mathcal S$ satisfy
$$
S\leq T\leq R.
$$
Suppose
$$
\gamma\in\operatorname{Hol}(x,T),
\qquad
\delta\in\operatorname{Hol}(\gamma(1),R).
$$

Then the concatenated path
$$
\gamma*\delta
$$
can be deformed, preserving its initial point and its exitness, into a path
$$
\eta\in\operatorname{Hol}(x,R).
$$
:::

**Proof.**

Put $y=\gamma(1)$.

The essential observation is that the later holink $\delta$ can be transported backwards along the portion of $\gamma$ lying in $T$.

Choose a conical neighborhood $U$ of $x$ of the form
$$
U\cong\mathbb R^d\times C(L),
$$
where $\mathbb R^d$ parametrizes the source stratum and $L$ is the transverse link.

By continuity of $\gamma$, there exists $\varepsilon>0$ such that
$$
\gamma([0,\varepsilon])\subset U.
$$

Write
$$
y_\varepsilon=\gamma(\varepsilon).
$$

The restriction
$$
\gamma|_{[\varepsilon,1]}
$$
is a path in $T$ from $y_\varepsilon$ to $y$.

By holink transport, we can transport $\delta$ backwards along this path, obtaining
$$
\delta_\varepsilon
\in\operatorname{Hol}(y_\varepsilon,R).
$$

Consequently, the original chain can be replaced by the chain
$$
\gamma|_{[0,\varepsilon]}*\delta_\varepsilon.
$$

We now work inside the conical neighborhood $U$.

The local conical structure identifies the transverse behavior of the first path with a path in the link $L$. Since the second path immediately enters $R$, its transverse behavior determines an exit from the corresponding stratum of $L$ toward the stratum corresponding to $R$.

Applying the same local straightening construction in the link, we deform the two-stage chain into a path whose positive-time part lies entirely in $R$.

Lifting this deformation through the cone gives a path
$$
\eta:[0,1]\to U
$$
such that
$$
\eta(0)=x,
\qquad
\eta((0,1])\subset R.
$$

Thus
$$
\eta\in\operatorname{Hol}(x,R).
$$

All deformations take place through exit paths: the initial point remains fixed, and the positive-time part lies in the appropriate higher stratum at each stage.

This proves the assertion.
$\square$

## old

Now construct local stratum level exit path category.

::: {.definition name="Local exit path"}
Let $(X,\mathcal S)$ be a stratified space, and let $x\in S\in\mathcal S$.

For an open neighborhood $U$ of $x$ and a stratum $T\in\mathcal S$, define
$$
\operatorname{Exit}_U(x,T)
$$
to be the space of exit paths $\gamma:[0,1]\to X$ satisfying
$$
\gamma(0)=x,\qquad
\gamma(1)\in T,\qquad
\gamma([0,1])\subseteq U.
$$

An element of $\operatorname{Exit}_U(x,T)$ is called a **$U$-local exit path** from $x$ to $T$.
:::

::: {.remark name="Neighborhood system"}
Let $\mathcal N_x$ denote the poset of open neighborhoods of $x$, ordered by reverse inclusion.

For $V\subseteq U$, inclusion induces a map
$$
\operatorname{Exit}_V(x,T)
\longrightarrow
\operatorname{Exit}_U(x,T).
$$

Thus, the spaces $\operatorname{Exit}_U(x,T)$ form a directed system indexed by $\mathcal N_x$.
:::

::: {.definition name="Germ of a local exit path"}
Let $(X,\mathcal S)$ be a stratified space, $x\in S\in\mathcal S$, and $T\in\mathcal S$.

The **local exit-path space** from $x$ to $T$ is defined by
$$
\operatorname{Exit}_{\mathrm{loc}}(x,T)
:=
\varinjlim_{U\in\mathcal N_x}
\operatorname{Exit}_U(x,T).
$$

An element of $\operatorname{Exit}_{\mathrm{loc}}(x,T)$ is called a **germ of a local exit path** from $x$ to $T$.
:::

::: {.remark name="Interpretation of germs"}
Two local exit paths $\gamma_0$ and $\gamma_1$ represent the same germ if there exists an open neighborhood $U$ of $x$ containing both paths such that they are homotopic through exit paths contained in $U$, with the initial point fixed and the endpoint allowed to vary within $T$.

In particular, the local exit-path space identifies paths that are homotopic inside some common neighborhood of their initial point.
:::

::: {.lemma name="Conical shrinking"}
Let $(X,\mathcal S)$ be a conically stratified space, and let $x\in S\in\mathcal S$.

Choose a conical chart
$$
\phi:U\overset{\cong}{\longrightarrow}
\mathbb R^d\times C(L)
$$
centered at $x$, where $\phi(x)=(0,v)$.

For $\lambda\in(0,1]$, define
$$
h_\lambda:\mathbb R^d\times C(L)
\longrightarrow
\mathbb R^d\times C(L)
$$
by
$$
h_\lambda(u,[l,r])
=
(\lambda u,[l,\lambda r]),
\qquad
h_\lambda(u,v)=(\lambda u,v).
$$

Then $h_\lambda$ preserves every stratum of the product stratification. Moreover, the family
$$
h_t(u,[l,r])
=
((1-t+t\lambda)u,
[l,(1-t+t\lambda)r]),
\qquad t\in[0,1],
$$
defines a stratification-preserving homotopy from the identity to $h_\lambda$.
:::

::: {.proposition name="Invariance under conical shrinking"}
Let $(X,\mathcal S)$ be a conically stratified space, and let $x\in S\in\mathcal S$.

Choose a conical neighborhood $U$ of $x$, with a conical chart
$$
\phi:U\overset{\cong}{\longrightarrow}
\mathbb R^d\times C(L).
$$

For every sufficiently small conical neighborhood $U'\subseteq U$ of $x$ and every stratum $T\in\mathcal S$, the inclusion
$$
\operatorname{Exit}_{U'}(x,T)
\hookrightarrow
\operatorname{Exit}_U(x,T)
$$
induces a bijection
$$
\pi_0\bigl(\operatorname{Exit}_{U'}(x,T)\bigr)
\overset{\cong}{\longrightarrow}
\pi_0\bigl(\operatorname{Exit}_U(x,T)\bigr).
$$
:::

**Proof.**

We prove surjectivity and injectivity separately.

**Surjectivity.**

Let
$$
\gamma\in\operatorname{Exit}_U(x,T).
$$

Since $[0,1]$ is compact, the image of $\phi\circ\gamma$ is compact. Consequently, there exist constants $M,R>0$ such that
$$
\|u(\gamma(t))\|\leq M,
\qquad
r(\gamma(t))\leq R
$$
for all $t\in[0,1]$.

Choose $\lambda\in(0,1]$ sufficiently small such that
$$
\lambda M<\varepsilon,
\qquad
\lambda R<\varepsilon,
$$
where $U'$ corresponds to
$$
B_\varepsilon(0)\times C_{<\varepsilon}(L).
$$

Then the path
$$
\gamma_\lambda
=
\phi^{-1}\circ h_\lambda\circ\phi\circ\gamma
$$
is contained in $U'$.

By the preceding lemma, the homotopy from the identity to $h_\lambda$ induces a homotopy through exit paths from $\gamma$ to $\gamma_\lambda$.

Since $h_\lambda$ preserves every stratum, the endpoint remains in $T$. Moreover, the initial point $x$ remains fixed.

Thus, every path component of $\operatorname{Exit}_U(x,T)$ contains a representative in $\operatorname{Exit}_{U'}(x,T)$.

**Injectivity.**

Suppose that
$$
\gamma_0,\gamma_1\in\operatorname{Exit}_{U'}(x,T)
$$
are homotopic through exit paths in $U$.

Let
$$
H:[0,1]\times[0,1]\longrightarrow U
$$
be such a homotopy, satisfying
$$
H(0,s)=x,
\qquad
H(1,s)\in T.
$$

Since $[0,1]^2$ is compact, the image of $\phi\circ H$ is compact. Hence, there exists $\lambda\in(0,1]$ sufficiently small such that
$$
h_\lambda\circ\phi\circ H
$$
takes values in
$$
B_\varepsilon(0)\times C_{<\varepsilon}(L).
$$

Therefore, the scaled homotopy gives a homotopy in $U'$ between
$$
\gamma_{0,\lambda}
=
\phi^{-1}\circ h_\lambda\circ\phi\circ\gamma_0
$$
and
$$
\gamma_{1,\lambda}
=
\phi^{-1}\circ h_\lambda\circ\phi\circ\gamma_1.
$$

On the other hand, since $\gamma_0$ and $\gamma_1$ already lie in $U'$, the scaling homotopy from the identity to $h_\lambda$ remains inside $U'$ when applied to either path.

Consequently,
$$
\gamma_0\simeq\gamma_{0,\lambda}
\simeq\gamma_{1,\lambda}
\simeq\gamma_1
$$
through exit paths in $U'$.

This proves injectivity. $\square$

::: {.corollary name="Computation of local exit-path classes"}
Let $(X,\mathcal S)$ be a conically stratified space, and let $x\in S\in\mathcal S$.

For any conical neighborhood $U$ of $x$ and any stratum $T\in\mathcal S$, the natural map
$$
\pi_0\bigl(\operatorname{Exit}_U(x,T)\bigr)
\longrightarrow
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(x,T)\bigr)
$$
is a bijection.
:::

**Proof.**

The conical neighborhoods contained in $U$ form a cofinal subsystem of the neighborhood system $\mathcal N_x$.

By the preceding proposition, the inclusion
$$
\operatorname{Exit}_{U'}(x,T)
\hookrightarrow
\operatorname{Exit}_U(x,T)
$$
induces a bijection on path components for every sufficiently small conical neighborhood $U'\subseteq U$.

Therefore,
$$
\begin{aligned}
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(x,T)\bigr)
&=
\varinjlim_{V\in\mathcal N_x}
\pi_0\bigl(\operatorname{Exit}_V(x,T)\bigr)\\
&\cong
\pi_0\bigl(\operatorname{Exit}_U(x,T)\bigr).
\end{aligned}
$$
$\square$

::: {.remark name="Role of conical structure"}
The definition of local exit paths does not require conical structure. It applies to arbitrary stratified spaces.

Conical structure guarantees that shrinking a conical neighborhood does not change the homotopy classes of local exit paths. Consequently, the local exit-path classes can be computed inside any sufficiently small conical neighborhood.

Thus, conical structure provides a local geometric model for studying the local incidence relations between strata.
:::

::: {.proposition name="Transport of local exit-path classes"}
Let $(X,\mathcal S)$ be a conically stratified space, and let $S,T\in\mathcal S$.

For every path
$$
q:[0,1]\to S,
$$
the path $q$ induces a bijection
$$
q_*:
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(q(0),T)\bigr)
\overset{\cong}{\longrightarrow}
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(q(1),T)\bigr).
$$

Moreover, this bijection satisfies the following properties:

1. If $q$ is constant, then $q_*=\operatorname{id}$.

2. If $q_1$ and $q_2$ are composable paths in $S$, then
$$
(q_2*q_1)_*=(q_2)_*\circ(q_1)_*.
$$

3. If $q_0$ and $q_1$ are homotopic relative to endpoints, then
$$
(q_0)_*=(q_1)_*.
$$
:::

**Proof.**

We first construct the transport locally.

Let $x=q(0)$ and $y=q(1)$. Since $q([0,1])$ is compact, we may choose a subdivision
$$
0=s_0<s_1<\cdots<s_n=1
$$
such that each subpath
$$
q_i:=q|_{[s_{i-1},s_i]}
$$
is contained in a conical neighborhood $U_i$ of $S$.

Consider one such subpath $q_i$. Choose a conical chart
$$
U_i\cong \mathbb R^d\times C(L),
$$
in which the stratum $S$ corresponds to $\mathbb R^d\times\{v\}$, where $v$ is the cone point.

Write
$$
q_i(s)=(u_s,v).
$$

For a sufficiently small neighborhood of $q_i(0)$, the product structure allows us to translate local exit paths in the $\mathbb R^d$-direction.

More precisely, if
$$
\gamma(t)=(u_0,z(t))
$$
is a local exit path beginning at $q_i(0)$, define
$$
\gamma_s(t):=(u_s,z(t)).
$$

After shrinking the neighborhoods if necessary, this gives a continuous family of local exit paths. Consequently, it induces a map
$$
(q_i)_*:
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(q_i(0),T)\bigr)
\longrightarrow
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(q_i(1),T)\bigr).
$$

The same construction applied to the reversed path $q_i^{-1}$ gives an inverse, since translating first from $q_i(0)$ to $q_i(1)$ and then back is homotopic to the identity through translations in the $\mathbb R^d$-direction.

Thus $(q_i)_*$ is a bijection.

Composing these bijections, we obtain
$$
q_*=(q_n)_*\circ\cdots\circ(q_1)_*.
$$

The composition property follows from the construction. In particular, the transport along a concatenation is the composition of the transports along its constituent paths.

Finally, a homotopy of paths in $S$ can be subdivided into sufficiently small pieces lying in conical neighborhoods. Within each such neighborhood, transport is given by translation in the $\mathbb R^d$-direction. Hence homotopic paths relative to endpoints induce the same bijection on connected components.

This proves all the assertions.
$\square$


::: {.definition name="Transport equivalence of local exit-path classes"}
Let $(X,\mathcal S)$ be a conically stratified space, and let $S,T\in\mathcal S$.

Define
$$
E(S,T)
:=
\coprod_{x\in S}
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(x,T)\bigr).
$$

For
$$
(x,[p]),(y,[p'])\in E(S,T),
$$
we say that $(x,[p])$ and $(y,[p'])$ are **transport equivalent**, written
$$
(x,[p])\sim(y,[p']),
$$
if there exists a path $q:[0,1]\to S$ from $x$ to $y$ such that
$$
q_*([p])=[p'].
$$

The set of transport equivalence classes is denoted by
$$
\operatorname{Hom}(S,T)
:=
E(S,T)/{\sim}.
$$
:::

::: {.remark name="Monodromy"}
For a loop $q$ in $S$ based at $x$, transport induces an automorphism
$$
q_*:
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(x,T)\bigr)
\longrightarrow
\pi_0\bigl(\operatorname{Exit}_{\mathrm{loc}}(x,T)\bigr).
$$

This automorphism need not be the identity. Nevertheless, the orbit construction identifies local exit-path classes related by such monodromy.

Consequently, the stratum-level morphism set retains the local incidence information while discarding the global topology of the source stratum.
:::

::: {.definition name="Composition of stratum-level exit paths"}
Let
$$
\alpha\in\operatorname{Hom}(S,T),
\qquad
\beta\in\operatorname{Hom}(T,R).
$$

Choose representatives
$$
p:[0,1]\to X,
\qquad
r:[0,1]\to X,
$$
where $p$ is a local exit path from $x\in S$ to $z\in T$, and $r$ is a local exit path from $y\in T$ to $R$.

Choose a path
$$
q:[0,1]\to T
$$
from $z$ to $y$.

By local transport, there exists a local exit path $r_z$ beginning at $z$ such that
$$
q*r_z\simeq r,
$$
where the homotopy fixes the initial point and allows the terminal point to move.

We define
$$
\beta\circ\alpha:=[p*r_z].
$$

Here $[p*r_z]$ denotes the transport equivalence class of the resulting concatenation.
:::

::: {.proposition name="Well-definedness of composition"}
The composition defined above is independent of:

1. the choice of representatives $p$ and $r$;
2. the choice of the connecting path $q$ in $T$;
3. the choice of the transported representative $r_z$.
:::

**Proof.**

We consider the three choices separately.

First, suppose that $p'$ is another representative of $\alpha$. By transport equivalence, there exists a path $a$ in $S$ such that
$$
a_*([p])=[p'].
$$
Thus replacing $p$ by $p'$ does not change the transport equivalence class of the concatenation.

Similarly, replacing $r$ by another representative of $\beta$ does not change the resulting class, since the equivalence relation identifies local exit-path classes related by transport in $T$.

Second, let $q'$ be another path in $T$ from $z$ to $y$. The two connecting paths differ by the loop
$$
\ell=q*(q')^{-1}
$$
based at $z$, up to endpoint-preserving homotopy.

The corresponding transported exit-path classes therefore differ by the monodromy action of $\ell$. By the definition of transport equivalence, these classes represent the same element of $\operatorname{Hom}(T,R)$.

Third, different choices of $r_z$ represent the same connected component of the local exit-path space, by the transport construction. Hence they give the same resulting equivalence class.

Therefore the composition is well-defined.
$\square$

::: {.proposition name="Associativity of composition"}
The composition of stratum-level exit paths is associative.
:::

**Proof.**

Let
$$
\alpha\in\operatorname{Hom}(S,T),\qquad
\beta\in\operatorname{Hom}(T,R),\qquad
\gamma\in\operatorname{Hom}(R,Q).
$$

Choose representatives and transport them so that the consecutive exit paths have matching endpoints.

Both
$$
\gamma\circ(\beta\circ\alpha)
$$
and
$$
(\gamma\circ\beta)\circ\alpha
$$
are represented by the concatenation of the same three exit paths, with possibly different parenthesizations.

Since concatenation of paths is associative up to reparametrization, the two representatives determine the same transport equivalence class.

Thus
$$
\gamma\circ(\beta\circ\alpha)
=
(\gamma\circ\beta)\circ\alpha.
$$
$\square$

::: {.definition name="Stratum-level exit-path category"}
The **stratum-level exit-path category**
$$
\operatorname{Exit}_{\mathrm{str}}(X,\mathcal S)
$$
is the category whose:

- objects are the strata $S\in\mathcal S$;
- morphisms are the sets $\operatorname{Hom}(S,T)$ defined by transport equivalence classes of local exit paths;
- composition is induced by concatenation after local transport;
- identity morphisms are represented by constant paths in each stratum.
:::


Now show that stratum-level exit-path category is stratumwise quotient of point-level exit-path category.

::: {.definition name="Stratumwise subgroupoid"}
Let $(X,\mathcal S)$ be a stratified space.

The **stratumwise subgroupoid**
$$
\mathcal G\subseteq\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)
$$
is the subgroupoid with the same objects as $\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)$, whose morphisms are represented by paths entirely contained in a single stratum.

In particular, for $x,y\in S$, we have
$$
\operatorname{Hom}_{\mathcal G}(x,y)
\cong
\Pi_1(S)(x,y),
$$
where $\Pi_1(S)$ denotes the fundamental groupoid of $S$.
:::

::: {.definition name="Stratumwise orbit equivalence"}
Let
$$
f:x\longrightarrow y,
\qquad
f':x'\longrightarrow y'
$$
be morphisms in $\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)$.

We say that $f$ and $f'$ are **stratumwise equivalent**, written
$$
f\sim_{\mathcal G}f',
$$
if there exist morphisms
$$
a:x\longrightarrow x',
\qquad
b:y\longrightarrow y'
$$
in $\mathcal G$ such that
$$
f'=b\circ f\circ a^{-1}.
$$
:::

::: {.definition name="Orbit stratum-level exit-path category"}
The **orbit stratum-level exit-path category**
$$
\operatorname{Exit}_{\mathrm{orb}}(X,\mathcal S)
$$
is defined as follows.

Its objects are the strata $S\in\mathcal S$.

For two strata $S,T\in\mathcal S$, define
$$
\operatorname{Hom}_{\operatorname{Exit}_{\mathrm{orb}}(X,\mathcal S)}(S,T)
:=
\left(
\coprod_{\substack{x\in S\\y\in T}}
\operatorname{Hom}_{\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)}(x,y)
\right)\big/\sim_{\mathcal G}.
$$

Composition is induced by composition in
$\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)$.
:::

::: {.proposition name="Well-definedness of the orbit category"}
The construction
$$
\operatorname{Exit}_{\mathrm{orb}}(X,\mathcal S)
$$
defines a category.
:::

**Proof.**

We first verify that composition is well-defined.

Let
$$
[f]\in\operatorname{Hom}(S,T),
\qquad
[g]\in\operatorname{Hom}(T,R).
$$

Choose representatives
$$
f:x\longrightarrow y,
\qquad
g:z\longrightarrow w,
$$
where $x\in S$, $y,z\in T$, and $w\in R$.

Since $y$ and $z$ belong to the same stratum, there exists an isomorphism
$$
h:y\longrightarrow z
$$
in $\mathcal G$.

Define
$$
[g]\circ[f]:=[g\circ h\circ f].
$$

We show that this definition is independent of all choices.

First, suppose that $h':y\to z$ is another isomorphism in $\mathcal G$.

Then
$$
h'\circ h^{-1}:z\longrightarrow z
$$
belongs to $\mathcal G$, and hence
$$
g\circ h'\circ f
=
(g\circ h'\circ h^{-1})\circ h\circ f.
$$

Thus the two composites are equivalent under $\sim_{\mathcal G}$.

Next, suppose that we replace $f$ and $g$ by equivalent representatives
$$
f'=b\circ f\circ a^{-1},
\qquad
g'=d\circ g\circ c^{-1},
$$
where $a,b,c,d$ belong to $\mathcal G$.

Choose the connecting isomorphism
$$
h':y'\longrightarrow z'
$$
between the target of $f'$ and the source of $g'$ by setting
$$
h'=c\circ h\circ b^{-1}.
$$

Then
$$
\begin{aligned}
g'\circ h'\circ f'
&=
d\circ g\circ c^{-1}
\circ c\circ h\circ b^{-1}
\circ b\circ f\circ a^{-1}\\
&=
d\circ(g\circ h\circ f)\circ a^{-1}.
\end{aligned}
$$

Since $a$ and $d$ belong to $\mathcal G$, the resulting composite is equivalent to $g\circ h\circ f$.

Therefore composition is well-defined.

For associativity, consider three composable morphisms represented by
$$
f:x\to y,\qquad
g:z\to w,\qquad
k:u\to v.
$$

Choose isomorphisms
$$
h:y\to z,\qquad
j:w\to u
$$
in $\mathcal G$.

Both parenthesizations are represented by
$$
k\circ j\circ g\circ h\circ f.
$$

Hence composition is associative.

Finally, the identity morphism of a stratum $S$ is represented by the identity morphism of any point $x\in S$:
$$
\operatorname{id}_S:=[\operatorname{id}_x].
$$

This is independent of the choice of $x$, since any two points in $S$ are isomorphic in $\mathcal G$.

The identity axioms follow immediately from the identity axioms in the point-level category.

Thus $\operatorname{Exit}_{\mathrm{orb}}(X,\mathcal S)$ is a category.
$\square$

::: {.proposition name="Canonical quotient functor"}
There is a canonical functor
$$
Q:
\operatorname{Exit}_{\mathrm{pt}}(X,\mathcal S)
\longrightarrow
\operatorname{Exit}_{\mathrm{orb}}(X,\mathcal S)
$$
defined on objects by
$$
Q(x)=S_x,
$$
where $S_x$ is the stratum containing $x$, and on morphisms by
$$
Q([p])=[p].
$$

The functor $Q$ is essentially surjective and full.

Moreover, it sends every morphism in $\mathcal G$ to an identity morphism.
:::

**Proof.**

Essential surjectivity follows because every stratum contains a point.

Let $S,T\in\mathcal S$ and let
$$
\alpha\in
\operatorname{Hom}_{\operatorname{Exit}_{\mathrm{orb}}(X,\mathcal S)}(S,T).
$$

By definition, $\alpha$ has a representative
$$
p:x\longrightarrow y
$$
with $x\in S$ and $y\in T$.

Thus
$$
Q([p])=\alpha,
$$
so $Q$ is full.

Finally, if $a:x\to y$ belongs to $\mathcal G$, then
$$
Q(a)=[a]=[\operatorname{id}_x]
=\operatorname{id}_{S_x}.
$$

This completes the proof.
$\square$

