---
title: The stratum-level incidence category
subtitle: "Working note for Paper B: chains of morphisms, the right quotient, and the homology level"
date: 2026-12-26
documentclass: article
header-includes: |
    \usepackage{fullpage}
---

This note answers three questions of yw about Section 4 of Paper B.

**1. With monodromy, branches cannot be named consistently along a stratum. How do chains of morphisms correspond to exit paths, and how do chains landing on different simplices connect?** (Sections 1–7)

- Replace names by *sheets*: components of nested chains of simplices. Along a stratum the sheets form a covering, and straightening is its path lifting.
- A naming is a choice of paths to a base simplex. It jumps by a cocycle, and names on the two sides of a jump are related by commuting squares.
- Two chains of morphisms are joined by a ladder of such squares if and only if their nested chains are joined by a path. This is true in the exit-path category, but false in the current incidence category $\mathcal I=\operatorname{Ex}/\ker\Phi$.

**2. Is a plain category on the level of strata enough?** (Sections 8–12) Yes, with the right quotient of the exit-path category, the **recursive quotient** $\mathcal I^{\mathrm r}$: from the maximal strata downwards, kill the loops that act trivially on the morphisms that are left. It has finite Hom-sets, chains of morphisms correspond to nested chains (Theorem 10), the part above $\sigma$ is the incidence category of its link (Theorem 11), and every finite directed category without invisible automorphisms arises (Theorem 13).

**3. Can it be based on homology, which is computable?** (Sections 13–16) Yes, with one more condition. Homology transport alone is not enough: there is a counterexample with monodromy group $S_5$. What is missing is the **loop condition**, a finite check. It is automatic for nilpotent monodromy groups and in low dimensions. With both conditions, Paper A's algorithm still gives the coarsest connected refinement (Theorem 18).

**Recommendation.** Assume homology transport and the loop condition, and define the incidence category as $\mathcal I^{\mathrm r}$ (Section 18). Section 22 gives a uniform definition for all transport classes, which contains both conditions and is used in Paper B.

**Status.** Paper B, Sections 4 and 5, is now written on this basis. There $K_S$ is defined directly in $\operatorname{Ex}$, which needs only branch transport; the loop condition enters when morphisms are compared with links. The last step of Theorem 13, on subdivision, is also proved there.

The proofs are given here, except for that step. Open points are collected in Section 21.

*Setting.* $\mathcal S$ is a stratification of $K$ with connected strata and at least local branch transport, $P$ is the poset of proper simplices, and notation is that of Paper B. "Neighbours" are comparable elements of a poset.

# 1. Nested chains and sheets

Let $s=(S_0<\dots<S_n)$ be a strictly increasing sequence of strata.

**Definition.** $N(s)$ is the poset of **nested chains** $\mu=(\mu_0\subsetneq\dots\subsetneq\mu_n)$, $\mu_i\in S_i$, ordered entry by entry: $\mu\leq\mu'$ if $\mu_i\subseteq\mu_i'$ for all $i$. The simplex $\mu_0$ is the **foot**.

**Definition.** For $\rho\in P$ with $\mathcal S(\rho)\leq S_0$, the set of **sheets** over $s$ at $\rho$ is
$$
\Lambda^{s}(\rho)=\pi_0\{\mu\in N(s)\mid \rho\subseteq\mu_0\}.
$$

- For $s=(T)$ this is $\Lambda^T(\rho)$ of Paper B: the branches of $T$ at $\rho$, or one point if $\rho\in T$.
- If $\rho\in S_0$, every such $\mu$ is a neighbour of $(\rho,\mu_1,\dots,\mu_n)$, so $\Lambda^s(\rho)$ is the set of components of the nested chains with foot $\rho$.
- If $S=\mathcal S(\rho)<S_0$, prepending $\rho$ gives a bijection $\kappa:\Lambda^{s}(\rho)\cong\Lambda^{(S<s)}(\rho)$, natural for inclusions $\rho\subseteq\rho'$ inside $S$.

For $\rho\subseteq\rho'$ there is an inclusion of the posets, hence a map $\Lambda^s(\rho')\to\Lambda^s(\rho)$. So $\Lambda^s$ is a functor on $P_{\leq S_0}^{\mathrm{op}}$, with no choices made.

**A sheet is more than a branch.** A chain $\sigma\subset\rho_1\subset\rho_2$ gives a branch $X_1$ of $S_1$ and a branch $X_2$ of $S_2$ at $\sigma$, but one pair $(X_1,X_2)$ may carry several sheets. For the Möbius band of Section 7 there is one branch of each, and two sheets.

# 2. Sheets are transported

**Definition.** $\mathcal S$ has **sheet transport** if $\Lambda^s(\rho')\to\Lambda^s(\rho)$ is bijective for all $\rho\subseteq\rho'$ in one stratum $S$ and all $s$ with $S\leq S_0$. By $\kappa$ it suffices to take $S<S_0$. The case $s=(T)$ is local branch transport.

**Theorem 1.** Local homology transport implies sheet transport.

*Proof.* Let $\rho\subseteq\rho'$ in $S$ and $s=(S_1<\dots<S_n)$ with $S<S_1$. Put $D=\Delta(F_\rho(\{S_1,\dots,S_n\}))$ and let $D'\subseteq D$ be the union of the subcomplexes $D_i=\Delta(F_\rho(\{S_j\mid j\neq i\}))$. Labels increase along chains, so a simplex of $D$ outside $D'$ is a chain $c=c_1<\dots<c_n$ with every $c_i$ nonempty and labelled $S_i$.

*Step 1.* Let $M$ be the union of the cells $|c_1|\times\dots\times|c_n|$ in $\prod_i\Delta(F_\rho(S_i))$. Removing a vertex from $c_i$ gives a face of the cell if $|c_i|>1$, and a simplex of $D'$ if $|c_i|=1$. Up to the sign $(-1)^{\sum(i-1)\dim c_i}$ on generators, $C_*(D,D')$ is therefore the cellular chain complex of $M$ shifted by $n-1$, so $H_{k}(D,D')\cong H_{k-n+1}(M)$, naturally for the restriction maps.

*Step 2.* The intersections of the $D_i$ are complexes $\Delta(F_\rho(\mathcal U))$ with $\mathcal U$ a chain of strata, or empty. Restriction is a homology isomorphism on each of them and on $D$, by local homology transport. By Mayer–Vietoris and the five lemma it is one on $D'$ and on $(D,D')$. By Step 1 it is one on $M$, and in degree $0$ it is a bijection $\pi_0(M_{\rho'})\cong\pi_0(M_\rho)$.

*Step 3.* $\pi_0(M)$ is the set of components of the poset of chains $c$ under inclusion. Sending $c$ to any selection $(\rho\subsetneq\rho\cup x_1\subsetneq\dots\subsetneq\rho\cup x_n)$, $x_i\in c_i$, gives a well-defined map to the components of nested chains with foot $\rho$: two selections from one $c$ differ by moves of single entries inside a chain, and a selection from $c$ is one from every $c'\supseteq c$. It is surjective. For injectivity let $\mu\leq\mu'$ be nested chains with foot $\rho$. Replace $\mu_n$ by $\mu'_n$, then $\mu_{n-1}$ by $\mu'_{n-1}$, and so on. At each step the old and the new entry fit into one chain with the others, because $\mu_{i-1}\subseteq\mu_i\subseteq\mu'_i\subseteq\mu'_{i+1}$. So $\mu$ and $\mu'$ come from one component. $\square$

**Branch transport is not enough.** See the cone in Section 7. The reason is that a branch $X$ at $\rho$ may contain a loop that is not in the corresponding branch at $\rho'$; going around it can join two sheets. This is a second reason, besides heredity, for Paper A to test homology on chains of strata and not one stratum at a time.

# 3. The covering, and straightening as path lifting

Fix $s=(S_0<\dots<S_n)$ and assume sheet transport. Let
$$
E_s=\{(\rho,x)\mid\rho\in S_0,\ x\in\Lambda^s(\rho)\},\qquad(\rho,x)\leq(\rho',x')\iff\rho\subseteq\rho'\text{ and }x'\mapsto x .
$$

**Proposition 2.**

1. $E_s\to S_0$ is a covering: for every $(\rho,x)$ and every neighbour $\rho'$ of $\rho$ in $S_0$ there is exactly one neighbour $(\rho',x')$ of $(\rho,x)$. So a path in $S_0$ lifts uniquely, and homotopic paths have lifts with the same end.
2. Two nested chains lie in one component of $N(s)$ if and only if their sheets lie in one component of $E_s$. Hence $\pi_0N(s)\cong\Lambda^s(\sigma)/\pi_1(S_0,\sigma)$: the sheets up to monodromy.

*Proof.* (1) is bijectivity of $\Lambda^s(\rho')\to\Lambda^s(\rho)$, together with functoriality on chains $\rho\subseteq\rho'\subseteq\rho''$, which gives homotopy invariance. (2) $\mu\mapsto(\mu_0,[\mu])$ is order-preserving, so it maps components to components. It is surjective, the nested chains over one point $(\rho,x)$ are connected by definition, and if $\rho\subseteq\rho'$ and $x'\mapsto x$, then for $\mu'$ representing $x'$ the chain $(\rho,\mu'_1,\dots,\mu'_n)$ represents $x$ and is a neighbour of $\mu'$. $\square$

So "move the foot along a path in $S_0$ and let the chain follow" is well defined on sheets. The lemma on pushing a path into a higher stratum is the case $n=1$. It produces *some* lift, and its choices ($\eta_0$, the path $\gamma$) are choices of a representative of one sheet. **Straightening** a chain of morphisms means representing it by a nested chain; **connecting** two chains at different feet means lifting a path between the feet.

# 4. Names, jumps and squares

A naming is a choice, for every stratum $S$, of a base simplex $\sigma_S$ and of a path $\gamma_\rho$ in $S$ from $\sigma_S$ to every $\rho\in S$, with $\gamma_{\sigma_S}$ constant. Let $\mathcal C$ be $\operatorname{Ex}(\mathcal S)$ or a quotient of it.

- The **name** of a morphism $f:\rho\to\eta$ is $\gamma_\eta^{-1}\circ f\circ\gamma_\rho:\sigma_{\mathcal S(\rho)}\to\sigma_{\mathcal S(\eta)}$, a morphism of the skeleton.
- The **jump** between neighbours $\rho,\rho'\in S$ is the name of the step, $g_{\rho\rho'}=\gamma_{\rho'}^{-1}\circ\langle(\rho,\rho')\rangle\circ\gamma_\rho\in\operatorname{Aut}(\sigma_S)$.

**Proposition 3.**

1. *Cocycle.* $g_{\rho'\rho''}\,g_{\rho\rho'}=g_{\rho\rho''}$ for $\rho\subseteq\rho'\subseteq\rho''$ in $S$.
2. *Moving the cuts.* Replacing $\gamma_\rho$ by $\gamma_\rho\circ h_\rho^{-1}$ changes $g_{\rho\rho'}$ to $h_{\rho'}\,g_{\rho\rho'}\,h_\rho^{-1}$. All jumps can be made trivial if and only if $\operatorname{Aut}(\sigma_S)$ is trivial.
3. *Square.* If $\rho_0\subset\rho_1$ and $\rho_0'\subset\rho_1'$ are neighbours in $N(S_0<S_1)$ with names $f$ and $f'$, then
$$
f'\circ g_{\rho_0\rho_0'}=g_{\rho_1\rho_1'}\circ f .
$$
4. *Ladder.* For neighbours $\mu,\mu'\in N(s)$ with named chains $(f_i)$ and $(f'_i)$, the jumps $g_i=g_{\mu_i\mu'_i}$ satisfy $f'_i\circ g_{i-1}=g_i\circ f_i$ for all $i$. Ladders of composable neighbours are multiplied rung by rung.

*Proof.* (1), (3) and (4) are functoriality of $\langle\cdot\rangle$ on commuting squares of inclusions, conjugated by the $\gamma$'s. (2) The formula is immediate. If all jumps are trivial, so is every loop at $\sigma_S$, being a product of jumps up to conjugation; the converse is clear. $\square$

This is the discontinuity: the name of a sheet is constant where the jumps are $1$ and changes by the square where they are not. The cuts can be moved but not removed. The sheet itself never jumps.

**Definition.** A **ladder** between chains of morphisms $(\rho_0\xrightarrow{f_1}\dots\xrightarrow{f_n}\rho_n)$ and $(\rho_0'\xrightarrow{f_1'}\dots\xrightarrow{f_n'}\rho_n')$ is a family of isomorphisms $a_i:\rho_i\to\rho'_i$ with $f_i'\circ a_{i-1}=a_i\circ f_i$, that is, an isomorphism of chains.

# 5. The quotient that remembers sheets

Assume sheet transport. By Section 1, $\Lambda^s$ is a functor on $P^{\mathrm{op}}_{\leq S_0}$ that inverts the inclusions inside strata, so, as for $\Lambda^T$ in Paper B, it extends to $\operatorname{Ex}(\mathcal S)_{\leq S_0}^{\mathrm{op}}$.

**Definition.**
$$
\Phi^+(\sigma)=\coprod_{s:\ \mathcal S(\sigma)\leq S_0}\Lambda^s(\sigma),
\qquad
\mathcal I^+(\mathcal S)=\operatorname{Ex}(\mathcal S)/\ker\Phi^+ .
$$

The current $\Phi$ is the part with $n=0$, so there are full functors $\operatorname{Ex}\to\mathcal I^+\to\mathcal I$.

**Proposition 4.** $\mathcal I^+(\mathcal S)$ is a category; its automorphism groups are finite; and for $\mathcal S(\sigma)<T=\mathcal S(\tau)$, $\operatorname{Hom}(\sigma,\tau)/\operatorname{Aut}(\tau)\cong\Lambda_\sigma(T)$.

*Proof.* The kernel of a functor is a congruence. $\Phi^+(\sigma)$ is finite, since $\operatorname{lk}_K(\sigma)$ is, and $\operatorname{Aut}(\sigma)$ acts faithfully on it. In $\operatorname{Ex}$, two morphisms with the same branch differ by a loop in $T$; and the branch is part of $\Phi^+$. $\square$

So this quotient is as canonical and finite as the current one. It is an intermediate step: it is what chains need (Section 6), but it is still too coarse for links, and Section 8 refines it. (The notation clashes with $\mathcal I^+$ for the category with the improper stratum added.)

# 6. Chains of morphisms are nested chains

**Lemma 5.** Let $\mathcal C$ be $\operatorname{Ex}(\mathcal S)$ or a quotient of it. Every chain $\sigma=\sigma_0\xrightarrow{f_1}\sigma_1\to\dots\xrightarrow{f_n}\sigma_n$ in $\mathcal C$ with $\mathcal S(\sigma_{i-1})<\mathcal S(\sigma_i)$ is joined to a nested chain with foot $\sigma$ by a ladder with $a_0=\operatorname{id}$.

*Proof.* By straightening, $f_1=\beta_1\circ\langle(\sigma,\rho_1)\rangle$ with $\beta_1$ in $S_1$. Replace $\sigma_1$ by $\rho_1$ and $f_2$ by $f_2\circ\beta_1$, straighten that morphism, and continue. $\square$

**Theorem 6.** Assume sheet transport, and let $\mathcal C$ be $\operatorname{Ex}(\mathcal S)$ or $\mathcal I^+(\mathcal S)$. Let $\mu,\mu'\in N(s)$.

1. $\mu$ and $\mu'$ are joined by a ladder in $\mathcal C$ if and only if they are joined by a path in $N(s)$.
2. If $\mu_0=\mu'_0=\sigma$, they are joined by a ladder with $a_0=\operatorname{id}$ if and only if they lie on the same sheet at $\sigma$.

Hence chains $\sigma\to\dots$ over $s$, up to ladders fixing $\sigma$, correspond to the sheets $\Lambda^s(\sigma)$, and chains over $s$ up to all ladders correspond to $\Lambda^s(\sigma)/\pi_1(S_0,\sigma)$.

*Proof.* "If": neighbours are joined by a ladder (Proposition 3), and neighbours with the same foot by one with $a_0=\operatorname{id}$.

"Only if": the sheet of a nested chain can be computed from its morphisms $f_i=\langle(\mu_{i-1},\mu_i)\rangle$. Start with the unique element of $\Lambda^{(S_n)}(\mu_n)$, pull it back by $f_n$ and apply $\kappa$ to get an element of $\Lambda^{(S_{n-1}<S_n)}(\mu_{n-1})$, pull back by $f_{n-1}$, and so on down to $\Lambda^s(\mu_0)$. The result is $[\mu]$. All these maps depend only on the classes of the $f_i$ in $\mathcal I^+$, and pull-back along isomorphisms commutes with them, by functoriality and naturality of $\kappa$. So for a ladder $(a_i)$ from $\mu$ to $\mu'$ we get $a_0^*[\mu']=[\mu]$. If $a_0=\operatorname{id}$, this is (2). In general $a_0$ is represented by a path in $S_0$, along which $[\mu']$ is carried to $[\mu]$ in the covering $E_s$, so $\mu$ and $\mu'$ are joined by a path by Proposition 2.

The last statement is Lemma 5 with Proposition 2. $\square$

**Theorem 7.** $\mathcal I^+$ is the coarsest quotient with this property: if a quotient $\mathcal C$ of $\operatorname{Ex}(\mathcal S)$ satisfies (2) for all $s$, then $\operatorname{Ex}\to\mathcal I^+$ factors through $\mathcal C$.

*Proof.* Let $f,f':\sigma\to\tau$ be equal in $\mathcal C$, and suppose $f^*y\neq f'^*y$ for some $y\in\Lambda^{s}(\tau)$. Represent $y$ by a nested chain $\nu$ with $\tau\subseteq\nu_0$. The chains $\sigma\xrightarrow{ef}\nu_0\to\dots\to\nu_n$ and $\sigma\xrightarrow{ef'}\nu_0\to\dots\to\nu_n$, with $e=\langle(\tau,\nu_0)\rangle$, are equal in $\mathcal C$. If $\mathcal S(\sigma)<\mathcal S(\nu_0)$, they are joined by ladders fixing $\sigma$ to nested chains on the sheets $\kappa f^*y$ and $\kappa f'^*y$, already in $\operatorname{Ex}$. These sheets are different, which contradicts (2) in $\mathcal C$. If $\mathcal S(\sigma)=\mathcal S(\nu_0)$, drop $\nu_0$ from the chain and argue in the same way; here $n\geq1$, since $\Lambda^{(T)}$ is a point on $T$. $\square$

So if chains of morphisms are to determine nested chains, the present $\ker\Phi$ is too large, and $\ker\Phi^+$ is the largest kernel allowed.

# 7. Two examples

**A Möbius band in the 3-sphere.** Let $K=\partial\Delta^4$ on the vertices $0,\dots,4$, and let $M$ be the five triangles $\{i,i+1,i+2\}$ mod $5$, a Möbius band. Strata: $S_0=\partial M$ (all vertices and the edges $\{i,i+2\}$), $S_1$ the interior of $M$ (the five triangles and the edges $\{i,i+1\}$), $S_2$ the rest. Local homology transport holds.

| | $\operatorname{Ex}/\ker\Phi$ (now) | $\operatorname{Ex}/\ker\Phi^+$ |
|:-------------------------------------------|:-----------:|:-----------:|
| $\operatorname{Aut}(S_0)$ | $1$ | $1$ |
| $\operatorname{Aut}(S_1)$ | $\mathbb Z/2$ | $\mathbb Z/2$ |
| $\operatorname{Aut}(S_2)$ | $1$ | $1$ |
| size of $\operatorname{Hom}(S_0,S_1)$ | 1 | 2 |
| size of $\operatorname{Hom}(S_1,S_2)$ | 2 | 2 |
| size of $\operatorname{Hom}(S_0,S_2)$ | 1 | 1 |
| chains over $S_0<S_1<S_2$ from a fixed foot | 1 | 2 |

There are two sheets over $S_0<S_1<S_2$ at every simplex of $S_0$: the two sides of $M$. The boundary circle runs twice around the core, so it does not swap them. With $\ker\Phi$ the two sides become one chain, because both lie in the single branch of $S_2$ at $\partial M$. With $\ker\Phi^+$ there are two morphisms $S_0\to S_1$, exchanged by $\operatorname{Aut}(S_1)$: going around the core before crossing makes a difference.

**The cone on it.** Let $K=v*\partial\Delta^4$, with cone strata $S_0=v*\partial M$ without its base (so $v\in S_0$), $S_1$ and $S_2$ the open cones on the other two strata, and the base stratified as before. Local branch transport holds, local homology transport fails. At $v$ there is one sheet over $S_0<S_1<S_2$, at $v0$ there are two: the branch of $S_1$ at $v$ is the whole Möbius band, whose core loop joins the two sides. So sheet transport fails under branch transport alone.

# 8. The recursive quotient

Only finitely many strata lie above a given one, since they all meet the star of one simplex. So we may define things from the top down. Suppose that for all $T>S$ a normal subgroup $K_T\trianglelefteq\pi_1(T)$ has been defined, with $\Gamma_T=\pi_1(T)/K_T$ finite. Let $\widehat T\to T$ be the covering with group $\Gamma_T$. For $\rho$ with $\mathcal S(\rho)\leq T$ put
$$
H_T(\rho)=\pi_0\bigl(\{\mu\in T\mid\mu\supseteq\rho\}\times_T\widehat T\bigr).
$$
This is a finite set with an action of $\Gamma_T$, and it is a functor on $P_{\leq T}^{\mathrm{op}}$. Its $\Gamma_T$-orbits are the branches of $T$ at $\rho$. If $X$ is such a branch, its orbit is $\Gamma_T/\Gamma_X$, where $\Gamma_X$ is the image of $\pi_1(X)$ in $\Gamma_T$. For $\rho\in T$ it is a copy of $\Gamma_T$.

**Definition.** $S$ has **incidence transport** if $H_T(\rho')\to H_T(\rho)$ is bijective for all $\rho\subseteq\rho'$ in $S$ and all $T>S$. Equivalently: local branch transport holds, and the **loop condition**: corresponding branches $X'\to X$ have the same loop image $\Gamma_{X'}=\Gamma_X$ in $\Gamma_T$. For the orbits of $X'$ and $X$ are $\Gamma_T/\Gamma_{X'}$ and $\Gamma_T/\Gamma_X$, with $\Gamma_{X'}\subseteq\Gamma_X$.

Then $\pi_1(S,\sigma)$ acts on the finite set $\coprod_{T>S}H_T(\sigma)$. Let $K_S$ be the kernel and $\Gamma_S$ the image. For maximal $S$ this gives $\Gamma_S=1$.

Incidence transport follows from local homotopy transport, since then $X'\to X$ is a homotopy equivalence. Its relation to homology transport is the subject of Sections 13–16. Without it the size of $H_T(\rho)$ would not be constant along $S$.

**Theorem 8.** Assume incidence transport. On $\operatorname{Ex}(\mathcal S)$, let $f\sim kf$ for $f:\sigma\to\tau$ and $k\in K_{\mathcal S(\tau)}$. This is a congruence. The quotient $\mathcal I^{\mathrm r}(\mathcal S)$ has finite Hom-sets, namely $\operatorname{Aut}(\sigma)=\Gamma_{\mathcal S(\sigma)}$ and
$$
\operatorname{Hom}(\sigma,\tau)\cong H_T(\sigma)\quad(\mathcal S(\sigma)<T=\mathcal S(\tau)).
$$

*Proof.* Let $f:\sigma\to\tau$ lead to $T$. $H_T$ inverts inclusions inside strata, so it extends to $\operatorname{Ex}$, and $f\mapsto f^*(1)\in H_T(\sigma)$ is defined, where $1\in H_T(\tau)\cong\Gamma_T$. It is constant on classes and surjective. If $f^*(1)=f'^*(1)$, then $f,f'$ have the same branch $X$, so $f'=gf$ with $g\in\pi_1(T)$ whose class lies in $\Gamma_X$, that is, $g\in K_T\cdot\operatorname{im}\pi_1(X)$; and loops in $X$ fix $f$ (the lemma on incidence moves). So $f'\sim f$. This gives the formula for Hom.

Congruence: $(kf)h=k(fh)$. For $f:\sigma\to\tau$ and $n\in K_{\mathcal S(\sigma)}$, the morphisms $fn$ and $f$ have the same image in $H_T(\sigma)$, because $n$ acts trivially there; so $fn\sim f$ by what was just proved. If $\mathcal S(\sigma)=\mathcal S(\tau)$ this is normality. $\square$

The remark "A finer quotient" in Paper B says that congruence and finiteness of this quotient "require further work". Theorem 8 is that work.

**Proposition 9.** There are full functors $\operatorname{Ex}\to\mathcal I^{\mathrm r}\to\mathcal I^+\to\mathcal I$. Incidence transport implies sheet transport.

*Proof.* By induction from the top, $K_T$ acts trivially on the sheets $\Lambda^s(\tau)$, $\tau\in T$: a sheet over $T<s'$ at $\tau$ is an orbit of $\Gamma_{T_1}$ on $H_{T_1}(\tau)\times\Lambda^{s'}(\tau_1)$, where $T_1$ is the first stratum of $s'$ and $\tau_1\in T_1$, and $K_T$ acts trivially on $H_{T_1}(\tau)$. The same description shows that sheets are transported if the sets $H_{T_1}$ are. $\square$

# 9. Chains and ladders in the recursive quotient

**Theorem 10.** Assume incidence transport.

1. Two nested chains over $s=(S_0<\dots<S_n)$ are joined by a ladder in $\mathcal I^{\mathrm r}$ if and only if they are joined by a path in $N(s)$.
2. Moreover, every ladder in $\mathcal I^{\mathrm r}$ between nested chains comes from a path in $N(s)$. In particular the automorphisms of a chain are exactly the images of the loops in $N(s)$.

*Proof.* (1) A path gives a ladder in $\operatorname{Ex}$, hence in $\mathcal I^{\mathrm r}$, and a ladder in $\mathcal I^{\mathrm r}$ gives one in $\mathcal I^+$, to which Theorem 6 applies.

(2) Let $(a_i)$ be a ladder from $\mu$ to $\mu'$. Represent $a_0$ by a path in $S_0$ and lift it to a path of nested chains starting at $\mu$. Dividing by its ladder, we may assume $\mu_0=\mu_0'$ and $a_0=\operatorname{id}$. Then $a_1f_1=f_1'$, so $\mu_1$ and $\mu_1'$ lie in one branch $X$ of $S_1$ at $\mu_0$. Join them by a path in $X$. The remaining automorphism fixes $f_1$, so by Theorem 8 it lies in $\Gamma_X$ and is the image of a loop in $X$. So $a_1$ is represented by a path in $X$. Lift it to the tails $(\mu_1,\dots,\mu_n)$; the foot $\mu_0$ does not move. Continue with $a_2$. $\square$

For $\mathcal I^+$, (2) fails in the example of Section 10.

# 10. The part above a simplex is its link

Let $\operatorname{lk}_{>S}(\sigma)$ be the part of the link of $\sigma\in S$ above $S$, stratified by branches. An object of the coslice $\sigma/\mathcal I^{\mathrm r}$ is a morphism out of $\sigma$; write $\sigma/\!\!/\mathcal I^{\mathrm r}$ for the full subcategory of those leading to strata above $S$.

**Theorem 11.** Under incidence transport, $x\mapsto\langle(\sigma,\sigma\cup x)\rangle$ induces an equivalence
$$
\mathcal I^{\mathrm r}\bigl(\operatorname{lk}_{>S}(\sigma)\bigr)\;\simeq\;\sigma/\!\!/\mathcal I^{\mathrm r}(\mathcal S).
$$

*Proof.* Let $X,Y$ be branches at $\sigma$ of $T$ and $R$. We show by induction from the top that $K_X$, computed in the link, is the preimage of $K_T$ in $\pi_1(X)$, so that $\operatorname{Aut}(x)=\Gamma_X\subseteq\Gamma_T$. Fix $\tau=\sigma\cup x$ and suppose this holds for all $Y$ above $X$. A branch $Z$ of $R$ at $\tau$ lies in one $Y$. It contributes the orbit $\Gamma_Y/\Gamma_Z$ to the set $H_Y(x)$ of the link, and $\Gamma_R/\Gamma_Z$ to $H_R(\tau)$, and the first is contained in the second. If a loop in $X$ acts trivially on all $H_R(\tau)$, it does so on the subsets. Conversely, the action of $\pi_1(X)$ commutes with $\Gamma_R$, and $\Gamma_R$ moves the subsets over the whole of $H_R(\tau)$; so if it is trivial on the subsets, it is trivial. This proves the claim. In the same way incidence transport passes to the link.

Every object of the coslice is isomorphic to some $f_x=\langle(\sigma,\sigma\cup x)\rangle$. A morphism $f_x\to f_y$ is an $h\in\operatorname{Hom}(\sigma\cup x,\sigma\cup y)$ with $hf_x=f_y$. By straightening, $h=b\,e$, where $e$ is a step $\sigma\cup x\subset\sigma\cup z$ and $b$ is a path in $R$. Then $b f_z=f_y$, so $z$ and $y$ lie in the same branch $Y$. For a path $c$ in $Y$ from $z$ to $y$ we have $cf_z=f_y$, so $c^{-1}b$ fixes $f_z$ and lies in $\Gamma_Y$. Hence $h$ is the class of a path in the link. Two such are equal in the link if and only if they are equal in $\mathcal I^{\mathrm r}(\mathcal S)$, since $H_Y(x)\subseteq H_R(\tau)$. $\square$

This is the exact counterpart of the fact that the co-face $F_n/F$ of an abstract polytope is again a polytope. Paper B now proves it only for the underlying posets, and for $\mathcal I$ and $\mathcal I^+$ the full statement is false:

**Example (three pages).** Let $\sigma<T<R$ with $\Gamma_T=S_3$ permuting three sheets of $R$ along $T$, and let the branch $X$ of $T$ at $\sigma$ be an annulus around which the sheets are permuted cyclically, so $\Gamma_X=A_3$. (Such a complex exists by Theorem 13.) In the link of $\sigma$ the monodromy group of $X$ is $A_3$. In the coslice of $\mathcal I^{\mathrm r}$, $\operatorname{Hom}(\sigma,T)=S_3/A_3$ has two elements, each with stabilizer $A_3$, as it should. In $\mathcal I^+$ and in $\mathcal I$ the two elements are identified, because $A_3$ and $S_3$ are both transitive on the three sheets, and the stabilizer becomes $S_3$. So these quotients see a transposition near $\sigma$ that is only available far away from $\sigma$.

So $\mathcal I^+$ is the coarsest quotient for which chains match nested chains, but it is too coarse for links.

# 11. The new axiom

**Proposition 12.** In $\mathcal I^{\mathrm r}(\mathcal S)$, an automorphism $a$ of $\sigma$ with $fa=f$ for every morphism $f$ from $\sigma$ to a higher stratum is the identity. $\mathcal I^{\mathrm r}$ is the only quotient of $\operatorname{Ex}(\mathcal S)$ by loops ($f\sim kf$, $k\in N_T$, for normal subgroups $N_T$) with this property.

*Proof.* The first statement is the definition of $K_S$ together with $\operatorname{Hom}(\sigma,\tau)=H_T(\sigma)$. For the second, the property forces $N_S$ to be the kernel of the action on $\coprod_{T>S}N_T\backslash\operatorname{Ex}(\sigma,\tau_T)$, and this recursion has one solution. $\square$

So axiom 4 of an abstract incidence category can be replaced by a simpler one:

> **$4'$. No invisible automorphisms.** For every proper $x$, $\operatorname{Aut}(x)$ acts faithfully on the set of morphisms from $x$ to proper objects not isomorphic to $x$.

It constrains automorphisms only, not all parallel morphisms. The present axiom 4 implies $4'$, so $4'$ admits more categories, the example above among them. With axioms 2 and 3 it still makes all Hom-sets between proper objects finite, by induction from the top, when only finitely many classes lie above each object.

# 12. Realization

**Theorem 13.** Let $\mathcal C$ be a finite category in which every endomorphism is invertible, satisfying $4'$ (for $\mathcal C$ without the two bounds). Then there is a finite stratified simplicial complex with local homotopy transport and connected strata whose $\mathcal I^{\mathrm r}$ is equivalent to $\mathcal C$.

*Proof (last step to be written out).* Take $\mathcal C$ skeletal. Let $N$ be the simplicial subset of the nerve of $\mathcal C$ whose nondegenerate simplices are the chains of nonidentity morphisms in which **no two consecutive morphisms are automorphisms**. A face either drops an end or composes two consecutive morphisms, and the composite of an automorphism with a morphism between different objects is again of the latter kind, so $N$ is closed under faces; it is finite, since $\mathcal C$ is. Label a simplex by its last object.

*Strata.* A simplex with last object $x$ is a chain ending in $x$ preceded by lower objects. Dropping the lower part retracts the stratum $S_x$ onto the part of $N$ on $x$ alone, a wedge of circles, one for each nonidentity automorphism of $x$. So $S_x$ is connected, and $\pi_1(S_x)$ is free and maps onto $\operatorname{Aut}(x)$.

*Fibres.* Let $c$ be a simplex ending in $x$. The simplices $d$ containing $c$ and ending in $y>x$ may add vertices below $x$, at $x$, between $x$ and $y$, and at $y$. Dropping all of them but those at $y$ is a deformation of the fibre onto the chains $x\xrightarrow{f}y\to\dots\to y$ attached to $c$, which form
$$
\operatorname{Hom}(x,y)\times_{\operatorname{Aut}(y)}\operatorname{sk}_1E\operatorname{Aut}(y).
$$
This does not depend on $c$, so transport maps are homotopy equivalences. The branches of $S_y$ at $c$ are $\operatorname{Hom}(x,y)/\operatorname{Aut}(y)$, and the branch of $f$ has as loop image in $\operatorname{Aut}(y)$ the stabilizer of $f$.

*Conclusion.* By induction from the top, $\Gamma_{S_y}=\operatorname{Aut}(y)$ and $H_{S_y}(c)=\operatorname{Hom}(x,y)$ for all $x<y$, where $\pi_1(S_x)$ acts through $\operatorname{Aut}(x)$ by precomposition, because of the triangles $x\xrightarrow{a}x\xrightarrow{f}y$. By $4'$ the kernel of this action is the kernel of $\pi_1(S_x)\to\operatorname{Aut}(x)$, which continues the induction. Composition is read off the triangles $x\to y\to z$.

*Subdivision.* $N$ is not a simplicial complex. Its subdivision is a regular simplicial set, and the order complex of the poset of simplices of that is a simplicial complex. What remains is to check that fibres and transport maps keep their homotopy type; this should follow from Paper A's "Fibres are local links", which describes them by open stars in the realization. $\square$

**Consequence.** If $\mathcal C$ satisfies the present axiom 4, then the complex above also has $\operatorname{Ex}/\ker\Phi\simeq\mathcal C$, because $\mathcal I^{\mathrm r}\simeq\mathcal C$ and $\ker\Phi$ is trivial on it. So the realization conjecture of Paper B, for finite categories, follows as well, with the same remaining step.

# 13. Homology transport is not enough

Incidence transport is branch transport and the loop condition. Local homology transport implies the first. Homology transport gives $H_*(X')\cong H_*(X)$. In particular it controls the abelianization of $\pi_1(X)$, but not its image in a nonabelian $\Gamma_T$.

**Example (five sheets).** Let $a=(0\,1\,2\,3\,4)$ and $m=(1\,2\,4\,3)$. They generate the group $F_{20}$ of order $20$ of affine maps of $\mathbb Z/5$. Let $t$ be the permutation $0\mapsto3$, $1\mapsto4$, $2\mapsto0$, $3\mapsto2$, $4\mapsto1$. It satisfies the relation $tmt^{-1}at=1$, and $a,m,t$ generate $S_5$. Let

- $X'$ be the wedge of two circles $a,m$;
- $X$ be $X'$ with a third circle $t$ and one disk glued along $tmt^{-1}at$;
- $\widetilde X\to X$ and $\widetilde X'\to X'$ be the coverings with five sheets given by the permutations.

*$X'\to X$ and $\widetilde X'\to\widetilde X$ are homology isomorphisms.* Relative to $X'$, the space $X$ has one cell of dimension 1 and one of dimension 2. The boundary map is the total exponent of $t$ in the relator, which is $1$. For the coverings it is a $5\times5$ integer matrix, one row and column per sheet, and its determinant is $\pm1$. So both relative homologies vanish.

*The loop images differ.* They are $F_{20}$ for $X'$ and $S_5$ for $X$.

*The complex.* Let $L$ be the mapping cylinder of $\widetilde X\to X$, let $L'\subset L$ be that of $\widetilde X'\to X'$, and
$$
K=v*(L\cup w*L').
$$
The strata are $S=\{v,w,vw\}$, then $T$, the other simplices whose vertices outside $\{v,w\}$ lie in $X$, and $R$, the rest. Along $S$ the fibres are $X'\to X$ for $T$, $\widetilde X'\to\widetilde X$ for $R$, and $L'\to L$ for both together, all of them homology isomorphisms. Along $T$ one sees five sheets of $R$, so $\Gamma_T=S_5$. But
$$
|H_T(v)|=|S_5/S_5|=1,\qquad |H_T(vw)|=|S_5/F_{20}|=6 .
$$
At $vw$ there are six ways to go to $T$, and at $v$ only one, although $v\subset vw$ lie in one stratum with homology transport.

This was checked by computer on a triangulation with 6559 simplices: it is a stratification, homology transport holds at all 742 one-vertex steps inside $S$ and $T$ (nothing lies above $R$), and incidence transport fails, exactly at $v$.

**How common is it?** Adding one circle and one disk to $X'$ is a restricted construction, and for given groups $H'\subset H$ and a given $t$ one can decide exactly whether some disk works: the possible boundary matrices form a lattice. This gives examples also for $PSL(2,7)\subset A_7$ on seven sheets, and for several pairs on six sheets. A search on three and four sheets found none. That search sampled the pairs and covers only this construction, so it does not prove that five sheets are the minimum.

# 14. When homology transport is enough

**Proposition 14 (nilpotent monodromy).** If $X'\to X$ is surjective on $H_1$ and $\Gamma_X$ is nilpotent, then $\Gamma_{X'}=\Gamma_X$. So if all groups $\Gamma_T$ are nilpotent, in particular if they are abelian or $p$-groups, local homology transport implies incidence transport.

*Proof.* The abelianization $\Gamma_X^{\mathrm{ab}}$ is a quotient of $H_1(X)$, hence of $H_1(X')$. So $\Gamma_{X'}\cdot[\Gamma_X,\Gamma_X]=\Gamma_X$. In a finite nilpotent group the commutator subgroup lies in every maximal subgroup, so a subgroup with this property is everything. $\square$

This covers the case of at most two sheets, and with it all orientation-type monodromy, such as the Möbius band.

**Proposition 15 (low dimension).** Local homology transport implies local homotopy transport, and hence the loop condition, if

1. $\dim K\leq2$, or
2. $\dim K\leq 3$ and the link of every vertex embeds in the 2-sphere, for instance if $K$ is a triangulated 3-manifold, with or without boundary.

*Proof.* (1) The fibres are graphs, and the restriction map embeds one as a subgraph of the other. If a connected subgraph of a finite connected graph has the same $H_1$, the rest consists of trees attached at one point, so the inclusion is a homotopy equivalence.

(2) At an edge or a triangle the fibres are graphs or points, as before. At a vertex they are subcomplexes $X'\subseteq X$ of a subdivided 2-sphere. If $X$ is the whole sphere, so is $X'$, because of $H_2$. Otherwise take regular neighborhoods $N'\subset\operatorname{int}N$, which are connected planar surfaces. $H_*(N,N')=0$. Let $D$ be a disk bounded by a boundary circle of $N'$ and disjoint from the interior of $N'$. Since $N$ is connected, $N\cap D$ is a connected planar surface containing $\partial D$, and by excision its homology relative to $\partial D$ vanishes, so it is an annulus. Hence $N$ retracts to $N'$. By Paper A, homotopy transport may be tested on one stratum at a time. $\square$

The example of Section 13 has dimension 4. I do not know an example of dimension 3.

# 15. The loop condition is computable

The recursion of Section 8 goes from the top down. When $S$ is reached, $\Gamma_T$ is known for all $T>S$ as a finite permutation group, together with the permutation belonging to each step inside $T$. For a branch $X$, a spanning tree and the remaining steps give generators of $\Gamma_X$. The loop condition compares two subgroups of a finite group, one of which contains the other, so comparing their orders is enough. No homology is needed, and by Proposition 14 the comparison can be skipped when $\Gamma_X$ is nilpotent and homology transport has been checked.

The cost is governed by the size of the monodromy groups, which are finite but can grow from stratum to stratum. I have no polynomial bound. The present program lists all elements, which is fine for groups like $S_5$; standard permutation group algorithms would avoid the list.

The two conditions are independent. In the ball with a pinched cavity of Paper A all monodromy is trivial, so the loop condition holds, but homology transport fails; in Section 13 it is the other way round.

**A single condition instead?** One could ask that $F_{\sigma'}(T)\times_T\widehat T\to F_\sigma(T)\times_T\widehat T$ be a homology isomorphism. In degree 0 this is incidence transport, and dividing by $\Gamma_T$ gives homology transport for $T$. It is stronger than the two conditions together and more expensive, and I see no use for the additional strength in the plain category. It may be the right condition for a decorated category with twisted coefficients.

# 16. The construction still works

Let $\mathcal E$ now stand for "incidence transport" or for "homology transport and incidence transport". The condition on $S$ makes sense once the strata above $S$ satisfy it, which is just the situation in Paper A's algorithm. Call $\sigma\subsetneq\sigma'$ in $S$ a bad pair if it violates the condition, and $\sigma$ then bad. This is not a transport class in the sense of Paper A, since $\Gamma_T$ depends on the strata above $T$. Termination and correctness carry over, because settled strata and everything above them are never changed again. The coarsest refinement needs a new argument, since refining $T$ changes $\Gamma_T$.

**Lemma 16.** Let $\mathcal Q$ refine $\mathcal S$, both with connected strata. Let $\mathcal Q$ have incidence transport, and $\mathcal S$ at all strata considered. If the stratum $T_i$ of $\mathcal Q$ lies in $T\in\mathcal S$, then $\pi_1(T_i)\to\pi_1(T)$ maps $K_{T_i}$ into $K_T$. So $\pi_1(T_i)\to\Gamma_T$ factors through $\Gamma_{T_i}$.

*Proof.* By induction from the top of $\mathcal S$. Let $\gamma\in K_{T_i}$ be a loop at $\mu$, and $V>T$ in $\mathcal S$ with parts $V_j$ in $\mathcal Q$. By induction the covering $\widehat V$ restricted to $V_j$ is a union of quotients of $\widehat V_j$. So $H_V(\mu)$ is covered by copies of the sets $H_{V_j}(\mu)$, compatibly with transport along $T_i$. Since $\gamma$ acts trivially on these, it acts trivially on $H_V(\mu)$. $\square$

**Proposition 17 (bad pairs must be separated).** Let the strata of $\mathcal S$ above $S$ have incidence transport, and let $\mathcal Q$ be a connected refinement of $\mathcal S$ with incidence transport. If $\sigma\subseteq\sigma'$ lie in $S$ and in the same stratum of $\mathcal Q$, then $H_T(\sigma')\to H_T(\sigma)$ is bijective for all $T>S$.

*Proof.* Let $T_i$ be the parts of $T$ in $\mathcal Q$. Write $\widehat F_\sigma$ for $\{\mu\in T\mid\mu\supseteq\sigma\}\times_T\widehat T$, so $H_T(\sigma)=\pi_0\widehat F_\sigma$. By Lemma 16, the components of the part of $\widehat F_\sigma$ over $T_i$ are
$$
M_i(\sigma)=H_{T_i}(\sigma)\times_{\Gamma_{T_i}}\Gamma_T .
$$
As $\mathcal Q$ has incidence transport, $M_i(\sigma')\to M_i(\sigma)$ is bijective. $H_T(\sigma)$ is the quotient of $\coprod_iM_i(\sigma)$ that identifies $c\in M_i(\sigma)$ with $d\in M_j(\sigma)$ whenever there are $x\in c$ and $y\in d$ with $x\subset y$. So it remains to show that every such identification at $\sigma$ already happens at $\sigma'$.

Let $x\subset y$ be given, over $\eta\subset\eta'$. Since $M_i(\sigma')\to M_i(\sigma)$ is surjective, $c$ contains a point $x_0$ over some $\eta_0\supseteq\sigma'$. Join $x$ to $x_0$ by a path in $c$. It runs over simplices of $T_i$. Along $T_i$ the sets $M_j$ are transported bijectively, by the inclusions of fibres, and this respects the lifts to $\widehat T$. So the class of $y$ in $M_j(\eta)$ is transported to a class in $M_j(\eta_0)$, represented by some $y_0\supset x_0$. Each step of the transport only moves within $\widehat F_\sigma$ over $T_j$, so $y_0\in d$. Now $x_0\subset y_0$ both lie over simplices containing $\sigma'$, and give the identification at $\sigma'$. $\square$

**Theorem 18.** Every partition of the proper simplices of a finite complex has a coarsest refinement with connected strata and the property $\mathcal E$. The algorithm computes it, in any order of processing.

*Proof.* We follow Paper A's theorem on coarsest connected refinements. Let $\mathcal Q$ be a connected refinement with the property. We show that it refines every state $\mathcal S$ of the algorithm. Let the pass split $S$.

*Badness falls.* If $\tau\subset\sigma\subset\sigma'$ in $S$ and $\tau$ is good, then $H_T(\sigma')\to H_T(\sigma)\to H_T(\tau)$ has bijective composite and bijective second map, so the first is bijective. For homology this is Paper A's lemma. So faces in $S$ of bad simplices are bad.

*Badness rises.* Paper A's proof uses three things: compositions, cancellation on the left, and that pairs in one stratum of $\mathcal Q$ are not bad in $\mathcal S$. Bijections have the first two, and the third is Proposition 17, or Paper A's proposition for homology. If $\sigma$ is bad, it violates one of the two conditions, and the argument for that condition shows that a coface of $\sigma$ in the same stratum of $\mathcal Q$ is bad.

So a stratum of $\mathcal Q$ inside $S$ that contains a bad simplex consists of bad simplices, and $\mathcal Q$ refines the split partition, hence also the next state. $\square$

In the example of Section 13 the algorithm separates $\{v\}$ from $\{w,vw\}$.

**Computer check.** If $\mathcal P'$ refines $\mathcal P$, Theorem 18 implies that the output for $\mathcal P'$ refines the output for $\mathcal P$. This held in all 10904 random pairs tested, about half of them with homology transport: on complexes with up to 6 vertices, on the 3-sphere with the Möbius band, and on the cone on it. Of the coarser outputs, 6360 had nontrivial monodromy, and of the finer ones 1366. All these groups are small, so the test does not reach cases like Section 13.

# 17. What a plain category does not see

1. **The shape of a branch.** A branch counts as one incidence whether it is a ball, a sphere or an annulus. An interior and a boundary point of a disk look alike. This is what the decorated category (B1) is for.
2. **Loops without effect.** A loop in a stratum that fixes all morphisms upwards is forgotten. This is intended.
3. **Higher twisting.** $\operatorname{Ex}$ is the homotopy category of an $\infty$-category. Coslices of the $\infty$-category are the exit-path categories of links, but passing to $\operatorname{Ex}$ loses this, since a loop in a branch may contract in the stratum. In $\mathcal I^{\mathrm r}$ the statement becomes true again at the level of incidences, because a contractible loop has no effect on incidences. What is lost for good is $\pi_2$ and above, such as the Euler class of a normal circle bundle. This matches the decision "no higher monodromy".

So: for "which strata meet, in how many ways, and how these ways are permuted and nested", the plain category is enough, and Theorems 10, 11 and 13 say in what sense.

# 18. Consequences for Paper B

**Recommended assumption.** *Homology transport and the loop condition*, that is, homology transport and incidence transport. What each part is for:

| Result | needs |
|:----|:----|
| local incidences as a functor, monodromy (Section 3 of Paper B) | branch transport |
| chains of morphisms and nested chains of simplices, in $\operatorname{Ex}$ and $\mathcal I^+$ | sheet transport, implied by homology transport |
| $\mathcal I^{\mathrm r}$: finite Hom-sets, chains, the part above $\sigma$ is its link | incidence transport |
| homology of branches as decoration (B1) | homology transport |

The plain category needs only incidence transport. Homology transport comes in with the decoration, and because it excludes shapes like the pinched cavity. In statements, "homotopically stratified" can remain as a sufficient condition that needs no loop condition.

**With homology transport alone**, the best category is $\mathcal I^+$. It matches chains of morphisms with nested chains, but the part above $\sigma$ is not the incidence category of the link.

**Changes in Paper B.**

1. Section 4 of Paper B assumes homology transport and the loop condition, and uses $\mathcal I^{\mathrm r}$ instead of $\operatorname{Ex}/\ker\Phi$. The remark "A finer quotient" goes away.
2. Axiom 4 is replaced by $4'$, and the realization conjecture by Theorem 13.
3. The results there on the cone point, slices and intervals must be restated for $\mathcal I^{\mathrm r}$. I expect the statements about underlying posets to survive, since branches are still morphisms modulo automorphisms of the target.
4. Results with simply connected strata (regular cell complexes, polytopes) are not affected, as there all the quotients agree with $\operatorname{Ex}$.

# 19. Computer checks

All programs are in `../experiments/`.

**`chains_test.py`** (Sections 1–7). The Möbius band and the cone on it, as stated in Section 7. With the argument `random 300`: in 300 random stratified complexes on at most 6 vertices, 298 had local homology transport, and sheet transport held in all of them (Theorem 1). For chains of up to 4 strata, the number of chain classes in $\operatorname{Ex}/\ker\Phi^+$ agreed with the number of sheets in all 27163 cases (Theorem 6). This is weak evidence: only 114 cases had more than one sheet, and none of them separated $\ker\Phi$ from $\ker\Phi^+$. The Möbius band does.

**`plain_category_test.py`** (Sections 8–12) computes $\Gamma_T$ and $H_T(\rho)$ by the recursion of Section 8, and builds the complex of Theorem 13.

- Möbius band in the 3-sphere: incidence transport holds, $\Gamma=(1,\mathbb Z/2,1)$, and the Hom-sets have sizes 2, 2, 1, as for $\ker\Phi^+$.
- The cone on it: incidence transport fails, as expected.
- Realization, for chains $s<t<r$ with $\operatorname{Aut}(t)=\mathbb Z/2$ (two cases) and $\operatorname{Aut}(t)=S_3$ (the three-page example, 72417 simplices): incidence transport holds on the subdivided complex, and all groups and Hom-sets have the sizes of $\mathcal C$. Composition was not compared.

**`homology_vs_loops.py`** (Section 13): the five-sheet example as a complex (`loops`, `homology i n`), the lattice test for $PSL(2,7)\subset A_7$ (no argument) and the search over small groups (`small`).

**`coarsest_test.py SEED SECONDS`** (Section 16): the algorithm for incidence transport and the check of Theorem 18. It uncovered a mistake in Paper A's program `stratify.py`: `connected_refinement` could give two different pieces the same new name, so that the result was not always a refinement of the input. This is corrected. The theorems of Paper A are not affected.

# 20. Literature

Read only in the parts bearing on the question, through a text extraction that cut off the last sections.

- Haine, *On the homotopy theory of stratified spaces* (arXiv:1811.01119). Stratified spaces over $P$ are equivalent to *décollages*: functors on chains of $P$ whose value on $p_0<\dots<p_m$ is the iterated fibre product of the values on consecutive pairs (Definition 1.1.4, Theorem 1.1.7). Our $N(s)$ is a model for the value on $s$, so "chains are determined by consecutive steps, glued along strata" is known in the $\infty$-categorical setting, and the sheets are its $\pi_0$ relative to the foot.
- *From homotopy links to stratified homotopy theories* (arXiv:2112.02394) defines homotopy links for all flags of strata and compares simplicial and topological versions (Definition 2.31, Theorem 1.4).
- *Combinatorial models for stratified homotopy theory* (arXiv:2403.06280) treats "layered" $\infty$-categories, those in which every endomorphism is invertible, as models of stratified spaces. Theorem 13 is a finite, 1-categorical and explicit relative of this.
- *Finiteness and finite domination in stratified homotopy theory* (arXiv:2412.04745) studies when exit-path $\infty$-categories are finite.

I found neither the finite quotient $\mathcal I^{\mathrm r}$ nor axiom $4'$ in what I read. That is not a proof that they are new.

# 21. Open

1. The subdivision step in Theorem 13, and realization of infinite, locally finite categories.
2. Restating the results of Section 4 of Paper B on the cone point, slices and intervals for $\mathcal I^{\mathrm r}$.
3. The decorated version (B1) on top of $\mathcal I^{\mathrm r}$.
4. Is there an example as in Section 13 of dimension 3, or with fewer than five sheets?
5. A bound for the size of the groups $\Gamma_T$, and for the cost of the loop condition, in terms of $K$.
6. Homology transport and the loop condition both pass to links (Paper A; Theorem 11, with $\Gamma_X\subseteq\Gamma_T$ in the link). This should be written as one statement.

# 22. A uniform formulation

**Question (yw).** The loop condition is an extra requirement at the homology level. Is there one definition for all levels, like $\mathcal E$-transport for a transport class $\mathcal E$ in Paper A?

**Definition.** For the class $\mathcal E$ of the branch, homology or homotopy level, $\mathcal S$ is **incidence-$\mathcal E$-stratified** if it has

1. local $\mathcal E$-transport, exactly as in Paper A, and
2. incidence transport: $H_T(\sigma')\to H_T(\sigma)$ is bijective for all $\sigma\subseteq\sigma'$ in one stratum $S$ and all $T>S$.

Part 2 does not depend on $\mathcal E$: a loop acts on incidences by permuting them, and incidences are components of branches.

| $\mathcal E$ | What part 2 adds to part 1 |
|:---|:-------|
| branch | the loop condition; part 1 then follows from part 2 |
| homology | the loop condition; automatic for nilpotent monodromy or low dimension (Section 14) |
| homotopy | nothing |

**Minimality.** Given branch transport, part 2 is equivalent to the statement that the stabilizer of a step into $X$ is $\Gamma_X$, that is, that morphisms are visible in links. So nothing weaker suffices.

**Uniform results.** Coarsest connected refinements exist for each $\mathcal E$ (Paper A for part 1, Proposition 17 for part 2), and both parts pass to links (Paper A, Theorem 11).

**Decision (yw).** Applying $\mathcal E$ itself to fibres with incidences would be a stronger condition at the homology level. No theorem needs it, so it is not used.
