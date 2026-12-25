---
title: Manifold Complex
author: Yu-Wei Huang\thanks{l28071504@gs.ncku.edu.tw}
date: \today
documentclass: article
header-includes: |
    \usepackage{fullpage}
...

## Manifold Complex

Above we introduced parameterized surfaces fuzzily for convenience.  The strict mathematical model can be defined as a generalization of the CW complex.
A tuple $(\{ F_\alpha \}_\alpha, \{ \chi_\alpha : \operatorname{Cl}(R_\alpha) \to X \}_\alpha)$ is a **manifold complex** defined on a Hausdorff topological space $X$ if it obeys the following statements.
The disjoint subsets $\{ F_\alpha \}_\alpha$, called **facets**, is a disjoint cover of $X$.  The subset $A \subseteq X$ is open iff $A \cap F_\alpha$ is open for each $F_\alpha$.  For each facet $F_\alpha$, there is a continuous function $\chi_\alpha : \operatorname{Cl}(R_\alpha) \to X$ called **characteristic function**, where the **coordinate range** $R_\alpha$ is a compact and connected open subset in a differentiable manifold $C_\alpha$, called **coordinate space**.  The specification of coordinate space is just for convenience when operating on this complex.
The characteristic function satisfies: the restriction of $\chi_\alpha$ to $R_\alpha$ is a homeomorphism onto $F_\alpha$, and the image of the boundary of $R_\alpha$ is a subset of a union of finitely many facets of lower dimension.
A CW complex is just a manifold complex with open $n$-disks as coordinate ranges.

A manifold complex is said to be **normal** if all **closed facets**, defined as $\chi_\alpha(\operatorname{Cl}(R_\alpha))$, is a subcomplex.  That is, $\chi_\alpha(\partial R_\alpha)$ is _equal to_ a union of finitely many facets of lower dimension, which are called **subfacets** of $F_\alpha$.
A **regular manifold complex** is a manifold complex whose characteristic functions with restriction to the boundary, called **gluing functions** $\chi_\alpha|_{\partial R_\alpha} : \partial R_\alpha \to X$, are homeomorphisms onto images.  A **semi-regular manifold complex** is a manifold complex whose gluing functions are local homeomorphisms onto images.
An **orientable manifold complex** is a manifold complex with orientable coordinate spaces, where a 0-dimensional orientable coordinate space is a **signed point**, which is a singleton point set with a sign.
Most of parameterized surfaces we introduced above can be modeled as a **semi-regular, normal and orientable manifold complex**, which possesses an incidence structure manifested by the fibers of gluing functions.
The condition of regular is too restricted to make a circle by gluing two endpoints of a line segment.  The condition of semi-regular is still too restricted to glue the boundary of a disk onto a line segment.

A semi-regular (or regular) manifold complex is not always normal.  A counterexample: consider a manifold complex composed of facets $\{ P, P', L, C, D \}$.  $P$ and $P'$ are two points; $L$ is a line segment with two endpoints gluing to points $P$ and $P'$; $C$ is a line segment with two endpoints gluing to points $P'$ and $P'$; $D$ is a disk with a gap $\{ (r \cos \theta, r \sin \theta) | 0 < r < 1, 0 < \theta < 2\pi \}$, where the circle is glued to $C$, and the radius is glued to a half of $L$.  It forms a disk with a line sticking out of the center.
Instead, semi-regular CW complexes seem to be normal.

<!-- Instead, a semi-regular CW complex is always normal.  Proof by contradiction, assume there is a $n$-dimensional subfacet, say $F_\beta$, which is partially covered by a gluing function of a $(n{+}1)$-dimensional facet, say $\chi_\alpha|_{\partial R_\alpha} : \partial R_\alpha \to X$, where $n \ge 1$.  By weak topology, the covered region, written as $\chi_\alpha(\partial R_\alpha) \cap F_\beta$, is closed under $F_\beta$.  That means there is a boundary point of the covered region which is in the inner of this facet: $x \in \partial (\chi_\alpha(\partial R_\alpha) \cap F_\beta)$.
Since the gluing function $\chi_\alpha|_{\partial R_\alpha}$ is a local homeomorphism onto its image, choose a point in the preimage of the point $x$, there is an $n$-disk neighborhood $U$ such that $\chi_\alpha(U)$ is open under the subspace $\chi_\alpha(\partial R_\alpha)$ and $\chi_\alpha|_U : U \to \chi_\alpha(U)$ is a homeomorphism.  Find an $n$-disk neighborhood $V$ on the point $\chi_\beta^{-1}(x)$, so that $\chi_\alpha(\partial R_\alpha) \cap \chi_\beta(V) \subseteq \chi_\alpha(U)$.  Let $U' = \chi_\alpha^{-1}(\chi_\alpha(\partial R_\alpha) \cap \chi_\beta(V))$, which is open because $\chi_\alpha(U')$ is open under the subspace $\chi_\alpha(\partial R_\alpha)$.  However $\chi_\alpha(U')$ is not homeomorphic to a $n$-disk. ... -->

The gluing functions in a semi-regular manifold complex are covering maps with finite degree onto the image, since it is a local homeomorphism from a compact Hausdorff spaces: every point mapped to a given point has a neighborhood such that the restriction of the map is a homeomorphism.  There must be finite many points in the preimage due to compactness, so one can shrink their neighborhoods so that they are disjoint each others using the property of Hausdorff space.  Taking intersection of the images of these disjoint neighborhoods, the sheets of the covering map can be easily constructed.

The preimage of a simply-connected open subset for a gluing function in a semi-regular manifold complex is a disjoint union of finitely many compact, connected and open subsets, and the restrictions to each of them are homeomorphisms.  ...
Also, the preimage of a connected open subset for a gluing function in a semi-regular manifold complex is a disjoint union of finitely many compact, connected and open subsets, and the restrictions to each of them are covering maps.  ...

A normal manifold complex is said to have an incidence structure if the restriction of gluing functions to the preimage of a subfacet is a covering map.
Furthermore, it is said to have an orientable incidence structure if the covering map is trivial: the preimage of a subfacet is a disjoint union of open subset, and the restriction to them is a homeomorphism.
A semi-regular and normal manifold complex has an incidence structure.

<!-- In general, the **Euler characteristic** of an incidence structure $\mathcal{F}$ can be calculated as the alternative sum of the Euler characteristics of facets: $\chi(\mathcal{F}) = \sum_{F \in \mathcal{F}} (-1)^{d_F} \chi(F)$, where $d_F$ is the dimenion of the facet $F$, and $\chi(F)$ is the Euler characteristic of the inner of the facet $F$. -->

## CW Complex

The weak topology ensures the closure of a subset in a facet is the same as in the complex.  For convenience, the boundary of a subset is defined as $\partial A = \operatorname{Cl}(A) \setminus A$, so that no subspace topology need to be specified.
Consider facets homeomorphic to $n$-disks, which corresponds to a semi-regular and normal CW complex.  For a given gluing function of a facet $F_\alpha$, say $\chi_\alpha|_{\partial R_\alpha} : \partial R_\alpha \to X$, a subfacet $F_\beta$ have finitely many disjoint, compact, connected and open subsets as the preimage, denoted as $S_i$, and each of them induces a homeomorphism $\chi_\alpha|_{S_i} : S_i \to F_\beta$.  Also, $\chi_\alpha|_{\partial S_i} : \partial S_i \to \partial F_\beta$ is a surjective local homeomorphism.  This shows the incidence relation between facets is not just an inclusion relation, so embed functions are needed to manifest multiple relations between incident facets.
The embed function can be constructed as a lifting between two characteristic functions, that is, one can factor out $\chi_\alpha|_{\operatorname{Cl}(S_i)} : \operatorname{Cl}(S_i) \to \operatorname{Cl}(F_\beta)$ from $\chi_\beta : \operatorname{Cl}(R_\beta) \to \operatorname{Cl}(F_\beta)$.  The lifting function, denoted as $\phi_i : \operatorname{Cl}(R_\beta) \to \operatorname{Cl}(S_i)$, can be constructed by: for the interior part $\phi_i|_{R_\beta} : R_\beta \to S_i$, it is just $(\chi_\alpha|_{S_i})^{-1} \circ \chi_\beta|_{R_\beta}$ since both are homeomorphisms; for the boundary part $\phi_i|_{\partial R_\beta} : \partial R_\beta \to \partial S_i$, it is a local homeomorphism constructed in a similar way, because $\chi_\beta|_{\partial R_\beta}$ and $\chi_\alpha|_{\partial S_i}$ are local homeomorphisms onto $\partial F_\beta$.
Note that, to inverse $\chi_\beta|_{\partial S_i}$, a point in the preimage should be selected by path connectivity, that is, for any path $p(t)$ in $\operatorname{Cl}(R_\beta)$ from the interior point $p(0) \in R_\beta$ to the boundary point $p(1) \in \partial R_\beta$, whose image $\chi_\beta(p(t))$ has a unique lifting path $p'(t)$ in $\operatorname{Cl}(S_i)$, then set $\phi_i(p(1)) = p'(1)$.

The embed function between facets $F_\alpha$ and $F_\beta$, denoted as $\phi_{\alpha,\beta,i} : \operatorname{Cl}(R_\beta) \to \operatorname{Cl}(R_\alpha)$, is a function whose interior part $\phi_{\alpha,\beta,i}|_{R_\beta} : R_\beta \to S_i$ is a homeomorphism, and the boundary part $\phi_{\alpha,\beta,i}|_{\partial R_\beta} : \partial R_\beta \to \partial S_i$ is a surjective local homeomorphism.
For any two distinct facets $F_\beta$ and $F_\gamma$, there is $\phi_{\alpha,\beta,i}(R_\beta) \cap \phi_{\alpha,\gamma,j}(R_\gamma) = \varnothing$, otherwise $\chi_\beta(R_\beta)$ and $\chi_\gamma(R_\gamma)$ are not disjoint.  Since $\chi_\alpha(\partial R_\alpha)$ is a union of facets of lower dimension, $\partial R_\alpha$ is disjointly covered by images of interior part of embed functions.  It is obviously that it also has weak topology as a disjoint union of images of interior part of embed functions.
Because $\chi_{\beta}(\partial R_\beta)$ is a union of facets of lower dimension, $\phi_{\alpha,\beta,i}(\partial R_\beta)$ is also a union of $\phi_{\alpha,\gamma,j}(R_\gamma)$ for some lower dimensional facets $F_\gamma$ and $j$.
That shows $\partial R_\alpha$ can also be treated as a semi-regular and normal CW complex, where embed functions are treated as the characteristic functions.
Also, two embed functions, say $\phi_{\alpha,\beta,i} : \operatorname{Cl}(R_\beta) \to \operatorname{Cl}(R_\alpha)$ and $\phi_{\beta,\gamma,j} : \operatorname{Cl}(R_\gamma) \to \operatorname{Cl}(R_\beta)$ can be composed into another embed function $\phi_{\alpha,\gamma,k} = \phi_{\alpha,\beta,i} \circ \phi_{\beta,\gamma,j}$, which is a lifting between characteristic functions of the facets $F_\alpha$ and $F_\gamma$.  It shows the embed functions form an acyclic category, which reveals the incidence structure of this complex.

## The Flavor of Orientation of Incidence Relation

Our definition of orientation is different from conventional one.
There is a convention of orientation for 2D and 3D space, which is defined by order of axes.  It is almost no doubt how axes should be placed.
For 2D and 3D region, the relative orientation to their boundary can be visualized as: a disk is enclosed by counterclockwise circle, and a ball is enclosed by a sphere whose orientation is outward pointing; we consider them have positive orientation.
For an oriented simplicial complex, it is usually defined as $(\text{body orientation multivector}) = (\text{outward pointing vector}) \wedge (\text{boundary orientation multivector})$.  It can be seen as taking out a orthgonal vector from the left.  Such definition come from algebraic structure, and meets with the convention.

Our definition has reversed order to the definition in oriented simplicial complex, and doesn't meet with this convention for 3D region.  It is intentional.
In our definition, an orientation (multivector) is visualized as a simplex formed by connecting vectors head to tail one by one.  We are used to predict the z axis via x and y axis in any orientation, so it's easy to draw the third vector after drawing the first two vectors.  When we draw the first two vectors, we define a 2D orientation, and when we draw the third one, it extends into a 3D orientation.  It can be seen as an extrusion from 2D region to 3D region, in this sense, the 2D region should face inward, not like the conventional one.  That is why we define relative orientation by taking inward pointing vector from the right.

The definition of relative orentation also affect the definition of sliced image, since we require that sliced images should have the same sign to the original one.
To preserve relative orientation, the vector should be taken from the other side.
This definition is also vivid: drawing the orientation of the center first, then drawing the outward pointing vector, finally drawing the rest orientation, which is the orientation of sliced image.
If the definition in oriented simplicial complex is used, then the order of orientation of sliced image should be flipped, and it becomes harder to determine by eyes.

## Orientability of Incidence Structure

Now consider the general case, in which the function $\chi_\alpha|_{S_i} : S_i \to F_\beta$ is no longer a homeomorphism, but a connected covering map.  Multiply-connected coordinate range may have a multiple covering sheet $S_i$, in this case the lifting cannot be constructed in the same way.
<!-- Find the universal covering for the coordinate range $\Delta : \operatorname{Cl}(R_\beta') \to \operatorname{Cl}(R_\beta)$, where $R_\beta' = \Delta^{-1}(R_\beta)$ is called **relative coordinate range**.  The Deck transformations $\operatorname{Deck}(\Delta|_{R_\beta'})$ represents the symmetry of the coordinate range.  The function $\chi_\beta' = \chi_\beta \circ \Delta : \operatorname{Cl}(R_\beta') \to X$ is called **relative characteristic function**.
Note that the relative coordinate range $R_\beta'$ is a paracompact manifold, but its closure $\operatorname{Cl}(R_\beta')$ is not locally Euclidean: consider the universal covering of a disk without center $\{ (x, y) | 0 < x^2 + y^2 < 1 \}$, where the sheet for the center point is not a Euclidean space.
The embed function now should be constructed as a lifting between relative characteristic function and characteristic function, denoted as $\phi_i' : \operatorname{Cl}(R_\beta') \to \operatorname{Cl}(S_i)$.  Its Deck transformations should be a subgroup: $\operatorname{Deck}(\phi_i'|_{R_\beta'}) \subseteq \operatorname{Deck}(\Delta|_{R_\beta'})$, and the number of liftings is equal to the number of cosets.  By deciding a specific way to lift a point to the relative coordinate range, which can be represented as a function $\nabla : \operatorname{Cl}(R_\beta) \to \operatorname{Cl}(R_\beta')$ such that $\Delta \circ \nabla = \operatorname{id}$ and $\nabla(\operatorname{Cl}(R_\beta))$ is connected, the composition of embed functions can also be constructed in a similar way. ... -->

An open subset is said to be **locally connected on boundary** if the intersection of the subset and neighborhood on a boundary point of the subset is connected.
A facet in a manifold complex described by a coordinate range being locally connected on boundary is said to be in a **standard representation**.  A standard manifold complex is a manifold complex whose facets are in standard representations.
The subcomplex of a closed facet in a standard representation is a face figure on the facet.

## Homology of Incidence Structure

The failure of correspondence on the subdivision for non CW complex is caused by homology of the inner of the geometric objects.  Semi-regular normal CW complex only considers geometric objects with trivial homology, so there is correspondence on the subdivision.  But in our consideration, only connectivity (trivial $0$-homology group) is considered.
We focus on orientability of geometric objects, so only simple-connected ones are included.  Connectivity is not the essential property here, it is needed only because it should be a manifold to extend the local property to global.  If one ensures that it is possible to do so without considering them as manifolds, then constraint on connectivity can be dropped.
In practice, doing boolean operation on geometric objects may break the connectivity rule, but it can be dealed with later.
To furher consider higher order homology group, an extension should be done.

Only consider the incidence structure of semi-regular normal CW complex, the homology of the whole complex can still be studied.
Below we denote the opposite category by marking with $(\dots)^*$, for example, $\phi : F \to G$ has a corresponding morphism $\phi^* : G^* \to F^*$ in the opposite category.
In an incidence structure, a path between two linked proper objects $F$ and $G$ is a sequence of non-initial non-terminal morphisms $\phi_1^{(*)}, \phi_2^{(*)}, \dotsc, \phi_k^{(*)}$ (where $\phi_i^{(*)}$ denotes $\phi_i$ or $\phi_i^*$), such that $\phi_1 : F \to ?$ (or $\phi_1^* : F^* \to ?$) and $\phi_k : ? \to G$ (or $\phi_k^* : ? \to G^*$), and the codomain of $\phi_i$ is the same as (is opposite to) the domain of  $\phi_{i+1}$.
Two paths are said to be homotopic if they can be transformed into each other by four rules forwardly and backwardly:

1. remove $\psi, \psi^*$.
2. remove $\psi^*, \psi$.
2. replace $\psi, \psi'$ with $\psi' \circ \psi$.
3. replace $\psi^*, \psi'^*$ with $\psi^* \circ \psi'^*$.

The definition of path in the incidence structure corresponds to a continuous path in the geometric realization; the same is true for its homotopy.
