---
title: Abstract Orientable Incidence Structure and Algorithms for Finite Bounded Acyclic Categories. II. Data Structure and Fundamental Operations
author: Yu-Wei Huang\thanks{l28071504@gs.ncku.edu.tw}
date: \today
documentclass: article
header-includes: |
    \usepackage{fullpage}
abstract: |
    A data structure for finite bounded acyclic categories has been built, which is useful to encode and manipulate abstract orientable incidence structure.  It can be represented as a directed acyclic multigraph with weighted edges, where the weighs encode the algebraic structure between edges.  The fundamental operations on this data structure are investigated from geometrical, categorical and programming perspectives.
...

# Introduction

In the previous article[@huang2023abstract], we introduced the orientable incidence structure, which is a bounded acyclic category with some additional properties.  It provides another approach to investigate the computer graphics in any dimension.  In order to apply the theory to practical use, the computer needs to understand the bounded acyclic category.
It's more similar to dealing with graphs than categories; a finite category can be treated as a transitive graph with algebraic structure between edges.  Moreover, manipulating finite bounded acyclic categories is simpler than non-acyclic ones, just like manipulating directed acyclic graphs is easier than general graphs.
In this article, an efficient data structure for finite bounded acyclic categories is introduced, and fundamental operations on this data structure is developed.

# Data Structure

## Model

The most intuitive way to encode bounded acyclic categories is using a transitive directed multigraph, where nodes indicate objects, and edges indicate morphisms.  But this is not enough to describe a category, the additional information required by the category is the composition of morphisms.  The computer should also store the multiplication table of all morphisms, but this is a waste of memory because not all morphisms are composable and some cases can be omitted due to transitivity.
In the previous article, we shown that a bounded acyclic category is equivalent to the category of upper categories and downward functors, so one can model the category of upper categories instead of the bounded acyclic category, where upper categories are encoded as nodes, and downward functors between them as edges.
Since such category is acyclic, it forms a transitive directed acyclic multigraph.  Notice that there is exactly one root node for this directed acyclic multigraph (representing the host bounded acyclic category), so all others nodes (representing upper categories) are directly connected from this root node by exactly one edge (representing downward functors).
There may have multiple edges between nodes, and adjacent edges can be composed to an edge that preserves transitivity, whose rule is determined by the downward functors.  That means storing all downward functors as edges is not necessary, one can just keep some of them so that other downward functors can be obtained by following along paths.

The objects of an upper category are encoded as a set of symbols on the corresponding node, and object's mappings of downward functors between upper categories are encoded as mappings between those symbols, which are stored as the weights of edges.  The downward functor represented by a given path can be constructed by composing mappings along the path.
Objects and their mappings are now fully encoded.  Morphisms and their mappings are also full encoded by these information, as explained below.
There is no need to encode morphisms of upper categories: in an upper category, initial morphisms are also represented by its objects, and non-initial morphisms can be obtained by applying downward functors to initial morphisms of some upper categories.
There is also no need to encode composition of morphisms: consider that a downward functor maps an initial object to a non-initial object, then this downward functor should also represent the initial morphism of this non-initial object.  So the mapping representing this downward functor also represents a process of making composite morphism by the morphism this functor indicated.
At the end of the day, the computer just needs to remember objects and the mappings between them.

One can visualize this model as a graph-like diagram, which we call **utility pole diagram**.  Draw each node of graph as a vertical line, and put symbols as points on it, which indicate objects of an upper category.  One should put the initial object at the bottom.  Draw the edge of graph as serial wires connecting points on the nodes, which indicate mappings between objects.  The direction of edges should be to the right.
For example, the utility pole diagram of a cone, which is composed by seven facets, can be drawn as seven poles connected by wires, see Figure @fig:utility-pole.

![The utility pole diagram (right) of a cone (left).  Poles indicate upper categories, points on each pole indicate objects of corresponding upper category, and wires between points indicate mappings between objects.](./pictures/2/utility-pole.png){#fig:utility-pole width=100%}

We use the curvatures and colors to distinguish edges with the same parent and child nodes.  The mappings of composite functors can be obtained by following wires through a certain paths.
A path of this graph can be indicated by a string of wires ended at the bottom of a pole, which are called **base wires**.  The left endpoint of the base wires of a path indicates the identity of the corresponding functor: if the base wires of two paths start at the same point, they should end at the same node on the right, and the mappings of paths should be the same.  That means the circle formed by the base wires of two paths can be lifted up to any right endpoint.
This property is called **supportivity**; the wires of a path are said to be supported by the base wires (see Figure @fig:support).

![Supportivity of wires.  The wires (blue lines) are supported by the base wires (red lines).  The broken lines (drawn as $\approx$) means there may be multiple poles in between.](./pictures/2/support.png){#fig:support width=30%}

## Implementation

In this model, a bounded acyclic category can be fully described by all nodes and weighted edges, where nodes represent upper categories, and weighted edges represent downward functors.  However, a node cannot fully describe an upper cateogry, instead, all forwardly reachable nodes should be included, which is called an upper subgraph.
An upper subgraph also represents a bounded acyclic category, so this model can be encoded as a recursive data structure: define a data type `BAC`, which is composed by a root node and some child BACs, where the root node is connected to each root node of the child BACs by a type `Edge`.  Written in a pseudocode, it is defined as
```
define type BAC {
    field node: Node,
    field children: List of (Edge, Pointer to BAC),
}

define type Node {
    field symbols: Set of Symbol,
}

define type Edge {
    field dictionary: Map from Symbol to Symbol,
}
```
The field `children` is a list of tuple of an `Edge` and a pointer to the subgraph, where the edge is from the field `node` of this graph to the field `node` of the subgraph.
Under this definition, each BAC represents an acyclic directed multigraph, which is defined by unioning smaller graphs recursively.  This structure is similar to the recursive definition of a tree, except that the child BACs are shared.  But in fact, it really is almost a tree, as explained below.

BACs cannot be mutable referenced.  Consider a BAC `bac` with two different child BACs `subbac1` and `subbac2`, whose identities are determined by above process, and assume that there is a parent BAC `superbac` such that these two child BACs correspond to the same upper category with respect to `superbac`.
If BACs are mutable referenced, the in-place mutation of the child BAC `subbac1` with respect to `bac` will ruin the structure of the parent BAC `superbac`, since `subbac1` and `subbac2` are now different, which is fine for `bac` but not for `superbac`.  If BACs are immutable referenced, there is no such problem since child BACs can only be modified by replacement.

References to BAC should be implicit.  The same subgraphs don't represent the same upper category, but the same upper category should be represented by the same instance of BAC.
To determine which BAC indicates which upper category with respect to a given node, one should determine the identity of corresponding downward functors.  If there are two paths their functors map an initial object to the same object, these two functors should be the same, since the target object (the initial morphism of the target object) represents the identity of the functor.
Because the identity of upper category is determined by downward functors, addresses between child BACs are meaningless to corresponding bounded acyclic category.  References to nodes should therefore be immutable and implicit, and such definition of BAC is no different than the recursive definition of tree except for data manipulation.

There are two ways to implement this data structure according to mutability.
A bounded acyclic category can be implemented as a normal tree structure, where child BACs are implicitly shared.  "Implicitly shared" mean that users should not know who shared this BAC with who, since it is meaningless.  In this implementation, operations should be carefully designed so that two paths representing identical functor still point to the same BAC.  As a consequence, it is preferred to use immutable data structure and functional programming technique.
It can also be implemented as a directed acyclic graph, where child BACs are explicitly shared but encapsulated like implicitly shared BACs.  In this implementation, operations should be carefully designed so that BACs will be copied on write when there are multiple paths which represent different functors pointing to this BAC.
In this article, the former implementation will be used.

Due to the immutability nature of the first implementation, it is suitable to use Haskell to show how it works.  The purpose of the code in this work is just a proof of concept, so performance and debuggability are not concerned.  The source code will be placed in the repository [https://github.com/worldmaker18349276/bac](https://github.com/worldmaker18349276/bac).
This data structure is implemented as a weighted tree with symbol maps as weights:
```haskell
newtype BAC = BAC { edges :: [Arrow] } deriving (Eq, Ord, Show)

data Arrow = Arrow {dict :: Dict, target :: BAC} deriving (Eq, Ord, Show)

type Dict = Map Symbol Symbol

type Symbol = Natural
```
For simplicity, the value field of edge has been dropped.
The instances of BAC, called nodes, represent bounded acyclic categories, whose objects are marked by type `Symbol`{.hs}.
Some nodes are implicitly shared, but due to referential transparency, users cannot know the physical identity of the node, so one can only say that they are exactly the same.
Symbols on a node are not included in the data structure since it can be determined by the weights of edges.  The symbol list on a node can be obtained by function `symbols`, where there must be a special symbol `base` representing the initial object of the category.  There is no symbol representing the terminal object since it doesn't provide any information.  Also, in this data structure dealing with non-terminal morphisms and terminal morphisms are very different.

A type `Arrow` is defined as a structure of a dictionary and the target BAC, representing a _local embedding_ between categories.  The edges of a node can be obtained by function `edges`, which are represented as type `Arrow`{.hs}.
The weight of an edge, called a **dictionary**, is a non-empty mapping from the symbols on child node to the symbols on the parent node, representing the mapping of the objects.  It is a non-empty map because there must be a base symbol as a key.  In a node, dictionaries of its edges must cover all symbols except the base symbol, so the valid symbols can be determined by weights of outgoing edges.

A **path** of the tree, which is a sequence of connected edges, also has a derived dictionary, and it can be obtained by concatenating all dictionaries along the path by `cat`.
A path from a node to itself by following no edge is called a **null path**.  A null path possesses a trivial dictionary, which is the identity mapping of symbols of the node.  A null path is said to be an improper path.
Dictionaries of paths together with the target nodes represent downward functors between bounded acyclic categories.  It is called an **arrow** in the program, which can also be represented by a type `Arrow`{.hs}.

An arrow represents a downward functor from the category of the child node to the category of the parent node, where the mapping of objects is represented by the dictionary of an arrow, and the mapping of morphisms can be determined by further analysis of the structure of the child node.  As a downward functor, the field `target` represents an upper category constructed under the category of the parent node.
An arrow can also represent an initial morphism in the category of the parent node, where the field `target` represents the target object of this morphism.
There is an one-to-one correspondence between objects and initial morphisms, so it also represents an object in the category, in which the symbol that refers to the object is the symbol to which the dictionary maps the base symbol, and all other values of the dictionary represent all descendant objects of this object.
Two arrows starting at the same node should correspond to the same functor if their dictionaries map the base symbol to the same symbol.  In this case, the target nodes should be implicitly shared or exactly the same.  Note that it's not true the other way around; two arrows that have the same target node doesn't mean they correspond to the same functor.

In program, arrows are more useful than symbols because they contain more information.  Some algebraic operations can be performed on arrows by utilizing these information.
The arrow of a null path, which represents the identity functor, can be obtained by `root`.  The arrow of a path can be obtained by joining all edges along the path, which is implemented as a function `join`.  One can explore all upper categories under a given category using these functions, which is equivalent to explore all objects of this category.  Reversely, some arrows start at the same node are divisible, and the result can be obtained by function `divide`: the result of division between the divisor `arr12` and the dividend `arr13` is the set of arrows `arr23` such that `join arr12 arr23 = arr13`{.hs}.
As a node of a tree, an arrow knows whether a symbol refers to its descendant, which is implemented as a function `locate`.  The upper category specified by a given symbol can be obtained by tracing a symbol with an arrow, which is implemented as `arrow`.  Reversely, the symbol specifying a given arrow can be obtained with the function `symbol`, which also indicates the identity of the given arrow.

In a category represented by a node, an object can be specified by a symbol, and a morphism can be specified by a tuple of symbols: the source object of the morphism is represented by the first symbol, and it should be a valid symbol in this node; the target object of the morphism is represented by the second symbol, and it should be a valid symbol in the node referenced by the first symbol.
The object specified by a symbol can also be represented by an arrow, which can be obtained by `arrow`.  Also, the morphism specified by two symbols can be represented by a tuple of connected arrows, which corresponds to two connected downward functors.  The conversion between the two representations are implemented as the functions `arrow2` and `symbol2`.
In another viewpoint, a symbol indicates an $1$-chain of the host category, and a tuple of symbols indicates a $2$-chain, moreover, a sequence of $n$ symbols indicates a $n$-chain.

Conclude above descriptions, there are three laws for BAC:

1.  _totality_: the dictionary of an edge should be a mapping from all valid symbols on the child node to valid symbols on the parent node.
2.  _surjectivity_: all valid symbols should be covered by the dictionaries of outgoing edges, except the base symbol.
3.  _supportivity_: if dictionaries of given two paths with the same starting node map the base symbol to the same symbol, then they should have the same dictionary and target node.  Note that null paths also count.

A valid bounded acyclic category should satisfy these laws, and they immediately derive two laws:

4.  The dictionary of a proper path cannot maps a symbol to the base symbol, otherwise the target node should be the starting node.
5.  The dictionary of a proper path should map the base symbol to a unique symbol compared with other values in this dictionary, otherwise the target node will have a descendant as itself.

<!--
There are three additional laws, which are not necessary but will help advanced analysis:

1.  _continuity_: there is way to determine the successor of a symbol, and the valid symbols in a node are a contiguous sequence in which each symbol is the successor of the previous symbol, the first being the base symbol.
2.  _nondecomposability_: the dictionary of an edge should map the base symbol to a unique symbol compared with all dictionaries of sibling edges.
3.  _monotonicity_: dictionaries should be non-strictly increasing mappings.
-->

The essence of recursive types is folding.  To traverse objects of a bounded acyclic category, or equivalently, to traverse upper categories of a bound acyclic category, all descendant nodes should be visited via arrows, which is implemented as the function `fold`.  While folding, identical nodes (from the root's perspective) should only be visited once, which is important for non-purely functional programming language (support for side effects without explicit types), otherwise it is possible to obtain inconsistent results with identical inputs.
Users may more commonly fold data only under a certain symbol (visit only ancestor nodes of the node referenced by this symbol).  In this situation, the relative location of a node should be marked.  It is defined as the function `foldUnder`, which only visit the node that can reach to a given symbol.
The fold method can also be used to modify data structures.  Convenient specialized functions `modify` and `modifyUnder` handle how edges should be modified and put back into nodes.  This allows us to edit data in the form:
```haskell
dosomething :: BAC -> Maybe BAC
dosomething node = do
  -- check if this operation is valid
  guard $ ...

  -- edit the boundary node
  let res0 = ...

  -- edit edges under the boundary node
  fromReachable res0 $ node & modifyUnder src \(curr, edge) -> \case
    -- if the edge points to an outer node
    AtOuter -> ...
    -- if the edge points to the boundary node
    AtBoundary -> ...
    -- if the edge points to an inner node, which has been modified to `res`
    AtInner res -> ...
```
With those utility functions, it should be easy to manipulate BAC.  Below we will discuss how to edit a BAC from geometrical, categorical and programming perspectives.

# Fundamental Operations

The data structure BAC can be used to encode the incidence structures of geometric objects.  In the BAC, symbols on the root node represents geometric objects, and arrows represent incidence relations between geometric objects.
This implementation does not encode any meaning of arrows, only the relation and composition between arrows.  Users should associate arrows and incidence relations outside of this data structure.  Below we will focus on algebraic properties of incidence relations.

In order to manipulate geometric objects in the form of bounded acyclic categories, all geometric operations need to be rewritten.
To simplify the whole workflow, one need to develop a set of basic operations, such as boolean operations.  Even for the intersection operation, the actions in categorical level are complicated.  For example, to put two facets together, not only the relationship between two facets is needed, the relationship between their subfacets, and subfacets of subfacets are also needed.  So we need to further decompose boolean operations into more fundamental operations on category.  These operations may not make sense on geometrical perspective, but they are critical on categorical level.

Let's discuss how to intersect two balls: we just need to slice a ball by a sphere, then remove the unwanted part.
Before start slicing, how did the ball come into our world?  Moreover, how did the world began?  We need an simplest polytope as our starting point to construct all kind of polytopes.  Such polytope is called **"nullitope"**, which is a geometric object of nothing.  Then we need a method to add a ball into this polytope.  This operation is called **"introduce"**.
Now we want to slice this ball by a sphere, which should result in a UFO shape.  But before that, we need to compute the intersection of their surface, which is a circle.  We then can use "introduce" to bring the circle into our world, and claim that this circle is covered by those two spheres.  This operation is called **"incident"**.  Now we have two spheres with a circle on it, but wait, doesn't it is disconnected?  It should be separated as a cap and a cup, so we need an operation called **"disconnect"**.  Now we have two caps to build our UFO shell, but how to get rid of those two cup?  To do that, we need **"remove"** to clean up them.

Ok, there are enough tools to intersect two balls, let's describe it step-by-step.

1.  Prepare an empty space by "nullitope".
2.  Prepare a ball.
    - Create an infinite 3D space by "introduce".
    - Create a sphere with radius `2` and centered at `(0,0,1)` by "introduce", labeled as `S`.
    - Claim that the sphere `S` is covered by this 3D space using "incident".
    - Separate inner space and outer space by sphere `S` as two disconnected components using "disconnect".
    - Remove the outer space by "remove", and label the remaining one as `V`.
3.  Create a sphere with radius `2` and centered at `(0,0,-1)` by "introduce", labeled as `S'`.
4.  Cut the ball `V` by this sphere `S'`.
    - Compute the intersection between shell `S` and `S'`, which is a circle.
    - Bring this circle into the world by "introduce", labeled as `C`.
    - Claim that the circle `C` is covered by spheres `S` and `S'` using "incident".
    - Separate spheres `S` and `S'` into cups and caps by "disconnect", labeled as `S1`, `S2`, `S1'`, `S2'` separately.
    - Remove the cup `S1'` by "remove".
    - Claim that the cap `S2'` is covered by volume `V` using "incident".
    - Separate volume `V` into two part using "disconnect", labeled as `V1`, `V2`.
5.  Remove unwanted part.
    - Remove outer volume `V2` by "remove".
    - Remove cup `S1` by "remove".

Those operations have corresponding categorical meanings, which provide another perspective to investigate fundamental operations.
Now let's discuss how to define those operations.

## Empty/Singleton
**"Nullitope"** is the simplest polytope, which is a geometric object of nothing.  It is just like an empty workspace after launching GeoGebra 3D calculator.
In categorical perspective, it has only two objects: the initial object and the terminal object.  This category is called **empty bounded acyclic category**.  The empty bounded acyclic category has only one non-degenerated morphism chain, and it is locally-embedded into any nondecomposable morphism of a bounded acyclic category.
In program, it is implemented as a function `empty`, which is a node without children.

**"Singleton"** is the second simplest polytope, which represents a geometric object without boundary.  It is just like an primitive shape in the GeoGebra 3D calculator, such as a sphere, an infinite plane or a circle.
In categorical perspective, it has only one proper object.  This category is called **singleton bounded acyclic category**.
In program, it is implemented as a function `singleton`, which is a node with only one child.

## Merge Categories
**"Introduce"** bring a facet into the universe, just like we can simply drop a sphere, a cube or a cylinder into the workspace.  For example, the process of intersecting two surfaces is done by adding intersected line and claiming the incidence relations between them.  After adding intersected line, the computer doesn't know the relation between this line and those surfaces.  This doesn't break the categorical structure, so there is no need to add incidence relations at the same time.
In categorical perspective, it merges two categories into one, where the initial object and the terminal object are merged, and others proper objects are considered disjoint.
In program, it corresponds to merging trees at the root.  All symbols in the root nodes are unioned except the base symbols, which will be merged into one base symbol.  It is implemented as a function `mergeRootNodes` with a parameter `nodes :: [BAC]`{.hs}, representing the categories to merge.

## Remove a Terminal Morphism
**"Remove"** removes a facet out of the universe.  The subfacets of removed facet will not be removed.  For example, if a square is removed, its borders are not removed along with it.  The removed facet cannot be covered by other facets (not a subfacet of anther facet).
<!-- To remove a facet in general, see [Remove an Object](#remove-an-object). -->
In categorical perspective, it removes a nondecomposable terminal morphism of the given object, and as a consequence, the morphisms pointing to this object are also removed.
In program, this process corresponds to removing a leaf node specified by a symbol.  Since it is a leaf node, there is only one symbol (the base symbol) on this node.  All wires that connect to the base point of removed node should be removed, so all passing points will also be removed.  Information related to those wires will be lost (see Figure @fig:remove-node).
It is implemented as a function `removeLeafNode` with a parameter `tgt :: Symbol`{.hs}, indicating the object to remove.  The object specified by the symbol `tgt` should have nondecomposable terminal morphism.

![Remove a leaf node.  Removing a node (red pole) also removes all points and wires connected to it (red points and red lines).  In this example, there is a point (circled point) that connects to the removed node by multiple paths, exhibiting a non-trivial structure.  Removing the node will drop such information.](./pictures/2/remove-node.png){#fig:remove-node width=30%}

## Remove a Non-Terminal Morphism
In categorical perspective, "remove" removes a nondecomposable terminal morphism.  It is natural to generalize it to any nondecomposable morphism.  To remove a nondecomposable morphism, all composition rules in the multiplication table related to this morphism will also be removed.  For example, to remove morphism $\phi$, the rule $\phi \circ \phi' = \psi$ for any possible $\phi'$ and $\psi$ will also be removed.

However, removing _decomposable_ morphism is not simple; there are multiple ways to remove a decomposable morphism consistently.  For example, to remove morphism $\phi$ while there is a composition rule $\phi = \phi_1 \circ \phi_2$, one of morphism $\phi_1$ or $\phi_2$ should also be removed: one can remove $\phi_1$ then $\phi$, remove $\phi_2$ then $\phi$, or remove both $\phi_1$ and $\phi_2$ then $\phi$.  Two coherent choices are: removing all prefix ones, or removing all suffix ones.  This process can be decomposed into multiple steps of removing nondecomposable morphisms.  Here only nondecomposable morphisms are concerned.

In geometrical perspective, it is called **"unincident"** because it corresponds to removing an incidence relation.
Removing an initial morphism leads to the target object being removed, which corresponds to removing a subfacet of some facets, and such subfacet should be boundaryless.  It is the same as "remove" if it is not a subfacet of any facet.  Removing a non-initial morphism can be understood as removing a subfacet of some facets from a vertex figure, which results in "unincident" some facets.
Removing a subfacet can lead to some ill geometric shapes.  For example, it is nonsense to remove the boundary circle of a disk.  If the subfacet to be removed has a 2-dimension difference from the facet, such as a point covered by a plane, it is usually fine, otherwise it should be carefully dealt with.  For example, a point on the circle can be safely removed, but removing the endpoint of a line segment leads to an ill geometric object.

![Remove a symbol (circled point) on a node.  Left one shows that the removed symbol cannot be decomposable: there is an outgoing wire connected to a non-base point, and such wire will be dangling (red line) when the point is removed.  Right one shows that removing a nondecomposable symbol will lead to removing the entire edge (blue lines), since the base wire is removed.](./pictures/2/remove-symbol.png){#fig:remove-symbol width=50%}

In program, this process removes a symbol on a node, and keep all other unrelated wires unchanged.  Where "keep all other unrelated wires unchanged" means that only the outgoing and incoming edges of this node will be modified.  Consider a base wire passing through but not ending at this point, the starting point of this wire should not change after this process.  It is a minimal operation, since only a small part of this data structure is changed.
By removing a symbol on a node, the adjacent wires will also be removed.  It's fine to remove incoming wires, but invalid for removing outgoing wires, except when outgoing wires is connected to the base point, since now the entire outgoing edge should be removed (see Figure @fig:remove-symbol).  Symbols connected only to the base points in the right are said to be **nondecomposable**, which represent nondecomposable initial morphisms.  Above discussion shows only nondecomposable symbols can be removed.
All wires that crossed the removed wires should find alternative paths.  For all parent nodes of the source node of the removed edge, one only need to check base wires connected to the target node of the removed edge (see left one of Figure @fig:alternative-paths).  Similarly, for all child nodes of the target node of the removed edge, one only need to check base wires connected to this child node (see right one of Figure @fig:alternative-paths).
Due to the data structure we designed, some edges should be added for those alternative paths, otherwise removing this edge will violate the surjectivity of dictionaries.  Not every alternative paths should be added, since some of them are decomposable.  Define the **$f$-relative nondecomposable** morphism for any nondecomposable morphism $f$, which can only be decomposable to non-trivial 2-chain containing such morphism.  Only $f$-relative nondecomposable morphisms will become nondecomposable after removing the morphism $f$, so those morphisms should have direct edges before this operation.

![Alternative paths for the removed/added wires (blue dashed lines).  Left one shows alternative wires (purple lines) ending at the target node of the removed/added edge.  Right one shows alternative wires (green lines) starting at the source node of the removed/added edge.  The removed/added wires are related by supportivity, which form parallel triangles.](./pictures/2/alternative-paths.png){#fig:alternative-paths width=50%}

It is implemented as a function `removeNDSymbol` with a parameter `(src, tgt) :: (Symbol, Symbol)`{.hs}, indicating the morphism to remove, which should be nondecomposable, and all relative nondecomposable morphisms should have direct edges.
The decomposability of a morphism can be checked by the function `nondecomposable`, and the corresponding relative nondecomposable morphisms can be obtained by the functions `relativeNondecomposableOutgoing` and `relativeNondecomposableIncoming`.

## Add a Non-Terminal Morphism
**"Incident"** is a method to claim the incidence relations between two facets.  This method is the reverse of "unincident".  It is just like attach a point to a surface in the GeoGebra 3D calculator, but here we don't change the position of the point.
Notice that "a line segment is covered by a plane" implies "the endpoints of this line segment are also covered by this plane".  To claim A is covered by B, all objects covered by A should be already covered by B.  In this example, we need to claim "the endpoints are covered by this plane" first.  But to do that, all subfacets of endpoints, which is the null face, should be covered by this plane, and this is already true.
In the opposite, "a point is covered by an edge of a square" implies "this point is also covered by this square".  To claim A is covered by B, all objects that cover B should already cover A.  In this example, we need to claim "this point is covered by this square" first.  But to do that, all superfacet of this square, which is the universe, should cover this point, and this is already true.

In some case, it is not enough to claim incidence relations by just saying "A is covered by B".  For example, the dried persimmon shape described by equation $z^2 = (1-x^2-y^2)(x^2+y^2)^2$ is a sphere but north and south poles are pinched together, so the center point is covered by this surface in two directions.  Consider a curved line segment starting at the center point, to claim "this segment is covered by this dried persimmon shape", it is also necessary to specify "which side of this shape".  In the vertex figure of the center point, the problem becomes that "this point is covered by which one of two circles" (see right sphere of Figure @fig:dried-persimmon).
In the opposite, consider a curved line segment on this dried persimmon shape, to claim "this segment covers the center point", it is also necessary to specify "which side of this shape".  In the face figure of this shape, the problem becomes that "this segment covers which one of two points" (see left sphere of Figure @fig:dried-persimmon).

![Ambiguity in claiming incidence relations in the dried persimmon shape (left), which are equivalent to adding morphisms between two objects (right).  To claim `L` is covered by `S` (to add red dashed line in the right diagram), the vertex figure should be considered (right sphere).  To claim `P` is covered by `L'` (to add blue dashed line in the right diagram), the face figure should be considered (left sphere).](./pictures/2/dried-persimmon.png){#fig:dried-persimmon width=60%}

In categorical perspective, this process just add a non-terminal morphism into this category between two given objects.
Assume we are adding a morphism $\phi : F \rightarrow S$, and if there exists another morphism $\phi' : P \rightarrow F$ but no morphism such that $? : P \rightarrow S$, we will also need to add another morphism $\phi'' : P \rightarrow S$ such that $\phi'' = \phi \circ \phi'$, otherwise it will break the closure property of category; it is the first point we discussed above.  Similarly, if there exists another morphism $\phi' : S \rightarrow V$ but no morphism such that $? : F \rightarrow V$, we will also need to add another morphism $\phi'' : F \rightarrow V$ such that $\phi'' = \phi' \circ \phi$; it is the second point we discussed above.  So we should add those morphisms first, and it is possible by recursively repeating it down/up to the initial/terminal object.
After confirming that closure property can be retained, we need to expand the multiplication table of morphisms.  We only need to provide how to compose nondecomposable morphisms, since other cases can always be decomposed into this case.  Even though this process can be automatically done in the most case, but for non-trivial case it becomes necessary.

The choices of new composition rules should agree with the existing equivalence relations: if we add a morphism $\phi : S \rightarrow F$ and claim relations $\phi_1' = \phi \circ \phi_1$ and $\phi_2 = \phi_2' \circ \phi$, where $\phi_1 : P \rightarrow S$, $\phi_2 : S \rightarrow V$, $\phi_1' : P \rightarrow F$, $\phi_2' : F \rightarrow V$, the equivalence relation $\phi_2 \circ \phi_1 = \phi_2' \circ \phi_1'$ should already exist.
Also, if we claim that $\phi_1' = \phi \circ \phi_1$ and $\phi_2' = \phi \circ \phi_2$, where $\phi_1 : P_1 \rightarrow S$ and $\phi_2 : P_2 \rightarrow S$, and there exists two morphisms $\psi_1 : V \rightarrow P_1$ and $\psi_2 : V \rightarrow P_2$, such that $\phi_1 \circ \psi_1 = \phi_2 \circ \psi_2$, then the equivalence relation $\phi_1' \circ \psi_1 = \phi_2' \circ \psi_2$ should already exists.
A dual version should also hold.
They can be concluded into three laws:

1.  $\phi_R' = \phi \circ' \phi_R \land \phi_L' = \phi_L \circ' \phi \implies \phi_L' \circ \phi_R = \phi_L \circ \phi_R'$.
2.  $\phi_{R1}' = \phi \circ' \phi_{R1} \land \phi_{R2}' = \phi \circ' \phi_{R2} \land \phi_{R1} \circ \zeta_{R1} = \phi_{R2} \circ \zeta_{R2} \implies \phi_{R1}' \circ \zeta_{R1} = \phi_{R2}' \circ \zeta_{R2}$.
3.  $\phi_{L1}' = \phi_{L1} \circ' \phi \land \phi_{L2}' = \phi_{L2} \circ' \phi \land \zeta_{L1} \circ \phi_{L1} = \zeta_{L2} \circ \phi_{L2} \implies \zeta_{L1} \circ \phi_{L1}' = \zeta_{L2} \circ \phi_{L2}'$.

Where $\circ'$ is the composition related to $\phi$, which decides how to compose the new morphism with old one:

1.  For $\phi_R : S' \rightarrow S$, $\phi_R' = \phi \circ' \phi_R$ is a morphism $\phi_R' : S' \rightarrow F$.
2.  For $\phi_L : F \rightarrow F'$, $\phi_L' = \phi_L \circ' \phi$ is a morphism $\phi_L' : S \rightarrow F'$.

One only need to define the composition rule for all nondecomposable ones of $\phi_R$ and $\phi_L$.  There are multiple choices of $\phi_R' : S' \rightarrow F$ as a result of $\phi \circ' \phi_R$, and each choice can be denoted as a tuple $(\phi_R', \phi_R)$ called a **cofraction**.  Similarly, a choice of the composition rule in another direction can be denoted as a tuple $(\phi_L', \phi_L)$ called an **fraction**.  Fractions and cofractions form a vertex set, where they are grouped by $\phi_R$ and $\phi_L$.  To make a composition rule, one should choose a vertex for each group.

The third constraint with $\phi_{L1} = \phi_{L2}$ excludes some fractions.  A **fork** of a morphism $\phi$ is a pair of distinct morphisms $\psi$, $\psi'$ such that $\psi \circ \phi = \psi' \circ \phi$.  A fraction $(\phi_L', \phi_L)$ is valid if forks of the morphism $\phi_L$ are also forks of the morphism $\phi_L'$.
Similarly, some cofractions are excluded by the second constraint.

The first constraint limits how to choose $\phi_L'$ and $\phi_R'$ for each pair of $\phi_L$ and $\phi_R$.  For a valid choice of pair $(\phi_L', \phi_R')$, we draw an edge between the fraction $(\phi_L', \phi_L)$ and the cofraction $(\phi_R', \phi_R)$.  Such construction makes the induced subgraph of vertex groups $\phi_L$ and $\phi_R$ forms a biclique cover (disjoint union of complete bipartite graphs).

The second constraint also limits how to choose $\phi_{R1}'$ and $\phi_{R2}'$ for each pair of $\phi_{R1}$ and $\phi_{R2}$.  Define **pseudo-equalizer** between $\phi_{R1}$ and $\phi_{R2}$, which is a pair of morphisms $(\psi, \psi')$ such that $\phi_{R1} \circ \psi = \phi_{R2} \circ \psi'$.
Two cofractions $(\phi_{R1}', \phi_{R1})$ and $(\phi_{R2}', \phi_{R2})$ are compatible if all pseudo-equalizers between $\phi_{R1}$ and $\phi_{R2}$ are also pseudo-equalizers between $\phi_{R1}'$ and $\phi_{R2}'$.
Note that one only need to check all minimal pseudo-equalizers between $\phi_{R1}$ and $\phi_{R2}$.  For a valid choice of pair $(\phi_{R1}', \phi_{R2}')$, we draw an edge between cofractions $(\phi_{R1}', \phi_{R1})$ and $(\phi_{R2}', \phi_{R2})$, and the induced subgraph also forms a biclique cover.
The same analysis can be applied to the third constraint.

Finally, it leads to a graph problem: find a complete subgraph of a semi-complete multipartite graph by selecting a vertex in each group.  A **semi-complete multipartite graph** is a multipartite graph where the induced subgraph of each pair of groups is a biclique cover.
In the practical application of geometry, it is not necessary to actually find all possible solutions of this problem, since selecting are done by geometric calculations.  This constraint can be used to check if the geometric calculations are conflicting, or reduce the amount of calculations by some strategies: one can utilize information theory to estimate the entropy of selection event for each group, and calculate the largest one first.

In program, this process adds a symbol to a node, and keep all other unrelated wires unchanged.
The wires connected to this point should also be added.  It's fine to add an incoming wire, but it is impossible to add an outgoing wire to an existing outgoing edge.  That means the added symbol should be nondecomposable, and a new edge should be added such that the base wire is connected to this point (see Figure @fig:add-symbol).  The target node of the added edge may be unreachable from the given node.  One should notice that the added edge shouldn't form a directed loop in the graph.

![Add a symbol (circled point) to a node.  Left one shows that the added symbol should be nondecomposable: there is no way to add a wire (red line) for an existing edge.  Right one shows that adding a nondecomposable symbol will lead to adding the entire edge (blue lines).](./pictures/2/add-symbol.png){#fig:add-symbol width=50%}

Each added wire can be determined by following process: for any pair of connected edges in which one is the added edge, a base wire of this path should be specified so that a wire can be added like Figure @fig:add-wires-determine.  Some wires are determined by supportivity.
Such choice is not arbitrary, supportivity must still hold after adding wires.
For a pair of connected edges in which the second is the added edge (left one of Figure @fig:alternative-paths), its base wire (lower purple line) together with two wires form a triangle, and all added outgoing wires (blue dashed lines) should be supported by this triangle.  Different triangles must agree with each other.
Similarly, for a pair of connected edges in which the first is the added edge (right one of Figure @fig:alternative-paths), its base wire (lower green line) together with two wires form a triangle, and some added outgoing wires (blue dashed lines) should be supported by this triangle.  Different triangles should agree with each other.
Moreover, if there is a circle formed by two base wires of the target node (see Figure @fig:add-wires-constraint), a pair of corresponding added wires should be supported by such circle.

![Determine added wires (blue dashed line).  To determine an added incoming wire (left diagram), a base wire (purple line) should be specified.  To determine an added outgoing wire (right diagram), a base wire (green line) should be specified.](./pictures/2/add-wires-determine.png){#fig:add-wires-determine width=40%}

![Another constraint for adding wires.  Each pair of added incoming wires (blue dashed lines) should be supported by a base circle.](./pictures/2/add-wires-constraint.png){#fig:add-wires-constraint width=20%}

The possible choices can be obtained by a helper function `findValidCofractionsFractions`, which returns two groups of picklists.
The second group contains picklists of fractions, which are used to determine the outgoing wires (right one of Figure @fig:add-wires-determine).  The first group contains picklists of cofractions, which are used to determine the incoming wires (left one of Figure @fig:add-wires-determine).  User should select one of fraction or cofraction for each picklist.  This does not guarantee a valid choice.  A valid choice of fractions and cofractions can be checked by functions `compatibleFractions`, `compatibleCofractions` and `compatibleCofractionsFractions`.

The process of adding a non-terminal morphism is implemented as a function `addNDSymbol` with parameters `src, tgt, sym :: Symbol`{.hs} and `src_alts :: [Cofraction]`{.hs} and `tgt_alts :: [Fraction]`{.hs}.  `src` and `tgt` indicate source object and target object of the added morphism, and `(src, sym)` will indicate the added morphism.  `src_alts` is the list of picked cofractions, and `tgt_alts` is the list of picked fractions.

## Add a Terminal Morphism
Above we discuss how to add a non-terminal morphism _for two reachable objects_.  It is not the complete inverse of "remove a morphism" because there are two special cases: removing an initial or terminal morphism will result in the object being removed, which also drop a lot of information, so that cannot then be directly added back.  The reverse processes of these two cases cannot be done by this method.

In categorical perspective, to add a terminal morphism $\phi : F \to \mathbb{U}$, one should also add an object $F$ and its incoming morphisms.  An incoming morphism, say $\psi : S \to F$, and the added terminal morphism $\phi$ should be composable, and the result, denoted as $\phi \circ' \psi$, should be assigned to an unique terminal morphism $\zeta : S \to \mathbb{U}$.
The compositions between added incoming morphisms $\psi : S \to F$ and existing morphisms, say $\xi : V \to S$, also need to be given, the result, denoted as $\psi \circ'' \xi$, should be assigned to another incoming morphism $\psi' : V \to F$.
Also, the new composition rules $\circ''$ and $\circ'$ should respect to original ones: for two compositions $\psi' = \psi \circ'' \xi$ and $\zeta = \phi \circ' \psi$, there is $\zeta' = \phi \circ' \psi'$ for $\zeta' = \zeta \circ \xi$.

Consider an added incoming morphism $\psi : S \to F$, for any two parallel incoming morphisms $\xi, \xi' : V \to S$, one should decide $\psi \circ'' \xi$ and $\psi \circ'' \xi'$ should be equivalent or not.  As a reverse process of removing terminal morphism, such information has been dropped by removing terminal morphism.
To minimize input information, we choose the most trivial rule: let $\psi \circ'' \xi$ and $\psi \circ'' \xi'$ be assigned to different morphisms if $\xi \neq \xi'$.  Where we further assume that the source objects of all added incoming morphisms have a unique maximum $S$, so that all other incoming morphisms can be unqiuely derived by the incoming morphism $\psi : S \to F$.  In this setup, the new composition rules already respect to original ones.
This operation can also be seen as inserting an object in the middle of a terminal morphism, such that it can be decomposed into two added morphisms.

Utilizing this simplified operation, the reverse process of removing a terminal morphism now can be built.
First, insert an object in the middle of a terminal morphism, which will not introduce additional structure.
Second, repeat the first step, and merge all added objects by merging their initial morphisms (see [Merge Non-Terminal Morphisms](#merge-non-terminal-morphisms)), so that all incoming morphisms of all added objects are disjointly unioned together.
And third, merge some incoming morphisms of added objects (see [Merge Non-Terminal Morphisms](#merge-non-terminal-morphisms)), so that the additional structure can be encoded.

In geometrical perspective, it corresponds to "add a trivial facet", which is a reverse process of "removing a trivial facet".  A facet is said to be trivial if it has no superfacet and has only one direct subfacet, and the incidence relation is directly inherited from this subfacet.  This is like extruding a facet, which make a superfacet on top of it.  No subfacet will be glued after extruding (no new incidence relation will be created).

![Add a leaf node (blue pole) to a given node (red pole).  The left diagram shows that all added wires (blue lines) should have the same shape to the supporting base wires (red lines).  The two diagrams on the right shows the rules: if two base wires (red lines) start at the different/same points, the added wires (blue lines) should also start at the different/same points.](./pictures/2/add-leafnode.png){#fig:add-leafnode width=100%}

In program, it is a process to add a leaf node to a node.  A symbol is also added to the node, which is connected to the added leaf node.  The wires to the leaf node should also be added for every ancestor nodes, which should have the same shape to the base wires of the node (see Figure @fig:add-leafnode).
It is implemented as a function `addLeafNode` with parameters `src, sym :: Symbol`{.hs} and `inserter :: (Symbol, Symbol) -> Symbol`{.hs}.  `src` indicates an object whose terminal morphism will be interpolated, and `(src, sym)` will indicate the only morphism from such object to the inserted object.  For all incoming morphisms of the object `src`, say `(s1, s2)`, the pair of symbol `(s1, inserter (s1, s2))` will indicate the incoming morphism of the inserted object with the same source object.

## Add an Initial Morphism
The opposite of above operation is to add an initial morphism.
To add an initial morphism $\phi : \varnothing \to F$, one should also add an object $F$ and its outgoing morphisms.  An outgoing morphism, say $\psi : F \to S$, and the added initial morphism $\phi$ should be composable, and the result, denoted as $\psi \circ' \phi$, should be assigned to a unique initial morphism $\zeta : \varnothing \to S$.
The compositions between added outgoing morphisms $\phi : F \to S$ and existing morphisms, say $\zeta : S \to V$, also need to be given, the result, denoted as $\xi \circ'' \psi$, should be assigned to another outgoing morphism $\psi' : F \to V$.
Also, the new composition rules $\circ''$ and $\circ'$ should respect to original ones: for two compositions $\psi' = \xi \circ'' \psi$ and $\zeta = \psi \circ' \phi$, there is $\zeta' = \psi' \circ' \phi$ for $\zeta' = \xi \circ \zeta$.

Similarly, we only consider the most trivial case.  There is a minimal object $S$ such that the added outgoing morphism $\psi : F \to S$ uniquely determines the other outgoing morphisms by composition: $\xi \circ'' \psi$ and $\xi' \circ'' \psi$ are different outgoing morphisms iff $\xi \neq \xi'$.
This operation can also be seen as inserting an object in the middle of an initial morphism, such that it can be decomposed into two added morphisms.

The reverse process of removing an initial morphism now can be built.
First, insert an object in the middle of an initial morphism.
Second, repeat the first step, and merge all added objects into one (see [Merge Terminal Morphisms](#merge-terminal-morphisms)), so that all outgoing morphisms of all added objects are disjointly unioned together.
And third, merge some outgoing morphisms of added objects (see [Merge Non-Terminal Morphisms](#merge-non-terminal-morphisms)), so that the additional structure can be encoded.

<!-- In program, this process adds a symbol to the root node, and this symbol should reference to a new node, which consists of descendants of the root as child nodes.  This means there should already be a base wire connected to each child node, which and the base wire passing through the added node form a circle.  Notice that the dictionaries determined by different circles should be consistent with each others, which is similar to the previous subsection [Add a Non-Terminal Morphism](#add-a-non-terminal-morphism) (see right one of Figure @fig:alternative-paths).
This is difficult to handle because the user needs to decide all composition rules at once.  As a reverse process of removing an initial morphism which drops a lot of information, it is normal to have complex information to enter. -->

<!-- To simplify the process, it can be decomposed into multiple operations, as one can decompose removing an initial morphism into multiple operations.
Removing an initial morphism of given object is the same as: removing all non-terminal outgoing morphism of given object (see [Remove a Non-Terminal Morphism](#remove-a-non-terminal-morphism)) then removing the given object by splitting (see [Split an Object/Category](#split-an-objectcategory)).  It is implemented as a function `removeRootNDSymbol'`.
Reversely, adding back an initial morphism of a given object is the same as: merging this category with a singleton bounded acyclic category (see [Merge Categories](#merge-categories)) then adding back all related morphisms (see [Add a Non-Terminal Morphism](#add-a-non-terminal-morphism)).
But manually adding all output morphisms is still tedious, especially if their constraints are complex. -->

![Insert a node (purple pole) in the middle of an arrow.  The outgoing edge of the added node has one-to-one dictionary, and the incoming edge has the same shape as the original arrow except the new base wire (purple line).](./pictures/2/insert-node-on-root.png){#fig:insert-node-on-root width=20%}

In geometrical perspective, it creates an boundaryless subfacet on a facet, for example, creates a point on a plane, or creates a circle in a box.  The created subfacet is placed at the inner of the facet, so that the incidence relations to its superfacets are directly inherited from it.

In program, it is a process that add a node in the middle of an arrow started at the root (see Figure @fig:insert-node-on-root).  The inserted node has only one edge, and its dictionary is one-to-one, so there is no additional structure.  A corresponding symbol should be added to the root node, which connects to the base point of the added node.
It is implemented as a function `addParentNodeOnRoot` with parameters `tgt, sym :: Symbol`{.hs} and `mapping :: Dict`{.hs}, where `tgt` indicates the initial morphism to be interpolated, and `sym` will indicate the incoming morphism of the added object, and `mapping` is the dictionary of the outgoing morphism of the added object.

## Split a Non-Terminal Morphism
**"Disconnect"** is used to separate disconnected components of a disconnected facet, such ill facet may be produced after claiming incidence relation.  For example, after claim that a circle is covered by a sphere, the sphere becomes disconnected: the sphere has been cut into a cap and a cup.  Local connectedness can also be manipulated by this way.

The connectedness of a facet is manifested by identity of morphisms, so in categorical perspective, it corresponds to splitting a morphism into multiple parts, and each part represents each connected component.  After splitting the target morphism, one should also figure out how to modify the multiplication table.  The composition of the target morphism and other morphisms will be duplicated for each splitted one.  For the composition that result in the target morphism, things are complicated.  We need to find all morphism chains of the target morphism, and determine which chain will compose which splitted morphism.  For example, a sphere with a circle on it can be splitted into a cap and a cup; one covers this circle in positively-oriented way, another in negatively-oriented way.
Splitting the maximum chains means breaking equivalence relations, which is not always possible; one should find a way to consistently break equivalence relations.  All equivalence relations to be broken should be a minimal equivalence relation: for equivalence relation $\phi_1 \circ \dots \circ \phi_n = \phi_1' \circ \dots \circ \phi_t'$ there is no non-trivial subpath decomposition $(\phi_1 \circ \dots \circ \phi_m) \circ (\phi_{m+1} \circ \dots \circ \phi_n) = (\phi_1' \circ \dots \circ \phi_s') \circ (\phi_{s+1}' \circ \dots \circ \phi_t')$ such that $\phi_1 \circ \dots \circ \phi_m = \phi_1' \circ \dots \circ \phi_s'$ and $\phi_{m+1} \circ \dots \circ \phi_n = \phi_{s+1}' \circ \dots \circ \phi_t'$.  If one try to break some relations aren't minimal equivalence relations, one of sub-relations should also be broken.  In this case, one should break this sub-relation first in the same way.  So it is limited that broken equivalence relations should be minimal.  The constraint of minimal equivalence relations just corresponds to the condition of linked objects of the section category of the target morphism, in this point of view, this process just separates out splittable parts in a category.

In program, this process splits a symbol on a node into two, and keep all other unrelated wires unchanged.
Focus on the wires passing through the point to be splitted, the incoming wire should be splitted in two, and the outgoing wire should choose to connect to one of the splitted points (see left one of Figure @fig:split-wires).  If there are outgoing wires directly connects to a base point, they should also choose to connect to one of the splitted points respectively (see right one of Figure @fig:split-wires), even they represent the same morphism.

![Split a symbol (circled point) on a node.  Left one shows that splitting symbols results in splitting of incoming wires and choosing a side for outgoing wires (red line or blue line).  Right one shows that splitting a symbol with a direct edge to the referenced node results in ambiguous decisions (red line and blue line).](./pictures/2/split-wires.png){#fig:split-wires width=70%}

The new dictionaries of incoming edges should map two splitted symbols to the same symbol as before, and the new dictionaries of outgoing edges should maps to one of the splitted symbols: it should be decided where the mapping to the old symbol should now maps to, and such choices aren't arbitrary.  Considering two outgoing wires starting at the point to be splitted, they should be modified to start at the same splitted symbol if they are supported by a circle of two base wires (see Figure @fig:split-constraints).  Since such base wires are not modified, the supportivity ensures that they should start at the same point.  This constraint is the same as the condition of linked objects.

![Constraints for splitting symbol.  Two outgoing wires which are supported by a circle of base wires (red dashed lines) should connect to the same splitted point (circled point).](./pictures/2/split-constraints.png){#fig:split-constraints width=70%}

A function `partitionPrefix` is defined to determine splittable parts, which has a parameter `tgt :: Symbol`{.hs}, indicating the morphism to partition.  This function searches for all $3$-chains of given morphism, in which the first and the third arrows are edges.  For each $3$-chain, its two direct subchains indicate two linked minimal and maximal objects.  The return value is a list of groups of tuples of symbols, each group contains all symbols on child nodes that should be mapped to the same splitted symbol.
The main process is implemented as a function `splitSymbol`, which has three parameters `(src, tgt) :: (Symbol, Symbol)`{.hs} and `partition :: [(Symbol, [(Symbol, Symbol)])]`{.hs} and `direct_splitted_symbols :: [Symbol]`{.hs}.  `(src, sym)` for all `(sym, group) <- partition` indicates a splitted morphism, and the morphism chains in the group `group` will compose to this morphism.  `direct_splitted_symbols` is the list of splitted symbols for each the direct edge, which is required due to the ambiguity.  The splitted morphism assigned to only one edge becomes a nondecomposable morphism.

## Split a Terminal Morphism/Category
Splitting a non-terminal morphism corresponds to disconnect a facet or a vertex figure, while splitting a terminal morphism, which leads to the source object being splitted, corresponds to split a facet from two sides, so we call this process **"split"**.  For example, a point covered by two segments in two directions can be splitted into two points, so that they are covered by two segments respectively.  It is useful when one needs to separate two disconnected facets with shared boundaries.  Complex shared boundaries can be splitted from up to down using "split".  For example, to split two sticked cubes, one needs to split the shared facet first, then split shared edges and shared vertices.  After that, one can split this category into two, and rotating or moving them respectively now works.
Splitting the terminal morphism of the initial object is a special case, which is just splitting a category into multiple categories. this is the reverse process of merging categories.

In categorical perspective, splitting a terminal morphism $\phi : F \to \mathbb{U}$ into $N$ parts is special since the object $F$ is also splitted.  Such process can be further decomposed into: duplicate all incoming morphisms of object $F$, then split initial morphism $\phi' : \varnothing \to F$, terminal morphism $\phi : F \to \mathbb{U}$ and object $F$ simultaneously.
To duplicate all incoming morphisms, one should start with minimal ones, so that longer ones can be duplicated coherently.  Denote the duplications of an incoming morphism $\psi' : P \to F$ as $(\psi_n' : P \to F)_{n = 1 \sim N}$. "Duplicate" means they behave the same up to indices, that is, $\xi \circ \psi_n' = \xi \circ \psi_m'$ for all $\xi : F \to G$ and $\psi_n' \circ \zeta = \psi_n'' \iff \psi_m' \circ \zeta = \psi_m''$ for all $\zeta : Q \to P$.
To split initial and terminal morphisms and the given object simultaneously, the target object of incoming morphisms and the source object of outgoing morphisms will change.  Let's say the outgoing morphism $\xi_m : F \to G$, which is assigned to be splitted into $m$-th group, now becomes $\tilde{\xi}_m : F_m \to G$, and incoming morphisms $(\psi_n' : P \to F)_{n = 1 \sim N}$ now become $(\tilde{\psi}_n' : P \to F_n)_{n = 1 \sim N}$.  For any pair of an incoming morphism $\tilde{\psi}_n'$ and an outgoing morphism $\tilde{\xi}_m$ with $n \neq m$, the composition between them is no longer possible, so such case will be removed from the multiplication table.  Before this step, there is a morphism $\eta = \xi_m \circ \psi_n'$, which will not be removed because for any incoming morphism $\tilde{\psi}_n' : P \to F_n$, there is $\tilde{\psi}_m' : P \to F_m$ such that $\tilde{\xi}_m \circ \tilde{\psi}_m' = \eta$.
Splitting an initial morphism also satisfies the same statement in an opposite way.

In program, this process splits a node into multiple parts.
The symbols on this node (except the base symbol) should be distributed to each part, as should the wires connected to them (see left one of Figure @fig:split-node).  The symbols support or are supported by the same symbol should be distributed to the same part (see Figure @fig:split-node-constraint).
All wires that connect to the base symbol of this node should be duplicated, so all passing points will also be duplicated (see right one of Figure @fig:split-node).
For the special case of splitting a category, it should be defined in another function since it has different return type.  Because it is equivalent in the categorical perspective, the criteria is the same.

![Split a node (purple pole).  Left one shows symbols on the node (red point and blue point) will be distributed to each part (red pole and blue pole), as will the connected wires.  Right one shows the points connecting to the base point of the node will be duplicated (red points and blue points).](./pictures/2/split-node.png){#fig:split-node width=70%}

![Constraints for splitting a node.  It shows that the symbols (normal points) support (right one) or are supported by (left one) the same symbol (circled points) should be distributed to the same part.](./pictures/2/split-node-constraint.png){#fig:split-node-constraint width=40%}

To determine splittable parts, an utility function `partitionSymbols` is also defined, which is similar to `partitionPrefix`.  The function `partitionSymbols` finds splittable groups of symbols by applying union find algorithm to all values of dictionaries of edges.
The process of splitting a category is defined as a function `splitRootNode` with a parameter `partition :: [[Symbol]]`{.hs}, which are groups of symbols representing each splitted category.  Splitted categories are built just by separating the edges of the root via `partition`.
The process of splitting an object is defined as a function `splitNode` with parameters `tgt :: Symbol`{.hs}, the symbol of the object to split, and `partition :: [((Symbol, Symbol) -> Symbol, [Symbol])]`{.hs}.  For all incoming morphisms of the object to split, say `(s1, s2)`, the pair of symbol `(s1, splitter (s1, s2))`{.hs} for `(splitter, _) <- partition` will indicate the incoming morphism of splitted object with the same source object.

## Merge Non-Terminal Morphisms
The reversed process of "disconnect" is **"connect"**.  It is usually used to union two disjoint facets.  This is needed when, for example, merging two sticked squares into one rectangle: before remove the boundary between them, one should union the area of two squares.  In that moment, the merged geometric object becomes disconnected.
The facets to be merged should be covered by the same facets.  For example, you cannot merge two sticked squares which are faces of two different cubes; you should first merge the two cubes.

In categorical perspective, this process merges multiple non-terminal morphisms into one.  Merging two morphisms $\phi_{n0}$ and $\phi_{m0}'$ means letting $\phi_{n0} = \phi_{m0}'$, which implies equivalence relations $\phi_n \circ \dots \circ \phi_1 \circ \phi_0 = \phi_m' \circ \dots \circ \phi_1' \circ \phi_0'$ between their morphism chains $\langle \phi_n, \dots, \phi_2, \phi_1 \rangle$ and $\langle \phi_m', \dots, \phi_2', \phi_1' \rangle$.
To merge two morphisms $\phi : S \to F$ and $\phi' : S \to F$, if there is a morphism $\psi : P \to S$, the equivalence relation $\phi \circ \psi = \phi' \circ \psi$ should already exist.  Similarly, if there is a morphism $\psi : F \to V$, the equivalence relation $\psi \circ \phi = \psi \circ \phi'$ should already exist.
When merging two initial morphisms $\phi : \varnothing \to F$ and $\phi' : \varnothing \to F'$, the target objects of morphisms are not the same.  In this case, one should find an **upper isomorphism** of their upper categories, which is an isomorphism $\mu : \mathcal{F} \operatorname{\uparrow} F' \to \mathcal{F} \operatorname{\uparrow} F$ such that their downward functors are equivalent under it: $F^\downarrow \circ \mu = F'^\downarrow$.

![Constraint for merging two symbols (circled points).  The incoming wires (black lines) should connect to the same point.  The wires (upper blue line and upper red line) supported by the base wires of this two symbols (lower blue line and lower red line) should have the same startpoint and endpoint.](./pictures/2/merge-symbols-constraint.png){#fig:merge-symbols-constraint width=30%}

In program, this process merges multiple symbols on a node, and keep all other unrelated wires unchanged.
The incoming edge of this node should maps the symbols to be merged to the same point.  The nodes referenced by these symbols should be the same, and their dictionaries should be the same except the base one, otherwise supportivity will be violated (see Figure @fig:merge-symbols-constraint).  If their dictionaries map one symbol to two different symbols, user should first merge those symbols.
When merging non-initial morphisms, there is no need to check whether they have the same target node, since it is already implied by another requirement.  But for merging initial morphisms, this is important.  To merge initial morphisms, the target nodes should be equivalent in data structure.  If they are equivalent in category but not in data structure, they should be unified via `relabel` and `rewire`.  Only target nodes are needed to be relabeled and rewired, since their descendants are already the same, as implied by another requirement.

The process of merging morphisms is implemented as a function `mergeSymbols` with parameters `(src, tgts) :: (Symbol, [Symbol])`{.hs}, indicating morphisms to merge, and merged symbol `sym :: Symbol`, so `(src, sym)` will be indicate the merged morphism.
When merging initial morphisms, it will checks if the structures of the target nodes are the same.  Users should unify target nodes before merging.

## Merge Terminal Morphisms
In the previous subsection, we discuss the process of merging non-terminal morphisms called "connect", which is the reverse process of "disconnect", while merging terminal morphisms is called **"merge"**, which is the reverse process of "split".  It can be used to merge facets.  For example, stick two squares by merging their edges, so that this edge now is covered by the two squares.  The facets to be merged should cover the same facets.  In the above case, before merging edges, their vertices should be merged first.

A categorical perspective can be obtained by reversing the discussion of [splitting a terminal morphism](#split-a-terminal-morphismcategory).  Merging $N$ terminal morphisms $(\phi_n : F_n \to \mathbb{U})_{n = 1 \sim N}$ is special since their source objects are different.  Such process can be further decomposed into: merge initial morphisms $(\phi_n' : \varnothing \to F_n)_{n = 1 \sim N}$, terminal morphisms $(\phi_n : F_n \to \mathbb{U})_{n = 1 \sim N}$ and objects $(F_n)_{n = 1 \sim N}$ simultaneously, then un-duplicate all incoming morphisms of the merged object.
To merge initial and terminal morphisms and objects simultaneously, the target object of incoming morphisms and the source object of outgoing morphisms will change.  Let's say the outgoing morphism $\xi_m : F_m \to G$ now becomes $\tilde{\xi}_m : F \to G$, and the incoming morphism $\psi_n' : P \to F_n$ now becomes $\tilde{\psi}_n' : P \to F$.  Incoming morphisms have been grouped into $(\tilde{\psi}_n' : P \to F)_{n = 1 \sim N}$ according to certain properties, such that the second step can be done.  For any pair of an incoming morphism $\tilde{\psi}_n'$ and an outgoing morphism $\tilde{\xi}_m$ with $n \neq m$, the composition between them is now possible, so such case should be added to the multiplication table.  The result of $\tilde{\xi}_m \circ \tilde{\psi}_n'$ should be set as $\tilde{\xi}_m \circ \tilde{\psi}_m'$, where $\tilde{\psi}_n'$ and $\tilde{\psi}_m'$ are in the same group.
To un-duplicate all incoming morphisms, one should start with maximal ones, so that the shorter ones can be un-duplicated coherently.  Each group of incoming morphisms $(\tilde{\psi}_n' : P \to F)_{n = 1 \sim N}$ will be identified as the same morphism, then be denoted as $\tilde{\psi}' : P \to F$, which is called an un-duplication.  They can be "un-duplicated" only if they behave the same up to indices, that is, $\xi \circ \tilde{\psi}_n' = \xi \circ \tilde{\psi}_m'$ for all $\xi : F \to G$ and $\tilde{\psi}_n' \circ \zeta = \tilde{\psi}_n'' \iff \tilde{\psi}_m' \circ \zeta = \tilde{\psi}_m''$ for all $\zeta : Q \to P$, where $\tilde{\psi}_n' : P \to F$ and $\tilde{\psi}_m' : P \to F$ are in the same group, $\tilde{\psi}_n'' : Q \to F$ and $\tilde{\psi}_m'' : Q \to F$ are in the same group.

Conclude above discussion, to merge terminal morphisms $(\phi_n : F_n \to \mathbb{U})_{n = 1 \sim N}$, objects $(F_n)_{n = 1 \sim N}$ should have the same lower closure on the induced poset except upper bounds.  Furthermore, their incoming morphisms should be grouped into $(\psi_n' : P \to F_n)_{n = 1 \sim N}$ such that they behave the same up to indices: $\phi_n \circ \psi_n' = \phi_m \circ \psi_m'$ and $\psi_n' \circ \zeta = \psi_n'' \iff \psi_m' \circ \zeta = \psi_m''$ for all $\zeta : Q \to P$ and $(\psi_n' : P \to F_n)_{n = 1 \sim N}$ and $(\psi_n'' : Q \to F_n)_{n = 1 \sim N}$.
This requirement is equivalent to find **lower isomorphisms** between them, which are isomorphisms between their lower categories $\mu_{nm} : \mathcal{F} \operatorname{\downarrow} F_m \to \mathcal{F} \operatorname{\downarrow} F_n$ such that their upward functors are equivalent under it: $F_n^\uparrow \circ \mu_{nm} = F_m^\uparrow$.

![Merge two nodes (blue pole and red pole).  Left one shows wires passing through the nodes being merged (blue pole and red pole) are now passing through the merged node (purple pole) without crossing.  Right one shows the base points of the nodes (normal points) should be merged into one point, so the base wires connected to these points (blue lines and red lines) should be merged coherently, which leads to some points (blue circled points and red circled points) to be merged.](./pictures/2/merge-nodes.png){#fig:merge-nodes width=50%}

![An invalid case happens when merging symbols referencing the nodes being merged.  To merge two triples of symbols (blue, red and green circled points), the shape of incoming wires should be the same (blue, red and green lines), otherwise the result will have different shape.](./pictures/2/merge-nodes-invalid.png){#fig:merge-invalid width=20%}

In program, this process merges multiple nodes into one node.
All symbols (except base symbols) on the nodes being merged are disjointly unioned.  Wires connected to these symbols will remain the same.  But the wires connected to base symbols should be modified since they are now merged into one base symbol (see left one of Figure @fig:merge-nodes).
Consider the common parent of the nodes to be merged, which may have multiple edges between them (see right one of Figure @fig:merge-nodes).  To merge nodes, these edges should also be merged.  It should be decided which base wire should be merged into which.  It causes some symbols on the parent node to be merged.  All symbols referencing the nodes being merged also need to be merged coherently.  "Coherent" means the shape of base wires should remain the same after merging.
Note that incorrectly merging incoming edges will result in inconsistent situations.  For example, consider two triples of symbols on a node, say `(1, 2, 3)` and `(1', 2', 3')`, and assume there are some incoming wires: `{1→a; 2→a; 3→b; 1'→a'; 2'→b'; 3'→b'}`.  In this case, merging `(1, 2, 3)` and `(1', 2', 3')` will lead to merging all four symbols `a`, `b`, `a'`, `b'`, which changes the configuration of the wires (see Figure @fig:merge-invalid).

It is implemented as a function `mergeNodes` with parameters `tgts_suffix :: [(Symbol, [(Symbol, Symbol)])]`{.hs} and `merger :: (Symbol, [Symbol]) -> Symbol`{.hs}, where `tgts_suffix` contains nodes to merge and the corresponding nondecomposable incoming edges, and `merger` is the function to merge symbols on all ancestor nodes.
All incoming morphisms of these objects, say `(s, [r1, r2, ...])`, will be merged into the morphism indicated by pair of symbol `(s, merger (s, [r1, r2, ...]))`.
The nondecomposable incoming edges of the nodes to merge will be paired up by function `zipSuffix` according to the keys.

# Summary
Above we discussed fundamental operations in categorical level, which can be classified as:

1.  _remove_: [removing a non-terminal morphism](#remove-a-non-terminal-morphism), [removing a terminal morphism](#remove-a-terminal-morphism).
2.  _add_: [adding a non-terminal morphism](#add-a-non-terminal-morphism), [adding a terminal morphism](#add-a-terminal-morphism) and [adding an initial morphism](#add-an-initial-morphism).
3.  _split_: [splitting a non-terminal morphism](#split-a-non-terminal-morphism) and [splitting a terminal morphism/category](#split-a-terminal-morphismcategory).
4.  _merge_: [merging non-terminal morphisms](#merge-non-terminal-morphisms), [merging terminal morphisms](#merge-terminal-morphisms) and [merging categories](#merge-categories).

These operations are fundamental because they directly manipulate morphisms, like we do with graphs.
Fundamental operations are not simple, as some operations require multiple steps to complete.  For example, to add a morphism, it is required to analyze the situation first then select required options, which are not arbitrary and may fail; user should understand the mechanism behind it.
Since initial and terminal morphisms are special, operations of them are more complicated and can be decomposed into multiple operations.  For example, removing an initial or terminal morphism can be decomposed into removing all related morphisms then splitting category, which make adding an initial or terminal morphism very complicated as a reverse process.  Splitting initial or terminal morphisms also can be decomposed into splitting all related morphisms then splitting on duplications.  A similar decomposition can be applied to merge initial or terminal morphisms, while should give isomorphisms between the objects to be merged.
Noting that adding/merging initial or terminal morphisms is much more complicated than removing/splitting initial or terminal morphisms, and the complexity comes from the huge information changes during these operations.

In different perspectives, the similarity between operations are different.  In categorical perspectives, operations on initial and terminal morphisms are very different from operations on non-initial non-terminal morphisms.  In programming perspectives, however, dealing with initial morphisms and non-terminal morphisms are almost the same, but not the same as dealing with terminal morphisms.
The difference lies in the way the BAC stores the information.  A node in BAC contains the information of the upper closure of an object, which constitutes a upper category.  This directional structure makes it lose the duality of categories.  Instead, it is more suitable for describing incidence structures, thus making the interpretation of geometric objects more intuitive.  These complementary strengths drive investigations into fundamental operations, and also provide a more stereoscopic approach to analyze BAC.

There are some functions in the library we didn't mention.  `removeNode` and `addParentNode` are generalizations of `removeLeafNode` and `addParentNodeOnRoot`, and such generalizations are natural in the programming perspectives.  `duplicateNDSymbol` and `duplicateNode` are similar to `splitNDSymbol` and `splitNode` in program.  `zipArrows` and `zipSuffixes` provide a way to validate upper and lower isomorphisms and traverse BACs in parallel.

There are some operations we didn't implement, such as isomorphism, section category.  Various operations worked on cell complexes or simplicial complexes, such as Cartesian product, join and connected sum, also can be generalized.  There are not necessary for building incidence structures, so will not be discussed in this series of articles.  In the next article, we will develop a computational geometry system to describe geometric objects consisting of curved facets in any dimension.
