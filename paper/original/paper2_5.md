---
title: Extended Operations
author: Yu-Wei Huang\thanks{l28071504@gs.ncku.edu.tw}
date: \today
documentclass: article
header-includes: |
    \usepackage{fullpage}
...

# Another Introduction for BAC

## Scott Encoding and Recursive Scheme
The heart of algebraic data types is pattern matching.  For example, a product type
```haskell
data Tuple a b = Tuple a b
```
can be destructed by pattern matching
```haskell
case tuple of
  Tuple a b -> ... -- some operations on a and b
```
This structure can be captured as a function
```haskell
match_tuple :: Tuple a b -> (a -> b -> r) -> r
match_tuple t f = case t of
  Tuple a b = f a b
```
And sum type, such as
```haskell
data Either a b = Left a | Right b
```
can be destructed by pattern matching with two arms
```haskell
case either of
  Left a -> ... -- some operations on a
  Right b -> ... -- some operations on b
```
Such structure can also be captured as a function
```haskell
match_either :: Either a b -> (a -> r) -> (b -> r) -> r
match_either either f g = case either of
  Left a -> f a
  Right b -> g b
```
where `a -> r`{.hs} and `b -> r`{.hs} are two arms of match expression.

There are some intresting data type:
match function for unit type has one arm, which is a value since there is no input
```haskell
data Unit = Unit
match_unit :: Unit -> r -> r
match_unit unit r = case unit of
  Unit -> r
```
match function for identity type is just a continuation
```haskell
data Identity a = Identity a
match_identity :: Identity a -> (a -> r) -> r
match_identity identity f = case identity of
  Identity a -> f a
```
match function for void type has no arm
```haskell
data Void
match_void :: Void -> r
match_void void = undefined
```
The match functions exhibit the same property as the data types.
Such representation are called Scott encoding.

Recursive type can also be written in a simular but recursive form, in which the corresponding function is folding.
Consider a list type
```haskell
data List a = Nil | Cons a (List a)
```
Its structure can be captured by the folding function
```haskell
fold_list :: List a -> r -> (a -> r -> r) -> r
fold_list list r f = case list of
  Nil -> r
  Cons h t -> f h (fold_list t r f)
```
Another example, a binary tree
```haskell
data BinTree a = Leaf | Node (BinTree a) a (BinTree a)
```
has folding function
```haskell
fold_bintree :: BinTree a -> r -> (r -> a -> r -> r) -> r
fold_bintree bintree r f = case bintree of
  Leaf a -> r
  Node a v b -> f (fold_bintree a r f) v (fold_bintree b r f)
```

## Unordered Data Type
Anther way to capture the structure of list is by constrainted function
```haskell
fold_list_monoid :: Monoid m => List a -> (a -> m) -> m
fold_list_monoid list f = case list of
  Nil -> mempty
  Cons h t -> f h <> fold_list_monoid t f
```
Where monoid is defined as
```haskell
class Monoid m where
  mempty :: m
  (<>) :: m -> m -> m
```
which obey the laws
```haskell
mempty <> m = m <> mempty = m  -- identity
(a <> b) <> c = a <> (b <> c)  -- associative
```
The associative and identity constraints **flatten** the structure of list.
In this sense, one can encode multiset as folding function
```haskell
data MultiSet a = MultiSet (List a)
fold_multiset_monoid :: (CommutativeMonoid m)
  => MultiSet a -> (a -> m) -> m
fold_multiset_monoid multiset f = case multiset of
  MultiSet list -> fold_list_monoid list f
```
where
```haskell
class Monoid m => CommutativeMonoid m where
```
with additional law
```haskell
a <> b = b <> a
```
The commutative constraint prevent from leaking of implementation detail, which capture the orderless property of multiset.
Similarly, one can encode set via commutative idempotent monoid
```haskell
data Set a = Set (List a)
fold_set_monoid :: (CommutativeIdempotentMonoid m)
  => Set a -> (a -> m) -> m
fold_multiset_monoid set f = case set of
  Set list -> fold_list_monoid list f
```
where
```haskell
class CommutativeMonoid m => CommutativeIdempotentMonoid m where
```
with additional law
```haskell
a <> a = a
```

Using multiset, data type for directed multigraphs can be constructed.
Directed multigraphs can be expressed as a set of nodes and a set of edges (encoded as a tuple of source and target).
```haskell
data Graph a = Graph (Map Index a) (MultiSet (Index, Index))
```
Its folding function is
```haskell
fold_graph :: Graph a -> (a -> a -> m) -> (MultiSet m -> r) -> r
fold_graph graph f g = case graph of
  Graph nodes edges -> g (fmap (\(i, j) -> f (nodes ! i) (node ! j)) edges)
```
In this approach, user cannot know the order of nodes and edges.
However this is wrong, since user cannot determine the identity of nodes, which can be fixed by including indices
```haskell
fold_graph :: Graph a -> ((Index, a) -> (Index, a) -> m) -> (MultiSet m -> r) -> r
fold_graph graph f g = case graph of
  Graph nodes edges -> g (fmap (\(i, j) -> f (i, nodes ! i) (j, node ! j)) edges)
```
This is also wrong, since `Index`{.hs} contains implementation detail, user should not be able to access it.
One can hide the implementation detail by parameterization
```haskell
data GraphI a i = GraphI (Map i a) (MultiSet (i, i))
data Graph a = Graph (exists i. Eq i => GraphI a i)
```
Now folding function becomes
```haskell
fold_graph ::
  Graph a
  -> (forall i. Eq i => (i, a) -> (i, a) -> m i)
  -> (forall i. Eq i => MultiSet (m i) -> r)
  -> r
fold_graph graph f g = case graph of
  Graph graphi -> case graphi of
    GraphI nodes edges -> g (fmap (\(i, j) -> f (i, nodes ! i) (j, node ! j)) edges)
```

## BAC
This approach turn a directed multigraph into a rank-2 directed multigraph by subdivision, so that the structure become shallow.  There should be a more natural way to fold directed multigraph, such that directions of edges equal to values' dependency, at leat for acylic one.
First we consider a rooted tree
```haskell
data Tree a = Tree a (MultiSet (Tree a))
```
Its folding function is easy
```haskell
fold_tree :: Tree a -> (a -> MultiSet r -> r) -> r
fold_tree tree f = case tree of
  Tree a children -> f a (fmap (`fold_tree` f) children)
```
Now consider a (rooted) directed acyclic multigraph (DAG), which is just a tree with shared node.
Similar to above, we can use `Index`{.hs} to identify nodes
```haskell
data DAG a = DAG (exists i. Eq i => Tree (i, a))
```
There are some constraints should be added:
First, the identity of each cell `Tree (i, a)`{.hs} is determined by the root index, that is, if two cells have the same index, they are the same tree.
Second, the root index of a tree is unique to its descendants, which means it is acyclic.
The folding function is written as
```haskell
fold_dag ::
  DAG a
  -> (forall i. Eq i => (i, a) -> MultiSet (m i) -> m i)
  -> (forall i. Eq i => m i -> r)
  -> r
```
Unlike `Tree a`, whose structure is simple enough so that can be captured by finite arms of folding function.  In this case, the indices are needed because they carry additional information of sharing.
Consider a function to count all nodes
```haskell
count_dag :: DAG a -> Int
count_dag dag = fold_dag dag union count
  where
  union :: Eq i => (i, a) -> MultiSet (Set i) -> Set i
  union (i, _) multiset = fold_multiset_monoid multiset id <> singleton_set i
  count :: Set i -> Int
  count set = fold_set_monoid set (\_ -> 1)
```
which is just a union of index sets of children on each node.  There is no more information can be extracted from index sets due to parametricity.  So folding function can be seen as some kinds of union operation, and DAG can be seen as an inclusion relation between index sets.
A tree is just a DAG whose index sets of children are disjoint.

Extend to BAC, its folding function further maps indices before union
```haskell
data BACI a i = BACI i a (Set (exists j. Eq j => (j -> i, BACI a j)))
data BAC a = BAC (exists i. Eq i => BACI a i)
fold_bac ::
  Functor m
  => BAC a
  -> (forall i. Eq i => (i, a) -> MultiSet (m i) -> m i)
  -> (forall i. Eq i => m i -> r)
  -> r
```
where `Functor m`{.hs} allows us to substitute indices, which manifest composition of morphisms.  It use `Set`{.hs} instead of `MultiSet`{.hs} due to a stricter rule for the root node.  The existance quantifier in `BACI a i`{.hs} ensures that the function `j -> i`{.hs} will apply to the child nodes while folding.
Since only equality of index is accessible, only the kernels of those functions are meaningful, which encode the structure of BAC.  There are also some constraints on this function, which has been discussed in the main article.
When those functions are all injective, the structure is equivalent to a DAG.

Remove all type-safe trict, it becomes
```haskell
data BAC a = BAC Index a [(Map Index Index, BAC a)]
```
With some simplification, it will lead to the type we define in the main article.


# Extended Operations
In the previous section, operations on proper morphisms (morphisms neither initial nor terminal) were defined to change only a small part of the data structure, while the operations on initial or terminal morphisms did not, but were defined as an extension that handle initial and terminal morphisms in a similar way.
Operations on proper morphisms plus empty, singleton and merging/splitting categories form a complete set of operations to build up a BAC.  While it is sufficient to use only these operations, it is especially inconvenient when dealing with initial and final morphisms.  In fact, some minimization makes the operation too constrained and some preparation processes can be automatically done.  Without minimizing the change of the data structure, there are some fundamental operations which can also be extended without ambiguity.

## Upper/Lower Isomorphism
Two initial morphisms can be merged if there is an **upper isomorphism**, but in the function `mergeSymbols` target nodes should be exactly the same.  There should be a way to fill in this gap.
If target nodes are not the exactly same but identical up to rewiring, they can be directly unified by just merging their edge lists.  If they are identical up to rewiring and relabeling, user should find the correspondence between their symbols.  They should have the identical descendant nodes as the precondition, which is implied by another requirement of merging initial morphisms: the dictionaries of initial morphisms to merge (after relabeling) should be the same except the base one.

Finding the upper isomorphism is equivalent to the problem: relabel the target nodes to make the set of the dictionaries of the morphisms from those descendant nodes to the target nodes be the same, and also make the dictionaries of initial morphisms from the target nodes to the root node be the same except the base one.
Focus on the first requirement, we have a set of the dictionaries for each target node, and we want to relabel the value of the dictionaries, so that those sets of dictionaries become the same.  Note that we don't care about the order of the dictionaries.  Alternatively, we can find a canonical order of those dictionaries, then the relabeling can be built based on it.  Only the dictionaries of nondecomposable morphisms need to be considered, since others can be derived by joining to morphisms of the descendant nodes.  Since descendant nodes are the same, dictionaries should have the same keys if they come from the same descendant node, and such precondition can be fulfilled by the second requirement, that means the key of dictionaries can be dropped.
Now the problem can be further simplified to: for each target node we have a set of symbol lists (which is given by the list of values of the dictionary of a nondecomposable morphism started from this target node), and we want to order these symbol lists, so that after relabeling they will become the same.
Now focus on the second requirement: there is a mapping from the symbol list of each target node, the relabeling of symbols should also make such mapping become the same.  Such mapping can identify descendant nodes of target nodes, such that the precondition can be fulfilled.

Such problem can be rephrased as isomorphism of graded eqlist sets.
Eqlist is a sequence of elements with equivalence relation but not order relation, and an eqlist set is a unordered non-repeated collection of eqlists, that is, an eqlist set is just a set of sequences, like $\{ \langle a, b, c \rangle, \langle d, e \rangle, \dotsm \}$.  In program, generic libraries cannot be used with this structure because unordered collection can only contain elements that have an order relationship.  Define an eqlist set in Haskell: `newtype EqlistSet a = EqlistSet [[a]]`{.hs}, there are multiple expressions represent the same eqlist set, such as `EqlistSet [[1,2,2], [2,3,3], [2,4,4]]`{.hs} and `EqlistSet [[1,2,2], [2,4,4], [2,3,3]]`{.hs}.
An isomorphism between eqlist sets is a bijective map of element to make them the same, which can be easily determined via canonicalization.  Canonicalization of an eqlist set is a way to "sort" it, which is not unique: there is no way to figure out which expression is better in the example above without the order of the elements.  The ambiguity of canonicalization shows the symmetry of the eqlist set.  The equivalence of eqlist set can be checked by comparison with all possible canonicalized expressions: two eqlist sets are the same iff there is one equivalent canonicalized expression; which is better than check all possible permutations.
Now given a grade for elements, which is an order relation coarser than equivalence relation, that is, inequivalent elements may or may not have the same grade, but equivalent elements must have the same grade.  Under this structure, the isomorphism should respect to the grade of elements, which can be determined by further constraint on the canonicalization via the gradation.

The problem of finding the upper isomorphism can be rephrased to the problem of finding isomorphism of graded eqlist sets: the symbols of the target node are treated as the elements, the dictionary of each nondecomposable outgoing edge form an eqlist, and the grade of an element is given by the dictionary of the initial morphism.
To merge two target nodes which are not the same but upper isomorphic, one should canonicalize the symbol lists of target nodes first.  Such process is implemented as `canonicalizeArrow`, which will find all possible canonical order of nondecomposable outgoing edges, and the dictionary to relabel target node can be obtained by `makeCanonicalizedMapping`.  After canonicalization, two nodes can be checked if they can be unified via `unifyKey`, and can be unified by `relabel` and `unifyNodes`, which make two symbols reference the same merged node, and now they can be merged by `mergeSymbolsOnRoot`.

The same applies to lower isomorphism.
Two terminal morphisms can be merged if there is an **lower isomorphism**.  In the function `mergeNodes`, to merge target nodes, an order of nondecomposable incoming edges of target nodes should be given, which is related to the lower isomorphism between them.  To use eqlist set algorithm, reversed dictionaries of incoming edges should be computed, which is a map from 2-chains of the initial morphism of source of an incoming edge to 2-chains of the initial morphism of target node.  The canonical order of nondecomposable incoming edges can be found by `canonicalizeSuffixND`, and can be check if they can be zipped via `zipKey`.  To zip nodes with some specific canonical order, use `zipSuffixes`.

## Merge Morphisms Aggressively
In the subsections [Merge Morphisms](#merge-morphisms) and [Merge Objects](#merge-objects), we discussed how to merge morphisms. but the requirements are too strict; some can be automatically processed.  In categorical perspective, the requirements to merge two morphisms $\phi : S \to F$ and $\phi' : S' \to F'$ are:

1.  Their source objects should be the same: $S = S'$.
2.  Their target objects should be the same: $F = F'$.
3.  If there is a morphism $\psi : P \to S$, the equivalence relation $\phi \circ \psi = \phi' \circ \psi$ should already exist.
4.  If there is a morphism $\psi : F \to V$, the equivalence relation $\psi \circ \phi = \psi \circ \phi'$ should already exist.

The third (fourth) requirement can be fulfilled by further merging morphisms $\phi \circ \psi$ and $\phi' \circ \psi$ ($\psi \circ \phi$ and $\psi \circ \phi'$).  This process can be done recursively until merging initial (terminal) morphisms, and they are already the same in this case.
Moreover, if initial morphisms are different, they can still be merged in a special way, as we discussed in subsections [Merge Morphisms](#merge-morphisms) ([Merge Objects](#merge-objects)).  In this approach, the first and the second requirements can be loosen.  Finally, the requirements becomes:

1.  There is an isomorphism between the upper categories of their target objects, say $\eta : \mathcal{F} \operatorname{\uparrow} F \to \mathcal{F} \operatorname{\uparrow} F'$, such that their downward functors are equivalent up to such isomorphism: $F^\downarrow = F'^\downarrow \circ \eta$.
2.  There is an isomorphism between the upper categories of their target objects, say $\eta : \mathcal{F} \operatorname{\uparrow} F \to \mathcal{F} \operatorname{\uparrow} F'$, such that their downward functors are equivalent up to such isomorphism: $F^\downarrow = F'^\downarrow \circ \eta$.

![expand merging symbols](./pictures/2/merge-aggressively.png){#fig:merge-aggressively width=30%}

in program, merging terminal morphisms are very different from others, so we don't loosen the second requirement.
this process try to merge two points, and the other symbols will be merged if necessary. the base wires connected to these points should end with the same node. if their dictionaries map one symbol to two different symbols, those symbols will also be merged. similary, if the incoming edge of this node maps the symbols to be merged to two different symbols, merge those symbols will also be merged (see Figure @fig:merge-aggressively).
the induced merging lists can be computed by function `expandMergingSymbols`.

it is implemented as a function `mergeMorphismsAggressively` with arguments `src :: Symbol` and `tgts :: [[Symbol]]`. `src` is the symbols of the source node, `tgts` is a collection of merging lists.

## Add an Object
in categorical perspective, it break down a morphism, say $\phi : P \to Q$, into two morphisms $\phi_Q$ and $\phi_P$ such that $\phi = \phi_Q \circ \phi_P$. where $\phi_P : P \to M$, $\phi_Q : M \to Q$ and $M$ are added morphisms and object. one should define the composition rules for added morphisms, the most natural way is: for any morphism $\xi : Q \to G$, add a morphism $\xi' = \phi_Q \circ \xi$, and for any morphism $\zeta : F \to P$, add a morphism $\zeta' = \zeta \circ \phi_P$.
for any pair of $\xi$ and $\zeta$, together with $\phi$, $\phi_P$, $\phi_Q$ and the induced morphisms $\xi'$ and $\zeta'$, a commutative diagram is built. that is, these rules should also be added into the multiplication table: $\phi_P \circ \xi' = \phi \circ \xi$, $\zeta' \circ \phi_Q = \zeta \circ \phi$, $\zeta' \circ \xi' = \zeta \circ \phi \circ \xi$.
this construction seems to be unrestricted, so why these rules? there are indeed other options: in some cases, one can define $\phi_P \circ \xi_1 = \phi_P \circ \xi_2$ for two morphisms $\xi_1, \xi_2 : Q \to G$. but this setup endows additional structures. to construct such additional structures, one can further [merge some morphisms](#merge-morphisms) after following our approach. so we say this construction is the natural way to insert object.

![interpolate a node](./pictures/2/insert-node.png){#fig:insert-node width=50% }

in program, it is a process that interpolate an node on an arrow (see left one of Figure @fig:insert-node). the inserted node has only one edge, and its dictionary is one-to-one. a corresponding symbol should be added to the source node of the interpolated arrow. as a consequence, symbols should also be added to the this node's ancestors so that the added node can be referenced by them. these added symbols should be connected so that they behave like the base wires of the source node (see right one of Figure @fig:insert-node).
these rules are required because it is natural: in the left one of Figure @fig:insert-node, the third and fourth dots in the middle pole can be replaced with one dot. in the top-right one, the third and fourth dots in the middle pole can be replaced with one dot in some cases. but these constructions endow additional structures, which can be done later by [merging symbols](#merge-morphisms).

it is implemented as a function `insertMorphism` with arguments `(src, tgt) :: (Symbol, Maybe Symbol)` and `(num1, num2) :: (Integer, Integer)` and `(eval1, nval, eval2) :: (e, n, e)`. `src`, `tgt` indicate the morphism to interpolate (it indicats a terminal morphism if `tgt == Nothing`), and `num1`, `num2` are used to create new symbols.

## Remove an Object
there is a similar to "remove" but more useful method by releasing the constraints of node types, called **"trim"**. in this method, the incoming edges and outgoing edges of removed node should be reconnected. in the geometrical perspective, as the same as "remove", if a line segment is trimmed, the end points of this segment will not be removed together. if this line segment is covered by another surface, the relation between this surface and those end points should remain the same. notice that if one trims the intersected line of two surfaces, the incidence relation between those two surfaces will be lost. in some cases, trimming a geometric object is nonsense in the geometrical perspective. for example, trimming a facet of a cube leads to ill definitions of its volume.

in categorical perspective, it is just remove an object and all related morphisms. you cannot trim the initial object and the terminal object.
in program, this process corresponds to trimming a node specified by a symbol. as the same as "remove", all wires that connect to this point should be removed, so all passing points will also be removed. the outgoing edges and incoming edges of this node should be reconnected. it is implemented as a function `trimObject` with an argument `tgt :: Symbol`, indicating the symbol to trim. base symbol or out of range is invalid.

"trim" can be further decomposed to removing all terminal morphisms of the section of the initial morphism of given object, or removing all initial morphisms of the section of the terminal morphism of given object.

## Braider
in program, manually constructing a known bounded acyclic category is dangerous, because certain laws of this data structure cannot be type-checked. but the operations we introduce often require a lot of validation (especially checking whether they are the same node), which make building known shapes tedious and inefficient.
a similar problem arises in directed acyclic graphs. building a graph without dangling pointer and loop reference is hard. with scoped type variables, it can be conquered by monads.
using `Builder`, directed acyclic graphs can be safely constructed. for example,
```haskell
example :: DAG
example = build $ do
  a <- node []
  b <- node [a]
  c <- node [a, b]
  node [b, c]
```
a directed acyclic graph manifests the structure of loopless references, which is very suitable for do-notation. bounded acyclic categories, as a generalization of directed acyclic graphs, should also be benefited from it. for bounded acyclic categories, not all invalid states are ruled out by type checking, so `MaybeT` is required.
to build a node of a bounded acyclic category, not only the edges of the node, but also the dictionaries of the edges must be given. to simplify the process, it is separated as two processes: construct a node with given child nodes without additional structures, which means all edges have one-to-one dictionaries. then merge some symbols of this node to endow additional structures.
it is implemented as a function `knot`, where the collection of merging symbols is given as the third argument. the symbol to be merged should be referenced by a path, which is a list of indices of edges. the symbols to be merged should reference to the same node, which is checked by pointer equality. not all merging lists should be provided, some of them will be derived using `expandMergingSymbols`.
for example, cones (Figure @fig:upper-categories) and torus (Figure @fig:torus) can be constructed as
```haskell
cone :: BAC
cone = fromJust $ braid $ do
  y <- knot []
  b <- knot []
  p <- knot [y]
  c <- knot [y, b]
  v <- knot [c, c]
    // [Path [0,0], Path [1,0]]
    // [Path [0,1], Path [1,1]]
  knot [p, v]
    // [Path [1,0], Path [1,1]]
    // [Path [0,0], Path [1,0,0]]

torus :: BAC
torus = fromJust $ braid $ do
  t <- knot []
  c <- knot [t, t]
  c' <- knot [t, t]
  p <- knot [c, c', c, c']
    // [Path [0,1], Path [1,0]]
    // [Path [1,1], Path [2,1]]
    // [Path [2,0], Path [3,1]]
    // [Path [3,0], Path [0,0]]
  knot [p]
    // [Path [0,0], Path [0,2]]
    // [Path [0,1], Path [0,3]]
```

<!-- TODO: section category, isomorphism between BACs, cartesian product of BACs, join of BACs -->

<!--
TODO:
# Geometrical Calculations
above we built a lawful data structure for the abstract incidence structure. to use it in practice, it should carry geometrical information. we need a system to determine the relations between geometric objects, then store them into this data structure. ... -->

