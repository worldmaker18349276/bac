# Abstract Incidence Structure

This is a study about polytope and acyclic category.

It contains some paper (see `./paper1.md`, `./paper1_5.md`, `./paper2.md`, `./paper2_5.md`, `./paper3.md`).
The first paper is published on [arXiv:2303.04306](https://arxiv.org/abs/2303.04306).
The second paper is published on [arXiv:2307.00357](https://arxiv.org/abs/2307.00357).
The proof-of-concept implementation of BAC is placed at [worldmaker18349276/bac](https://github.com/worldmaker18349276/bac).
It is recommended to first understand some abstract polytope theory; I learned all from Wiki (https://en.wikipedia.org/wiki/Abstract_polytope).
If you don't know the category theory, it's fine, I don't know too; you only need to know the definition of category and functor to understand this work.

I'm not a mathematician, nor familiar with algebraic geometry, so don't know if there is already similar work.
I read some books on algebraic geometric roughly, but they related algebraic geometry and acyclic category in a different way.
I have asked chatGPT, and he/she seems to know some related things: https://gist.github.com/worldmaker18349276/7febdec1ce101baded81433a433eac04, but I can't find any reference for this.

Before doing this research, I worked on the development of an emulator for single-core twisty puzzles, called [twisty sphere](https://github.com/worldmaker18349276/twisty-sphere).
It has to do with the 2-D spherical geometry, and the experience become the motivation to generalize it to any dimension.
My motivation also came from my frustration with the lack of topological robustness of most geometry libraries.
There are some works that also concern topological robustness:
- ManifoldCAD: https://github.com/elalish/manifold
- Interactive And Robust Mesh Booleans: https://github.com/gcherchi/InteractiveAndRobustMeshBooleans
