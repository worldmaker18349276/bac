import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
fig = plt.figure(figsize=(13, 5.2))
cols = ['#d62728', '#1f77b4', '#2ca02c', '#ff7f0e', '#9467bd']
# panel 1: five sheets over a loop, rotated by one step after a full turn
ax = fig.add_subplot(1, 2, 1, projection='3d')
th = np.linspace(0, 2*np.pi, 400)
ax.plot(np.cos(th), np.sin(th), 0*th, 'k', lw=3)
ax.text(1.15, 0, 0, r'loop $t$ in the lower fibre $A$', fontsize=10)
for j in range(5):
    z = j + th/(2*np.pi)          # sheet j climbs to sheet j+1 after one turn
    z = np.where(z >= 5, z-5, z)
    pts = np.c_[np.cos(th), np.sin(th), 1+0.45*z]
    brk = np.where(np.abs(np.diff(pts[:, 2])) > 1)[0]
    for seg in np.split(np.arange(len(th)), brk+1):
        ax.plot(*pts[seg].T, color=cols[j], lw=2)
    ax.scatter([1], [0], [1+0.45*j], color=cols[j], s=60, depthshade=False)
    ax.text(1.08, 0, 1+0.45*j, f'branch {j+1}', color=cols[j], fontsize=9)
ax.set_axis_off(); ax.view_init(18, -60)
ax.set_title('Upper fibre (5 branches) carried around a loop:\ncomes back shifted by one, like a 5-fold Möbius band', fontsize=11)
# panel 2: the bookkeeping that detects it
ax2 = fig.add_subplot(1, 2, 2); ax2.axis('off')
txt = (
"How the counterexample is built\n\n"
"Lower fibre  A = X : a 2-complex with\n"
"   generators s, t (loops) and relations s³ = t⁵ = (st)²\n"
"   H_*(X) = H_*(point)   (homology sees nothing)\n"
"   π₁(X) = binary icosahedral group (120 elements)\n\n"
"Upper fibre over each simplex of X: 5 branches.\n"
"Walking around s permutes them by a 3-cycle,\n"
"around t by a 5-cycle  (the relations still hold in A₅).\n\n"
"Point  x₀  →  X : homology isomorphism, so along R\n"
"the T_k-transport passes the homology test,\n"
"but the twist above X is lost at x₀ (no loops there).\n\n"
"Detection (combinatorial, branch level):\n"
"   follow each branch along the edges of A,\n"
"   using the restriction maps; if some closed edge-path\n"
"   returns a branch to a different branch → twist.\n"
"   Here: the loop t sends branch i to branch i+1.")
ax2.text(0, 1, txt, va='top', family='DejaVu Sans', fontsize=10.5)
plt.tight_layout()
plt.savefig('/mnt/project-files/paper_archive/paperA_stratified_complexes/figures/unused/monodromy.png', dpi=130)
