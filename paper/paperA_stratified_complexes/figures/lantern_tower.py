import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from mpl_toolkits.mplot3d import proj3d
import os
cols = ['#d62728', '#1f77b4', '#2ca02c', '#ff7f0e', '#9467bd']
H0, H1, HU = 0.0, 2.0, 4.6          # heights: X, sheets of X~, cone point u
dz = 0.35                            # spacing of the 5 sheets
fig = plt.figure(figsize=(15, 7.5))

# ---------------- panel 1: the lantern L' = fibre at vw
ax = fig.add_subplot(1, 2, 1, projection='3d')
ang = 2*np.pi*np.arange(5)/5
mid = np.c_[0.9*np.cos(ang), 0.9*np.sin(ang), np.full(5, H1+2*dz)]
x0 = np.array([0, 0, H0]); u = np.array([0, 0, HU])
for j in range(5):
    ax.plot(*np.c_[x0, mid[j]], color=cols[j], lw=3)
    ax.plot(*np.c_[mid[j], u], color=cols[j], lw=3)
    ax.scatter(*mid[j], color=cols[j], s=90, depthshade=False)
ax.scatter(*x0, color='k', s=120, depthshade=False); ax.text(0.1, 0, H0-0.4, r'$x_0$  (stratum $T_k$)', fontsize=13)
ax.scatter(*u, color='k', s=120, depthshade=False); ax.text(0.1, 0, HU+0.2, r'$u$', fontsize=13)
# one loop highlighted
loop = np.c_[x0, mid[0], u, mid[2], x0]
ax.plot(*loop, color='k', lw=1.2, ls='--')
ax.set_xlim(-1.5, 1.5); ax.set_ylim(-1.5, 1.5); ax.set_zlim(-0.5, 5)
ax.set_axis_off(); ax.view_init(12, -70); ax.set_box_aspect(None, zoom=1.3)
# rib labels: placed in screen coordinates, beside each point and away from the axis
fig.canvas.draw()
def screen(p):
    x, y, _ = proj3d.proj_transform(*p, ax.get_proj())
    return np.array([x, y])
c = screen(np.array([0, 0, H1+2*dz]))
for j in range(5):
    q = screen(mid[j]); side = 1 if q[0] >= c[0] - 1e-3 else -1
    ax.annotate(rf'$\tilde x_{j+1}$', xy=q, xycoords='data', xytext=(side*12, 2), textcoords='offset points',
                ha='left' if side > 0 else 'right', va='bottom', color=cols[j], fontsize=13)
ax.annotate('one of the 4 loops (dashed)\n' r'$x_0\to\tilde x_1\to u\to\tilde x_3\to x_0$', xy=(0.5, 0.06),
            xycoords='axes fraction', ha='center', fontsize=12)
ax.set_title("Fibre at $vw$:  the lantern $L'$\n5 ribs between two poles,  $H_1=\\mathbf{Z}^4$", fontsize=14)

# ---------------- panel 2: the tower L = fibre at v
ax = fig.add_subplot(1, 2, 2, projection='3d')
R = 1.7
th = np.linspace(0, 2*np.pi, 300)
disk = [list(zip(R*np.cos(th), R*np.sin(th), np.full_like(th, H0)))]
ax.add_collection3d(Poly3DCollection(disk, alpha=0.18, facecolor='gray', edgecolor='gray'))
# middle: 5 translucent sheets (each a copy of all of X)
for j in range(5):
    z = H1 + j*dz
    sh = [list(zip(R*np.cos(th), R*np.sin(th), np.full_like(th, z)))]
    ax.add_collection3d(Poly3DCollection(sh, alpha=0.06, facecolor=cols[j], edgecolor=cols[j], lw=0.6))
ax.text(-R-0.6, 0.6, H1+4*dz+0.7, r'$\tilde X$: 5 sheets' '\n' '(glued crosswise)', fontsize=12)
# two loops through x0 = origin: t on the left, s on the right
r_l = 0.75
loops = {'t': (np.array([-r_l, 0.0]), (2, 3, 4, 0, 1), 0.0),      # sheet j -> perm[j]
         's': (np.array([ r_l, 0.0]), (0, 1, 3, 4, 2), np.pi)}
for name, (c, perm, start) in loops.items():
    ang = start + th                       # start at x0 = origin
    xy = c[:, None] + r_l*np.array([np.cos(ang), np.sin(ang)])
    ax.plot(xy[0], xy[1], H0, 'k', lw=3)
    for j in range(5):
        z = H1 + dz*(j + (perm[j]-j)*th/(2*np.pi))
        ax.plot(xy[0], xy[1], z, color=cols[j], lw=2.2)
    for a_ in np.linspace(0, 2*np.pi, 7)[1:-1]:
        q = c + r_l*np.array([np.cos(start+a_), np.sin(start+a_)])
        ax.plot([q[0]]*2, [q[1]]*2, [H0, H1+4*dz], color='gray', lw=0.4, alpha=0.5)
ax.text(-2*r_l-0.55, 0, H0-0.1, r'loop $t$', fontsize=13)
ax.text(2*r_l+0.2, -0.1, H0-0.1, r'loop $s$', fontsize=13)
ax.text(-R-1.6, -0.9, H0+0.6, r'$X$  (acyclic, $\pi_1$ of order 120)' '\n' r'stratum $T_k$', fontsize=12)
# cone to u (faint)
u = np.array([0, 0, HU])
for a_ in np.linspace(0, 2*np.pi, 13)[:-1]:
    ax.plot([R*np.cos(a_), 0], [R*np.sin(a_), 0], [H1+4*dz, HU], color='gray', lw=0.5, alpha=0.5)
ax.scatter(*u, color='k', s=120, depthshade=False); ax.text(0.1, 0, HU+0.2, r'$u$  (cone on $\tilde X$)', fontsize=13)
# lantern slice over x0
x0 = np.array([0, 0, H0])
ax.scatter(*x0, color='k', s=120, depthshade=False); ax.plot([0, 0], [0, -0.75], [H0, H0], color='k', lw=0.8); ax.text(-0.12, -1.1, H0-0.05, r'$x_0$', fontsize=14)
for j in range(5):
    p_ = np.array([0, 0, H1+j*dz])
    ax.plot(*np.c_[x0, p_], color='k', lw=1.8)
    ax.plot(*np.c_[p_, u], color=cols[j], lw=2.5)
    ax.scatter(*p_, color=cols[j], s=60, depthshade=False)
    ax.text(0.12, 0.1, H1+j*dz, f'{j+1}', color=cols[j], fontsize=11)
fig.text(0.56, 0.135, "around $t$: branch $i\\to i+2$  (5-cycle 1→3→5→2→4→1)\n"
          "around $s$: 3→4→5→3, branches 1, 2 stay  (3-cycle)\n"
          "the same 5 branches follow different routes around the two loops",
          fontsize=12)
ax.set_xlim(-1.8, 1.8); ax.set_ylim(-1.8, 1.8); ax.set_zlim(-0.3, 4.9)
ax.set_axis_off(); ax.view_init(16, -75); ax.set_box_aspect(None, zoom=1.4)
ax.set_title("Fibre at $v$:  the tower $L$ (schematic)\nthe lantern is the slice over $x_0$; above the loops $s,t$ the strands braid,\n"
             "so the lantern's loops are filled:  $H_1=0$,  $H_2=\\mathbf{Z}/3$,  $H_3=\\mathbf{Z}^4$", fontsize=13)
import sys
PAPER = 'paper' in sys.argv
if not PAPER: fig.text(0.5, 0.02, "Restriction $r_{vw,v}$ = inclusion of the lantern as the slice over $x_0$.   "
         "$\\mathcal{Q}$ cuts both at the bottom level:  $x_0\\to X$ is a homology isomorphism, the upper parts are contractible,\n"
         "but the braiding of the strands over the loops of $X$ (invisible to the homology of $X$) changes the homology of the whole.",
         ha='center', fontsize=12)
plt.subplots_adjust(left=0, right=1, top=0.88, bottom=0.2, wspace=0)
plt.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lantern_tower%s.png' % ('_paper' if PAPER else '')), dpi=150, bbox_inches='tight')
