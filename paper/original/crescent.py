import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Circle

# Number of cyclically indexed vertices; change this as needed.
n = 12
assert n >= 3

# Vertex i lies on the large circle when i is even,
# and on the small circle when i is odd.
angles = -np.pi / 2 + 2 * np.pi * np.arange(n) / n
vertices = []
for i, theta in enumerate(angles):
    radius = 2 if i % 2 == 1 else 1
    center_y = 0 if i % 2 == 1 else -1
    vertices.append((radius * np.cos(theta), center_y + radius * np.sin(theta)))
vertices = np.asarray(vertices)

fig, ax = plt.subplots(figsize=(8, 8))

# Draw the 2-simplices {i, i+1, i+2}, with indices taken modulo n.
# The requested range is i = 0,...,n-2.
for i in range(n - 1):
    ids = [i % n, (i + 1) % n, (i + 2) % n]
    tri = Polygon(vertices[ids], closed=True, facecolor="C0",
                  edgecolor="C0", alpha=0.16, linewidth=1.0)
    ax.add_patch(tri)

# Draw the one-dimensional edges appearing in those triangles.
edges = set()
for i in range(n - 1):
    a, b, c = i % n, (i + 1) % n, (i + 2) % n
    edges.update({tuple(sorted((a, b))), tuple(sorted((b, c))), tuple(sorted((a, c)))})
for a, b in sorted(edges):
    ax.plot(vertices[[a, b], 0], vertices[[a, b], 1],
            color="C0", linewidth=1.35, zorder=3)

# Draw and label vertices.
ax.scatter(vertices[:, 0], vertices[:, 1], s=34, color="black", zorder=4)
for i, (x, y) in enumerate(vertices):
    # Offset labels slightly away from the origin of each point.
    vec = np.array([x, y + 0.45])
    norm = np.linalg.norm(vec)
    offset = 0.12 * vec / norm if norm else np.array([0.08, 0])
    ax.text(x + offset[0], y + offset[1], str(i),
            ha="center", va="center", fontsize=10, zorder=5)

ax.set_aspect("equal", adjustable="box")
ax.set_xlim(-2.35, 2.35)
ax.set_ylim(-2.35, 2.35)
ax.set_xlabel("$x$")
ax.set_ylabel("$y$")
ax.set_title(
    rf"Cyclic crescent triangulation ($n={n}$)" "\n"
    r"$K_2=\{\{i,i+1,i+2\}:0\leq i\leq n-2\}$, indices mod $n$"
)
ax.grid(True, linewidth=0.4, alpha=0.25)
fig.tight_layout()

plt.show()
