import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
RED,BLUE,GREEN,ORANGE,GREY='#d62728','#1f77b4','#2ca02c','#ff7f0e','#888888'
fig=plt.figure(figsize=(18,7.2))
def setup(ax,lim,elev=22,azim=-60):
    ax.set_xlim(-lim,lim);ax.set_ylim(-lim,lim);ax.set_zlim(-lim,lim)
    ax.set_box_aspect((1,1,1));ax.set_axis_off();ax.view_init(elev,azim)
# ---------- panel 1: configuration
ax=fig.add_subplot(131,projection='3d');setup(ax,0.85)
u_,v_=np.linspace(0,2*np.pi,60),np.linspace(0,np.pi,30)
X=np.outer(np.cos(u_),np.sin(v_));Y=np.outer(np.sin(u_),np.sin(v_));Z=np.outer(np.ones_like(u_),np.cos(v_))
ax.plot_surface(X,Y,Z,color=GREY,alpha=0.07,linewidth=0)
ax.plot_wireframe(X,Y,Z,color=GREY,alpha=0.12,rstride=6,cstride=5,linewidth=0.5)
t=np.linspace(0,np.pi,60)
half=[(np.cos(s),0,np.sin(s)) for s in t]   # half-disk in xz-plane, z>=0
ax.add_collection3d(Poly3DCollection([half],facecolor=GREEN,alpha=0.28,edgecolor='none'))
ax.plot(np.cos(t),0*t,np.sin(t),color=GREEN,lw=1.5,alpha=0.6)
ax.plot([-1,-0.4],[0,0],[0,0],color=BLUE,lw=5);ax.plot([0.4,1],[0,0],[0,0],color=BLUE,lw=5)
ax.plot([-0.4,0.4],[0,0],[0,0],color=RED,lw=6)
ax.scatter([-0.4,0.4],[0,0],[0,0],color=RED,s=120,depthshade=False,edgecolor='k',zorder=10)
ax.text(-0.45,0,-0.17,'u',fontsize=15,color=RED);ax.text(0.38,0,-0.17,'v',fontsize=15,color=RED)
ax.text(-0.05,0,-0.17,'e',fontsize=15,color=RED)
ax.text(0.62,0,-0.18,'ray',fontsize=13,color=BLUE);ax.text(-0.85,0,-0.18,'ray',fontsize=13,color=BLUE)
ax.text(-0.1,0,0.55,'W',fontsize=17,color=GREEN,weight='bold')
ax.text(0.5,0.6,-0.7,"T' = rest of ball",fontsize=12,color='#555')
ax.set_title("Half-disk W bounded by the chord L\nS = segment e (red), rays of L (blue)",fontsize=13)
# ---------- panel 2: rays in T'
ax=fig.add_subplot(132,projection='3d');setup(ax,1.0,elev=18,azim=-70)
tri=[(-0.6,0,0),(0.6,0,0),(0,0,1.0)]
ax.add_collection3d(Poly3DCollection([tri],facecolor=GREEN,alpha=0.35,edgecolor=GREEN,linewidth=1.5))
ax.plot([-0.6,0.6],[0,0],[0,0],color=BLUE,lw=7)
ax.scatter([-0.6,0.6],[0,0],[0,0],color=BLUE,s=110,depthshade=False,edgecolor='k')
ax.text(-0.15,0,-0.22,"ray edge r  ∈ T'",fontsize=13,color=BLUE)
ax.text(-0.15,0,0.35,"triangle t ∈ W",fontsize=13,color=GREEN)
fig.text(0.38,0.06,"r is a face of t, so  T' ∩ cl(W) ≠ ∅,\nbut T' ⊄ cl(W): frontier condition fails",fontsize=12)
ax.set_title("Option 1: rays in T'\n(as written in the old example)",fontsize=13)
# ---------- panel 3: rays in W, free edge
ax=fig.add_subplot(133,projection='3d');setup(ax,0.8,elev=12,azim=-62)
sheet=[(-0.9,0,0),(0.9,0,0),(0.9,0,0.95),(-0.9,0,0.95)]
ax.add_collection3d(Poly3DCollection([sheet],facecolor=GREEN,alpha=0.25,edgecolor='none'))
ax.plot([-0.9,0.9],[0,0],[0,0],color=BLUE,lw=7)
th=np.linspace(0,2*np.pi,200); R=0.45
# link circle of the ray edge, in the plane x=-0.45 (perpendicular to the ray)
x0=-0.45
arc=(th>np.pi/2+0.12)|(th<np.pi/2-0.12)
yy,zz=R*np.cos(th),R*np.sin(th)
for seg in np.split(np.arange(200),np.where(np.diff(arc.astype(int))!=0)[0]+1):
    if arc[seg[0]]: ax.plot(x0+0*seg,yy[seg],zz[seg],color=ORANGE,lw=4)
ax.scatter([x0],[0],[R],color=GREEN,s=120,depthshade=False,edgecolor='k')
ax.text(x0-0.05,0.0,R+0.1,'W',color=GREEN,fontsize=12)
fig.text(0.70,0.10,"at the ray edge: link = circle,\nF(T') = circle − one point = ONE arc",color=ORANGE,fontsize=12)
# link of a triangle of W: two points, one on each side
x1=0.45; zt=0.45
ax.plot([x1,x1],[-0.35,0.35],[zt,zt],color='k',lw=1.2,ls='--')
ax.scatter([x1,x1],[-0.35,0.35],[zt,zt],color=ORANGE,s=140,depthshade=False,edgecolor='k')
fig.text(0.70,0.80,"at a triangle of W: link = 2 points,\nF(T') = TWO points (front / back of W)",color=ORANGE,fontsize=12)
fig.text(0.70,0.02,"2 components → 1: the two sides of W join around\nits free edge, so W fails (branch) transport",fontsize=12)
ax.set_title("Option 2: rays in W\n(the ray is a free edge of the membrane)",fontsize=13)
plt.subplots_adjust(left=0,right=1,top=0.88,bottom=0.12,wspace=0)
plt.savefig('/mnt/project-files/paper_archive/paperA_stratified_complexes/figures/unused/segment_in_ball.png',dpi=130)
