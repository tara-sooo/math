"""Three geometrically unhit tip bases do not make tests of order <=2 sufficient.
Run alongside the fixed R37 checker check_triangle_square_two_point_hall_control.py.
All signs/ranges here are checked exactly in Q[3**(1/4)] by that file."""
import check_triangle_square_two_point_hall_control as b
rt=b.rat
b.Y=((b.O,rt(47,50)),(rt(2,25),rt(1,36)),(rt(19,20),rt(1,75)))
b.U=(b.U[0],b.rc(1,3,1),b.rc(-13,23,-1))
b.Fwd=tuple((M,b.vp(y,b.vn(b.mv(M,v)))) for M,y,v in zip(b.U,b.Y,b.V))
b.Back=tuple(b.inverse(g) for g in b.Fwd)
h=b.h
# Inward bisector normals are opposite the unique remote true facet.
dirs=((b.Z,b.neg(b.O)),(b.mul(rt(1,2),b.sqrt3),rt(1,2)),(b.neg(b.mul(rt(1,2),b.sqrt3)),rt(1,2)))
def maxheight():
 for i,M in enumerate(b.U):
    n=b.mv(M,dirs[i])
    for p in b.SQ:
       depth=b.dot(n,b.vp(p,b.vn(b.Y[i])))
       assert b.sgn(b.sub(b.sub(h,depth),rt(1,1000)))>0,(i,p,depth)
 print('all three opposite base hyperplanes beyond the entire square by > 1/1000')
def fail3():
 rho=rt(1,40);root=(rt(47,100),rt(24,100));sa,sb=b.pt(b.Back[2],root),b.pt(b.Back[0],root)
 A,B=b.pt(b.Fwd[1],sa),b.pt(b.Fwd[1],sb)
 for p in (root,A,B):b.in_ball(1,p,rho)
 for p in (sa,sb):b.in_ball(0,p,rho)
 for p,q in b.combinations((root,A,B),2):assert b.disjoint(p,q,rho)
 assert b.disjoint(sa,sb,rho)
 b.out_ball(0,b.pt(b.Back[1],root),rho)
 for p in (A,B):
    for j in (0,2):b.out_ball(0,b.pt(b.Back[j],p),rho)
 print('reverse three-to-two disjoint disk obstruction at common radius 1/40')
def rim():
 for j,k in enumerate((rt(3,5),rt(1,2),rt(3,10))):
    p=b.mix(b.V[j],b.V[(j+1)%3],k)
    for i in (j,(j+1)%3):b.inside(1,b.pt(b.Fwd[i],p))
    b.inside(1,b.pt(b.Fwd[j],b.V[j]))
 ss=(b.mix(b.SQ[3],b.SQ[0],rt(3,4)),b.Y[0],b.mix(b.SQ[2],b.SQ[3],rt(4,5)))
 ls=((ss[0],b.SQ[0],b.SQ[1],ss[1]),(ss[1],b.SQ[2],ss[2]),(ss[2],b.SQ[3],ss[0]))
 for i,S in enumerate(ls):
    for p in S:b.inside(0,b.pt(b.Back[i],p))
 for j,c in enumerate((b.SQ[1],b.SQ[2],(b.Z,rt(1,2)))):
    for i in range(3):
       if i!=j:b.out_ball(0,b.pt(b.Back[i],c),b.Z)
 for j in range(3):
    b.inside(1,b.pt(b.Fwd[j],(b.Z,rt(3,10))),True)
    b.inside(0,b.pt(b.Back[j],(rt(1,3),rt(1,3))),True)
 print('bilateral three arc selections, exclusive rim points, interior triple masks verified')
def dense():
 H=b.comp(b.Back[0],b.Fwd[1]);A,t=b.comp(H,H)
 assert A==b.ID[0] and any(b.sgn(x) for x in t)
 assert b.mul(rt(2),b.U[2][0][0])==rt(360,349)
 print('nonzero glide square and irrational relative rotation')

if __name__=='__main__':maxheight();b.audits();fail3();rim();dense()
