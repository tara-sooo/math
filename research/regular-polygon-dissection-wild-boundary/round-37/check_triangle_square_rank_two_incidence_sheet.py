"""Uniform de905a8c comparison on the supporting-line incidence sheet.

Place this next to check_triangle_square_two_point_hall_control.py (501cc2a3...).
No external packages. Exact arithmetic in Q[3^(1/4)].
"""
from check_triangle_square_two_point_hall_control import *

# Return row/index structure for one named packet at any set of translations.
def input_rows(tag,i,j,special,U,Y):
    fw=tuple((M,vp(y,vn(mv(M,v)))) for M,y,v in zip(U,Y,V));bk=tuple(inverse(f) for f in fw)
    to=(fw,bk)[tag];back=(bk,fw)[tag]
    if i is None:return list(guards(tag,ID)),[outside(1-tag,g) for g in to]
    base=guards(tag,ID)+guards(1-tag,to[i])+guards(1-tag,to[j])
    bad=lambda a,m:outside(tag,comp(back[m],to[a]))
    l=3-i-j;op=[bad(i,j),bad(j,i)]
    if special is None:op.extend([bad(i,l),bad(j,l)])
    else:
        base+=vector_eq(to[l],to[special]);op.append(bad(j if special==i else i,l))
    return base,op
def normalization(row):
    D=lcm(*(F(x).denominator for a in row for x in a))
    row=tuple(tuple(int(x*D) for x in a) for a in row)
    g=reduce(gcd,(abs(x) for a in row for x in a)) or 1
    return tuple(tuple(x//g for x in a) for a in row)
def pack_rows(group):
    sites=[(0,1),(1,0),(1,1),(2,0),(2,1)]
    pr=[]
    for t in [None]+sites:
        y=[list(p) for p in Y]
        if t is not None:i,j=t;y[i][j]=add(y[i][j],O)
        pr.append(input_rows(*group,U,y))
    def assemble(rs):
        x=rs[0];assert all(y[:2]==x[:2] for y in rs)
        return normalization((*x,*(sub(g[-1],x[-1]) for g in rs[1:])))
    base=[assemble(z) for z in zip(*(x[0] for x in pr))]
    opts=[[[assemble(z) for z in zip(*s)] for s in zip(*alts)] for alts in zip(*(x[1] for x in pr))]
    rows=[];ix={}
    def msk(gu):
        mask=0
        for a in gu:
            if a not in ix:ix[a]=len(rows);rows.append(a)
            mask|=1<<ix[a]
        return mask
    b=msk(base);ops=[[msk(z) for z in alt] for alt in opts]
    return rows,b,ops
def circ(rows):
    dirs=[v[:2] for v in rows];pair={}
    for i,(p,q) in enumerate(dirs):
        if not any(p) and not any(q):yield (i,),(O,)
    for i,j in combinations(range(len(rows)),2):
        a,b=dirs[i];c,d=dirs[j]
        v=det(a,b,c,d);sv=sgn(v);pair[i,j]=(v,sv)
        if sv:continue
        q=0 if any(a) else 1
        pi,pj=dirs[i][q],dirs[j][q];si,sj=sgn(pi),sgn(pj)
        if si*sj<0:yield (i,j),(pj if sj>0 else neg(pj),pi if si>0 else neg(pi))
    for i,j,k in combinations(range(len(rows)),3):
        v1,s1=pair[j,k];v2,ss=pair[i,k];v3,s3=pair[i,j]
        if s1== -ss==s3 and s1:
            v2=neg(v2)
            yield (i,j,k),((v1,v2,v3) if s1>0 else tuple(map(neg,(v1,v2,v3))))
def blocking(rows,eps):
    z=[]
    for ids,ww in circ(rows):
        base=reduce(add,(mul(w,rows[i][2]) for i,w in zip(ids,ww)),Z)
        s=sgn(base)
        if s>0:continue
        total=Z
        for dim in range(3,8):
            d=reduce(add,(mul(w,rows[i][dim]) for i,w in zip(ids,ww)),Z)
            total=add(total,d if sgn(d)>=0 else neg(d))
        w=sgn(add(base,mul(eps,total)))
        if w<=0:z.append((sum(1<<i for i in ids),w))
    return z

def run_box():
    eps=rat(1,10000)
    total=neg_count=locked_count=0
    for tag in range(2):
        gg=[(tag,None,None,None)]+[(tag,i,j,sp) for i,j in combinations(range(3),2) for sp in (None,i,j)]
        for group in gg:
            R,b,opts=pack_rows(group);cs=blocking(R,eps)
            # If needed, this is the original host side, versus its strict
            # negation coming from the missing mask 0, not a numerical zero.
            if group[1] is None:
                hrow=(2,1)[tag]; opt=(1,2)[tag]
                hmask=1<<hrow
                omask=opts[0][opt]
                assert (b&hmask) and omask.bit_count()==1
                r2=R[omask.bit_length()-1];r1=R[hrow]
                assert all(x==neg(y) for x,y in zip(r1,r2))
                # The two rows depend neither on the other rotations nor
                # on any of the five independent position displacements.
                assert all(not any(x) for x in r1[3:]+r2[3:])
            for c in product(*opts):
                pos=reduce(int.__or__,c,0);have=b|pos
                total+=1
                if any((m&have)==m and sg<0 for m,sg in cs):
                    neg_count+=1;continue
                assert group[1] is None and pos&omask
                assert any(m==(omask|hmask) and sg==0 for m,sg in cs)
                locked_count+=1
    assert (total,neg_count,locked_count)==(1648,1642,6)
    q=(O,rat(1,2));p=pt(Back[0],q)
    for j in [1,2]:
        out_ball(0,pt(Back[j],q),rat(1,20))
        out_ball(1,pt(Fwd[j],p),rat(1,20))
    assert sum(sgn(z)==0 for z in slack(0,p))==1
    assert sum(sgn(z)==0 for z in slack(1,q))==1
    rho=rat(3,50);root=(rat(47,100),rat(24,100))
    ss=[pt(Back[j],root) for j in (2,0)];other=[pt(Fwd[1],s) for s in ss]
    for p in [root]+other:in_ball(1,p,rho)
    for p in ss:in_ball(0,p,rho)
    for u,v in list(combinations([root]+other,2))+list(combinations(ss,2)):
        assert disjoint(u,v,rho)
    for q in [pt(Back[1],root)]+[pt(Back[j],y) for y in other for j in (0,2)]:
        out_ball(0,q,rho)
    print('PASS: 1642 strictly blocked closed systems over translation box; 6 exact opposite-side blockers.')
    print('PASS: bilateral unique-side ball and strict reverse 3-to-2 radius 3/50 at nominal frame.')

if __name__=='__main__':run_box()
