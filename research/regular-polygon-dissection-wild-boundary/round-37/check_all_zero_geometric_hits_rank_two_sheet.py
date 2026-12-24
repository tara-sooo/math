"""Relative-open version of the zero-geometric-hit rank-two control.
Place alongside both the original incidence verifier and the no-hit control.
"""
import check_all_zero_geometric_hits_rank_two_control as nc
import check_triangle_square_rank_two_incidence_sheet as e
b=nc.b
def family():
 # input_rows reads its argument matrices; pack_rows reads the e globals.
 e.U,e.Y,e.Back,e.Fwd=b.U,b.Y,b.Back,b.Fwd
 eps=e.rat(1,100000)
 total=strong=locked=0
 for tag in range(2):
    gg=[(tag,None,None,None)]+[(tag,i,j,s) for i,j in e.combinations(range(3),2) for s in (None,i,j)]
    for group in gg:
      rr,bits,opts=e.pack_rows(group);neg=e.blocking(rr,eps)
      if group[1] is None:
        h=(2,1)[tag];hm=1<<h;om=opts[0][(1,2)[tag]]
        assert bits&hm and om.bit_count()==1
        r,s=rr[h],rr[om.bit_length()-1]
        assert all(x==e.neg(y) for x,y in zip(r,s))
        assert all(not any(x) for x in r[3:]+s[3:])
      for qq in e.product(*opts):
        z=e.reduce(int.__or__,qq,0);req=bits|z;total+=1
        if any((m&req)==m and s<0 for m,s in neg):strong+=1;continue
        assert group[1] is None and z&om and any(m==(om|hm) and s==0 for m,s in neg)
        locked+=1
 assert total==1648
 q=(e.O,e.rat(1,2));p=e.pt(e.Back[0],q)
 for j in [1,2]:
    e.out_ball(0,e.pt(e.Back[j],q),e.rat(1,500))
    e.out_ball(1,e.pt(e.Fwd[j],p),e.rat(1,500))
 assert sum(e.sgn(z)==0 for z in e.slack(0,p))==sum(e.sgn(z)==0 for z in e.slack(1,q))==1
 print('total,strictly infeasible weak closure,exact pinned boundary rows:',total,strong,locked)
if __name__=='__main__':family()
