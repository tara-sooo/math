'''Disk endpoint sign variation for the fixed Round-15 labels. Run with
PYTHONPATH to the A110312 Round-15 scripts; no geometric realizability assumed.
'''
from collections import defaultdict
from verify_octagon_disk import cases, charge, evaluate, walk
def main():
    lists=defaultdict(list); both=[]; step2=[]; total=0
    for label,links,disk,x,y,step in cases():
        typ,_=evaluate(label,links,disk)
        if typ=='impossible':continue
        total+=1
        f=list(walk(links,disk[0]))
        ids=[i for i,(_,l) in enumerate(f) if l//2==1]
        if len(ids)==2:
            both.append(total);assert typ=='longer'
            if step==2:step2.append(total)
        for t in ids:
            q=0;s=[]
            for u,l in (f[t:]+f[:t])[1:]:
                q=(q+charge(u))%8
                if 0<min(q,8-q)<=(1 if l//2==1 else 2):s.append(1 if q<4 else -1)
            v=sum(a!=b for a,b in zip(s,s[1:]))
            lists[len(ids),v].append(total)
    assert total==240 and both==list(range(26,32))+list(range(62,76))
    assert step2==[29] and set(lists)=={(1,1),(1,3),(2,1)}
    assert lists[1,1]==list(range(1,15))+list(range(148,162))
    assert len(lists[1,3])==100 and len(lists[2,1])==40
    print('single D, flip <=1:', len(lists[1,1]),'flip <=3:',len(lists[1,3]))
    print('both D:',both,'both D and step 2:',step2)
if __name__=='__main__':main()
