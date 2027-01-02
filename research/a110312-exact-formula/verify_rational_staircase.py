"""Exact cell replays for the denominator-uniform rational rectangle transfer."""
def check(p, q):
    assert p >= q >= 1
    target = {}
    pieces = {}
    for i in range(q):
        for j in range(p):
            if i + j < p:
                s = j // q
                t = (s*q, -s*q)
                key = ("low", s)
            else:
                t = (p-q, q-p)
                key = ("high",)
            I, J = i+t[0], j+t[1]
            assert 0 <= I < p and 0 <= J < q and (I,J) not in target
            target[I,J] = (i,j)
            pieces.setdefault(key, []).append((i,j))
    assert len(target) == p*q and len(pieces) <= (p+q-1)//q+1
    for (I,J), old in target.items():
        if I+J<p:
            s=I//q
            assert old==(I-q*s,J+q*s)
        else:
            assert old==(I-p+q,J+p-q)
    for key, cells in pieces.items():
        rows={}
        for i,j in cells:
            rows.setdefault(j,[]).append(i)
        prev=None
        assert max(rows)-min(rows)+1==len(rows)
        for j in sorted(rows):
            line=sorted(rows[j])
            assert line==list(range(line[0],line[-1]+1))
            if key[0]=="low":
                assert line[0]==0 and (prev is None or len(line)<=prev)
            else:
                assert line[-1]==q-1 and (prev is None or len(line)>=prev)
            prev=len(line)
    return len(pieces)
if __name__=="__main__":
    count=cells=0
    for p in range(1,65):
        for q in range(1,p+1):
            k=check(p,q)
            if p<=2*q: assert k<=3
            count+=1
            cells+=p*q
    print(f"{count} integer rectangles, {cells} mapped cells: all checks exact")

