from verify_high import verify,arrangement,F
import json

def refine(c,tris,level=0):
    try:
        verify(c,tris,maxdepth=6);return [c]
    except RuntimeError as e:
        if level>=3:
            print('UNVERIFIED',c,flush=True);return []
        a,b,l,h=map(F,c['box']);m=(l+h)/2
        print('SPLIT',c['box'],'at',m,flush=True)
        return refine(dict(box=[str(a),str(b),str(l),str(m)],c=c['c']),tris,level+1)+refine(dict(box=[str(a),str(b),str(m),str(h)],c=c['c']),tris,level+1)
if __name__=='__main__':
    cs=json.load(open('high.json'));tris=arrangement();ans=[]
    for c in cs:
        ans+=refine(c,tris)
        json.dump(ans,open('high-verified.json','w'),indent=2)
