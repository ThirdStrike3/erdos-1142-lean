from math import isqrt
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def masks(lo,hi,m,K):
    a,b=lo//m+1,hi//m
    s=(1<<(b+1))-(1<<a)
    for p in range(2,min(lo-2**K,500)+1):
        if not prime(p) or m%p==0: continue
        residues={pow(2,i,p) for i in range(1,K+1)}
        mask=sum(1<<i for i in range(p) if m*i%p not in residues)
        z=mask
        w=p
        while w<=b:
            z |= z<<w
            w*=2
        if s&z != s:
            s &= z
            yield p,mask,s
        if not s: return
bands=[(105,273,15,6),(273,1035,15,8),(1035,4109,165,9),(4109,262163,2145,11),(262163,268435485,40755,17),(268435485,68719476773,1181895,27),(68719476773,2**44-1,43730115,35)]
if __name__=='__main__':
    for band in bands:
        rows=list(masks(*band))
        s=rows[-1][-1]
        print(band,len(rows),rows[-1][0],s.bit_count())
        while s:
            n=((s&-s).bit_length()-1)*band[2]
            print(n, next(((i,d) for i in range(1,n.bit_length()) for d in range(2,isqrt(n-2**i)+1) if (n-2**i)%d==0),None))
            s &= s-1
