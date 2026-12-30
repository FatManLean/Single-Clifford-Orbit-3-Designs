from matrix import *
def count(p):
    return 10 if p>500 else (12 if p>100 else 20)
def centers(rec):
    p=rec['p']; A=rec['a']
    vals,idx,w=layout(p)
    x0=initial(p,vals)
    require(len(A)==5 and all(len(a)==len(x0) and all(type(k) is int for k in a) for a in A),'path')
    A0=[x-sum(a[i]*(-1)**j for j,a in enumerate(A,1)) for i,x in enumerate(x0)]
    coeffs=[A0]+A
    M=count(p)
    tab=roots(4*M)
    T=[[tab[((2*i+1)*j)%(4*M)][0] for j in range(max(len(coeffs),M))] for i in range(M)]
    path=[[(sum(row[j]*t for j,t in enumerate(col))+D//2)//D for col in zip(*coeffs)] for row in T]
    validate(p,path)
    return path,coeffs,T,w*2
