from h import *
import random
def run1(a):
    P,T,x,y=a; ty=lambda v:f'(({v} : int64) as {T})' if T[-2:]!='64' else f'({v} : {T})'
    r={}
    for s,Q in (('+',P),('-',f'not ({P})')):
        q=re.sub(r'\bT\b',T,re.sub(r'\by\b',ty(y),re.sub(r'\bx\b',ty(x),Q)))
        for B_ in ('uintn','IntRange'):
            if B_=='uintn' and T[0]!='u': continue
            sig=f'<T: {B_}>(x: T, y: T)'; eq=f'requires to_integer(x) == {x}; requires to_integer(y) == {y};'; pre='import click::integer;\n'
            r['g'+B_+s]=go(f'{pre}theorem g{sig} {{ {eq} ensures {Q}; }}\n')
            r['a'+B_+s]=go(f'{pre}theorem g{sig} {{ {eq} ensures {Q}; }}\ntheorem d() {{ ensures {q} by {{ apply(g<{T}>({ty(x)}, {ty(y)})); }} }}\n')
        r['d'+s]=go(f'{pre}theorem d() {{ ensures {q}; }}\n')
        r['v'+s]=go(f'{pre}theorem d(x: {T}, y: {T}) {{ requires x == {ty(x)}; requires y == {ty(y)}; ensures '+re.sub(r'\bT\b',T,Q)+'; }\n')
    return a,r
C=[]
for T in ('uint8','int8','uint16','int16','uint32','int32','uint64','int64'):
    b=int(T.lstrip('uint')); lo,hi=(0,2**b-1) if T[0]=='u' else (-2**(b-1),2**(b-1)-1)
    for x,y in ((0,0),(1,0),(hi,1),(lo,1),(hi,hi),(lo,hi),(3,b-1),(1,b-1),(3,2),(lo,lo),(1,b),(hi,2)):
        for P in ('(x + y : T) == x','(x + y : T) < x','(x - y : T) == y','(x * y : T) == 1','(x << y : T) == x','(x >> y : T) == 0','(x / y : T) == 0','(x % y : T) == 0','(x & y : T) == y','(~x : T) == y','defined((x + y : T))','defined((x << y : T))','defined((x * y : T))','defined((x / y : T))','to_integer(x) < 0','x < y','to_integer((x + y : T)) == to_integer(x) + to_integer(y)','(-x : T) == x','type(T) == type(uint8)','integer::modulus<T>() == 256','integer::bits<T>() == 8','(x as int32) < 0','to_integer(x as uint32) == to_integer(x)','defined(x + y)','(x + y) == x','(x ^ y : T) == (y : T)'):
            C.append((P,T,x,y))
def collect(a):
    P,T,x,y=a; o=[]
    global go
    sv=go; go=lambda s:o.append(s) or (True,s)
    try: _,r=run1(a)
    finally: go=sv
    return [(k,v[1]) for k,v in r.items()]
if __name__=='__main__':
    import hh,collections
    items=[(i,k,s) for i,a in enumerate(C) for k,s in collect(a)]; res=hh.batch([s for *_,s in items]); by=collections.defaultdict(dict)
    for (i,k,s),t in zip(items,res): by[i][k]=t
    pr=gen=0; ill={}
    for i,r in by.items():
        pos=[k for k in r if k[-1]=='+' and r[k]=='OK']; neg=[k for k in r if k[-1]=='-' and r[k]=='OK']; pr+=bool(pos or neg); gen+=any(k[0]=='a' for k in pos+neg)
        if pos and neg: print('CONTRA',C[i],pos,neg)
        if any('PANIC'==v for v in r.values()): print('PANIC',C[i])
        for k,v in r.items():
            if k[0]=='g' and k[-1]=='+' and not re.search('close\(\)|OK|unproved',v): ill.setdefault((C[i][0],k),v[:200])
    print('cases',len(C),'proved',pr,'through the generic theorem',gen); [print('ILL',*x) for x in ill.items()]
