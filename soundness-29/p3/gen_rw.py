import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7702w/'
PRE='''authorized resource tok(o: int32*) {}
resource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }
resource blk(o: int32*) { owns allocation(o, 4); }
resource cellr(o: int32*) { owns o[0..1]; }
abstract resource tk(o: int32*);
'''
import re
def nz(x):
    m=re.match(r'consumes (.*?);\s*produces (.*?);(.*)$',x,re.S)
    return 'owns %s;%s'%(m[1],m[3]) if m and m[1]==m[2] else x
def v(n,k,base,over,ret='void',cens='',args='int n, int* o'):
    base=nz(base); over=nz(over)
    r='return ext(n, o);' if ret!='void' else 'ext(n, o);'
    open(B+'%s_%s.md'%(k,n),'w').write('''# t

```cpp filename=o.cpp function=top profile=normal_only
%s ext(%s) noexcept;
struct S { virtual %s hit(%s) noexcept = 0; };
struct T : S { %s hit(%s) noexcept override { %s } };
int use(S& s, %s) noexcept { s.hit(n, o); return 1; }
int top(T& t, %s) noexcept { return use(t, n, o); }
```

```click
verifying "o.cpp";
%sextern %s S::hit(%s) { %s }
extern %s ext(%s) { %s }
%s T::hit(%s) { %s }
extern int use(S& s, %s) { %s ensures result == 1; }
int top(T& t, %s) { %s ensures result == 1; }
```

```expect
pass
```
'''%(ret,args,ret,args,ret,args,r,args,args,PRE,ret,args,base,ret,args,over,ret,args,over,args,'requires n == n;',args,'requires n == n;'))
A='allocation(o, 4)'; I='consumes %s; '%A
def post(n,k,c,f,ens='',cens='',res=A,ret='int'): v(n,k,'consumes %s; '%res+(('if %s '%c if c else '')+('{ produces %s; }'%res if c else 'produces %s;'%res) if c is not None else '')+cens+' ensures n == n;','consumes %s; '%res+(('if %s '%f if f else '')+('{ produces %s; }'%res if f else 'produces %s;'%res) if f is not None else '')+ens+' ensures n == n;',ret=ret)
post('same','T','n > 0','n > 0'); post('word','T','n > 0','n >= 1'); post('wordn','T','n != 0','not (n == 0)'); post('weak','F','n > 0','n > 1'); post('strong','F','n > 1','n > 0'); post('sign','F','n > 0','n != 0'); post('wrap','F','n + 1 > n','1 == 1')
post('res1','T','result != 0','result == 1',ens=' ensures result == 0 or result == 1;'); post('res2','F','result != 0','result == 1'); post('res3','F','result != 0','result == 1',cens=' ensures result == 0 or result == 1;')
for r,k in ((A,'F'),('blk(o)','F'),('o[0..1]','T'),('cellr(o)','T'),('tok(o)','F'),('tk(o)','T')):
    nm=''.join(c for c in r if c.isalnum()); post('keep_'+nm,k,None,'',res=r); post('drop_'+nm,'F','',None,res=r); post('both_'+nm,'T','','',res=r); post('half_'+nm,'F','','n > 0',res=r); post('more_'+nm,k,'n > 3','n > 0',res=r)
v('mk_tok','F','ensures n == n;','produces tok(o); ensures n == n;'); v('mk_tk','T','ensures n == n;','produces tk(o); ensures n == n;'); v('mk2','F','produces tok(o); ensures n == n;','produces 2 of tok(o); ensures n == n;'); v('mk1','F','produces 2 of tok(o); ensures n == n;','produces tok(o); ensures n == n;'); v('mk0','T','ensures n == n;','produces 0 of tok(o); ensures n == n;'); v('mkn','F','produces n of tok(o); requires n > 0;','produces 1 of tok(o); requires n > 0;')
v('in1','F','if n > 0 { consumes %s; } ensures n == n;'%A,'if n > 5 { consumes %s; } ensures n == n;'%A); v('in2','T','if n > 0 { consumes %s; } ensures n == n;'%A,'if n >= 1 { consumes %s; } ensures n == n;'%A); v('in3','F','if n > 5 { consumes %s; } ensures n == n;'%A,'if n > 0 { consumes %s; } ensures n == n;'%A); v('in4','F','ensures n == n;','consumes o[0..1]; ensures n == n;'); v('in5','T','consumes o[0..1]; ensures n == n;','ensures n == n;'); v('in6','F','consumes tok(o); ensures n == n;','ensures n == n;')
v('req','F','ensures n == n;','requires n > 0; ensures n == n;'); v('ens','F','ensures result == 1;','ensures result >= 1;',ret='int'); v('enst','T','ensures result >= 1;','ensures result == 1;',ret='int')
v('al1','F','allocates(result, 4);','if n > 0 { allocates(result, 4); } ensures n == n;',ret='int*'); v('al2','T','allocates(result, 4);','allocates(result, 4);',ret='int*'); v('al3','F','ensures n == n;','allocates(result, 4);',ret='int*'); v('al4','T','if n > 0 { allocates(result, 4); } ensures n == n;','if n >= 1 { allocates(result, 4); } ensures n == n;',ret='int*'); v('al5','F','requires n >= 0; allocates(result, 4);','requires n >= 0; allocates(result, n);',ret='int*')
