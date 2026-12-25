import os,glob
for f in glob.glob('*.md'): os.remove(f)
K0='''extern void poke(uint8* p) { owns p[0..1]; ensures p[0] == 7u8; }
extern void mess1(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); }
'''
M='''    void look(const T& v) const noexcept { return; }
    void put(T& v, const T& w) const noexcept { v = w; return; }
    void mess(T& v) const noexcept;
'''
KM='''template<class T> void Box<T>::look(const T& v) const { views v; }
template<class T> void Box<T>::put(T& v, const T& w) const { owns v; views w; ensures v == w; }
'''
def P(n,body,cl,by='',m='',sig='T& v, const T& w, unsigned char* raw',exp='pass',call='b.run(v, v, raw);'):
    open('zq_'+n+'.md','w').write(f'''# {n}

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
extern "C" void poke(unsigned char* p) noexcept;
extern "C" void mess1(unsigned char* p) noexcept;
template<class T> struct Box {{
    T value;
    T other;
{M if m else M.replace("    void mess(T& v) const noexcept;"+chr(10),"")}    void run({sig}) noexcept {{
        {body}
        return;
    }}
}};
int use(Box<int>& b, int& v, unsigned char* raw) noexcept {{
    {call}
    return 1;
}}
```

```click
verifying "box.cpp";
{K0}{chr(10).join(l for l in KM.splitlines() if ('::put' not in l or 'put(' in body))+chr(10)}{('template<class T> extern void Box<T>::mess(T& v) const { '+m+' }'+chr(10)) if m else ''}template<class T> void Box<T>::run({sig}) {{
    {cl}
}} by {{
    {by} step_until(function.exit);
}}
```

```expect
{exp}
```
''')
big='requires sizeof(T) >= 9u64; requires raw == (&v as (uint8*)) + 8; '
vw='views *this; views w; '
B='(&v as (uint8*))'
m8=f'requires sizeof(T) >= 9u64; consumes {B}[8..9]; produces uninitialized({B}[8..9]);'
m0=f'requires sizeof(T) >= 9u64; consumes {B}[0..1]; produces uninitialized({B}[0..1]);'
mw=f'consumes v; produces uninitialized(v);'
g=vw+'ensures 0 == 0; '; gb='requires sizeof(T) >= 9u64; '+g
P('par_T','v = value; look(v);','owns v; '+vw)
P('par_F','v = value; mess1(raw); look(v);',big+'consumes v; '+vw)
P('par_G','v = value; poke(raw); look(v);',big+'owns v; ensures v == this->value; '+vw)
P('par_K','v = value; poke(raw); look(v);',big+'owns v; '+vw)
P('loc_T','T x = value; look(x);',g)
P('loc_K','T x = value; put(x, w); v = x;',vw+'owns v; ensures v == w;')
P('loc_G','T x = value; put(x, w); v = x;',vw+'owns v; ensures v == this->value;')
for t,m in (('8',m8),('0',m0),('w',mw)):
    P(f'mess{t}_F','T x = value; mess(x); look(x);',gb,m=m)
    P(f'mess{t}_G','T x = value; mess(x); v = x;',gb+'owns v;',m=m)
    P(f'mess{t}_T','T x = value; mess(x);',gb,m=m)
    P(f'mess{t}_K','T x = value; mess(x); x = w; look(x);',gb,m=m)
    P(f'mess{t}_H','v = value; mess(v); look(v);',gb+'consumes v;',m=m)
w8=f'requires sizeof(T) >= 9u64; owns {B}[8..9]; ensures {B}[8] == 7u8;'
P('wr8_F','T x = value; mess(x); v = x;',gb+'owns v; ensures v == this->value;',m=w8)
P('wr8_T','T x = value; mess(x); v = x; look(x);',gb+'owns v; ',m=w8)
P('ptr_F','T x = value; T* p = &x; mess(*p); look(x);',gb,m=m8)
P('ptr_T','T x = value; T* p = &x; look(*p);',gb,m=m8)
