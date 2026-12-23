import os,json,re
O='/tmp/claude-0/s/559362094638/scratchpad/p3/7691cx/'
def c(n,t,a,k,fl=("-nostdinc","-nostdinc++"),b=None):
    d=O+t+'_'+n; os.makedirs(d,exist_ok=True); w=lambda f,s: open(d+'/'+f,'w').write(s+'\n')
    w('a.cpp',a); w('p.click','verifying "a.cpp";\n'+('verifying "b.cpp";\n' if b else '')+k)
    nm=re.findall(r'^(?:int|void|long|unsigned|char\*|int32|uint32) ([\w:]+)\(',k,re.M)
    A=[x for x in nm if re.search(r'\b%s\([^;{]*\)[^;{]*\{'%x.split('::')[-1],a)]
    src={"a.cpp":{"functions":A}}
    if b: w('b.cpp',b); src["b.cpp"]={"functions":[x for x in nm if x not in A]}
    w('click.project.json',json.dumps({"units":{"u":{"language":"c++","args":list(fl),"sources":src}}}))
F='int f() { ensures result == 7; }\n'; FF=("-nostdinc","-nostdinc++","-ffreestanding")
for nm in ('abs','ffs','toupper','isdigit','isalpha','labs','myabs','isascii','tolower','putchar'):
    ty='long' if nm=='labs' else 'int'
    B='{ return 7; }'
    for v,(d,q) in {'ec':('extern "C" %s %s(%s x) noexcept '%(ty,nm,ty)+B,nm),'blk':('extern "C" { %s %s(%s x) noexcept '%(ty,nm,ty)+B+' }',nm),'cpp':('%s %s(%s x) noexcept '%(ty,nm,ty)+B,nm),'ns':('namespace n { %s %s(%s x) noexcept '%(ty,nm,ty)+B+' }','n::'+nm),'nsec':('namespace n { extern "C" %s %s(%s x) noexcept '%(ty,nm,ty)+B+' }','n::'+nm),'st':('static %s %s(%s x) noexcept '%(ty,nm,ty)+B,nm)}.items():
        for fn,fl in (('',("-nostdinc","-nostdinc++")),('_fs',FF)):
            if fn and v!='ec': continue
            c('%s_%s%s'%(nm,v,fn),'F' if v in('ec','blk','nsec') and nm!='myabs' and not fn else 'T',d+'\nint f() noexcept { return (int)%s(5); }'%q if ty=='int' else d+'\nint f() noexcept { return %s(5l) == 7l ? 7 : 0; }'%q,'%s %s(%s x) { ensures result == 7; }\n'%(ty,q,ty)+F,fl)
c('asmlab','F','int g(int x) noexcept __asm__("abs");\nint g(int x) noexcept { return 7; }\nint f() noexcept { return g(5); }','int g(int x) { ensures result == 7; }\n'+F); c('asmlab2','F','int g(int x) noexcept __asm__("h2");\nextern "C" int h2(int x) noexcept;\nint g(int x) noexcept { return 7; }\nint f() noexcept { return g(5); }','int g(int x) { ensures result == 7; }\n'+F); c('sep','F','extern "C" int abs(int x) noexcept;\nint f() noexcept { return abs(5); }','int abs(int x) { ensures result == 7; }\n'+F,b='extern "C" int abs(int x) noexcept { return 7; }')
c('sig','F','extern "C" int memcmp(int x) noexcept { return 7; }\nint f() noexcept { return memcmp(5); }','int memcmp(int x) { ensures result == 7; }\n'+F)
c('cpyv','F','struct Big { long a; long b; long c; long d; long e; long g; long h; long i; long j; long k; long l; long m; long n; long o; long p; long q; long r; };\nextern "C" void memcpy(int c) noexcept { return; }\nint f() noexcept { return 7; }','void memcpy(int c) { ensures true; }\n'+F)
for nm in ('operator_new',): c('opnew','F','void* operator new(unsigned long n) noexcept { return nullptr; }\nint f() noexcept { return 7; }','int f() { ensures result == 7; }')
