exec(open('cal.py').read().split('for n in range')[0])
CB=CB+'void fill(int* x) { x[0] = 98; x[1] = 98; x[2] = 98; x[3] = 98; }\n'; KB=KB.replace('int32 f(','void fill(int32* x) { owns x[0..4]; }\nint32 f(',1)
for nm,s in {'set':'set(&g[i + 1]);','setc':'set(&g[2]);','setp':'set(&p[1]);','fill':'fill(g);','w':'g[i + 1] = 3;'}.items():
    for k in (1,2,3):
        cfd('cal2','T_%s%d'%(nm,k),CB+'int f(int c, int d, int i, int j) { int* p = &g[i]; int* q = &g[j]; if (c > 0) { %s } else { p[0] = 2; } return p[1]; }'%s,KB%('step(); '*6+'branch { true => { %s } false => { step(); } } step(); close();'%('step(); '*k)))
