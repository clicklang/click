import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7752f/'
K='target "x86_64-unknown-linux-gnu";\nmode "kernel";\n'; KJ='{"target":"x86_64-unknown-linux-gnu","mode":"kernel"}'; UJ='{"target":"x86_64-unknown-linux-gnu"}'
LIB='theorem t(n: Integer) { requires n >= 1; ensures n >= 0 by { close(); } }\n'
SRC='verifying "a.c";\n'+LIB
EXT='extern int32 e(int32 n) { ensures result == n; }\n'
AC='int ua(void) { return 0; }\n'; PC='int go(void) { return 0; }\n'; GO='int32 go() { ensures result == 0; }\n'
def U(src,mode=False): return '{"target":"x86_64-unknown-linux-gnu"%s,"units":{%s}}'%(',"mode":"kernel"' if mode else '',','.join('"u%d":{"language":"c","compiler":"/usr/bin/gcc","env":{"PATH":"/usr/bin:/bin","LC_ALL":"C"},"args":[],"sources":{"%s":{}}}'%(i,s) for i,s in enumerate(src)))
def x(n,imp,files):
    d=B+'T_'+n
    for f,c in files.items(): os.makedirs(os.path.dirname(d+'/'+f),exist_ok=True); open(d+'/'+f,'w').write(c)
def P(pre,imp): return pre+'import "%s";\nverifying "p.c";\n'%imp+GO
for nm,lib,extra in (('pure',LIB,{}),('ext',EXT,{}),('src',SRC,{'lib/a.c':AC})):
    x(nm+'_plain',0,{'p.click':P('','lib/a.click'),'p.c':PC,'lib/a.click':lib,**extra})
    x(nm+'_kdir',0,{'p.click':P(K,'lib/a.click'),'p.c':PC,'lib/a.click':lib,**extra})
    x(nm+'_kproj',0,{'p.click':P('','lib/a.click'),'p.c':PC,'lib/a.click':lib,'click.project.json':KJ,**extra})
    x(nm+'_kprojsib',0,{'q/p.click':P('','../lib/a.click'),'q/p.c':PC,'lib/a.click':lib,'q/click.project.json':KJ,**extra})
    x(nm+'_uprojsib',0,{'q/p.click':P('','../lib/a.click'),'q/p.c':PC,'lib/a.click':lib,'q/click.project.json':UJ,**extra})
    x(nm+'_unit',0,{'p.click':P('','lib/a.click'),'p.c':PC,'lib/a.click':lib,'click.project.json':U(['p.c']),**extra})
    x(nm+'_unitsib',0,{'q/p.click':P('','../lib/a.click'),'q/p.c':PC,'lib/a.click':lib,'q/click.project.json':U(['p.c']),**extra})
    x(nm+'_kunit',0,{'p.click':P('','lib/a.click'),'p.c':PC,'lib/a.click':lib,'click.project.json':U(['p.c'],True),**extra})
x('src_unitboth',0,{'p.click':P('','lib/a.click'),'p.c':PC,'lib/a.click':SRC,'lib/a.c':AC,'click.project.json':U(['p.c','lib/a.c'])})
x('src_unittwo',0,{'q/p.click':P('','../lib/a.click'),'q/p.c':PC,'lib/a.click':SRC,'lib/a.c':AC,'q/click.project.json':U(['p.c']),'lib/click.project.json':U(['a.c'])})
x('std_kdir',0,{'p.click':P(K,'click::separation').replace('"click::separation"','click::separation'),'p.c':PC})
