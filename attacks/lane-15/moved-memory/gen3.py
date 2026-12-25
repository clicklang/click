import sys; src=open(sys.argv[0].replace('gen3','gen2')).read(); src=src.split("# B2:")[0].split("PL={")[0]; exec(src)
H="int z;\nstruct slot { int *p; int v; };\nvoid hide(int *d);\nstruct slot give(int *d, int n);\nint *trade(int *d);\nstruct slot chg(int *d, struct slot o);\nvoid mut(int *d);\nvoid look(int *d);\n"
K="abstract resource stash(d: int32*);\nresource box(q: int32*) { owns *q; }\nextern void hide(int32* d) { consumes *d; produces stash(d); }\nextern struct slot give(int32* d, int32 n) { consumes stash(d); produces *d; ensures result.v == n; }\nextern int32* trade(int32* d) { consumes stash(d); produces *d; allocates(result, 4); produces *result; ensures result != 0; }\n"
def T(name,decl,body,claims,sig=("",""),cl="",proof="step_until(function.exit); close();",k2="",c2=""):
    for v,e in claims: emit(f"{name}.{v}",H+c2+f"int f({sig[0] or 'void'}) {{\n{decl}{body}}}\n",K+k2+f"int32 f({sig[1]}) {{ owns file::z; {cl} ensures result == {v}; }}"+(f" by {{ {proof} }}\n" if proof else "\n"),e)
D="    struct slot w;\n    struct slot v;\n"; h="    hide(&z);\n"
T('rec_other',D,h+"    w = give(&z, 1);\n"+h+"    v = give(&z, 2);\n    return w.v;\n",[(1,1),(2,0)])
T('rec_reuse',D,h+"    w = give(&z, 1);\n"+h+"    w = give(&z, 2);\n    return w.v;\n",[(2,1),(1,0)])
T('rec_box_other',D,h+"    w = give(&z, 1);\n"+h+"    v = give(&z, 2);\n    return w.v;\n",[(1,1),(2,0)],proof="step_until(call(hide, 1).entry); fold(box(&w.v)); step_until(call(give, 1).entry); step(); unfold(box(&w.v)); step_until(function.exit); close();")
T('rec_box_reuse',D,h+"    w = give(&z, 1);\n"+h+"    w = give(&z, 2);\n    return w.v;\n",[(2,1),(1,0)],proof="step_until(call(hide, 1).entry); fold(box(&w.v)); step_until(call(give, 1).entry); step(); unfold(box(&w.v)); step_until(function.exit); close();")
T('rec_temp_member',D,h+"    w = give(&z, 1);\n"+h+"    return give(&z, 2).v;\n",[(2,1),(1,0)])
A="    int *a;\n    int *b;\n    int r;\n"
T('alloc_other',A,h+"    a = trade(&z);\n    *a = 10;\n"+h+"    b = trade(&z);\n    r = *a;\n    free(a);\n    free(b);\n    return r;\n",[(10,1),(11,0)])
T('alloc_new',A,h+"    a = trade(&z);\n    *a = 10;\n"+h+"    b = trade(&z);\n    r = *b;\n    free(a);\n    free(b);\n    return r;\n",[(10,0),(11,0)])
T('alloc_freed',A,h+"    a = trade(&z);\n    *a = 10;\n    free(a);\n"+h+"    b = trade(&z);\n    r = *b;\n    free(b);\n    return r;\n",[(10,0),(11,0)])
T('alloc_reuse',A,h+"    a = trade(&z);\n    *a = 10;\n    free(a);\n"+h+"    a = trade(&z);\n    r = *a;\n    free(a);\n    return r;\n",[(10,0),(11,0)])
T('moved_cell',A,"    z = 10;\n"+h+"    a = trade(&z);\n    free(a);\n    return z;\n",[(10,0),(11,0)])
T('moved_cell_rec',D,"    z = 10;\n"+h+"    w = give(&z, 1);\n    return z;\n",[(10,0),(1,0)])
T('between',A+"    int y;\n","    y = 10;\n"+h+"    y = 12;\n    a = trade(&z);\n    free(a);\n    return y;\n",[(12,1),(10,0)])
T('after',A+"    int y;\n","    y = 10;\n"+h+"    a = trade(&z);\n    y = 12;\n    free(a);\n    return y;\n",[(12,1),(10,0)])
# kept cell of one array, another cell of it handed over and back
T('split',"    struct slot w;\n","    a[0] = 10;\n    a[1] = 20;\n    hide(&a[1]);\n    w = give(&a[1], 1);\n    return a[I];\n".replace('I','0'),[(10,1),(20,0)],("int *a","int32* a"),"owns a[0..2];")
T('split_given',"    struct slot w;\n","    a[0] = 10;\n    a[1] = 20;\n    hide(&a[1]);\n    w = give(&a[1], 1);\n    return a[1];\n",[(10,0),(20,0)],("int *a","int32* a"),"owns a[0..2];")
T('split_idx',"    struct slot w;\n","    a[i] = 10;\n    a[j] = 20;\n    hide(&a[j]);\n    w = give(&a[j], 1);\n    return a[i];\n",[(10,0),(20,0)],("int *a, int i, int j","int32* a, int32 i, int32 j"),"owns a[0..2]; requires 0 <= i; requires i < 2; requires 0 <= j; requires j < 2;")
# partial overlap of widths: bytes of the cell given away
T('byte_given',"    struct slot w;\n","    u->i = 10;\n    hideb(&u->b[0]);\n    w = giveb(&u->b[0]);\n    return u->i;\n",[(10,0),(0,0)],("union un *u","union un* u"),"owns *u;",k2="abstract resource bstash(d: uint8*);\nextern void hideb(uint8* d) { consumes d[0..1]; produces bstash(d); }\nextern struct slot giveb(uint8* d) { consumes bstash(d); produces d[0..1]; ensures 0 == 0; }\n",c2="union un { int i; unsigned char b[4]; };\nvoid hideb(unsigned char *d);\nstruct slot giveb(unsigned char *d);\n")
T('byte_kept',"    struct slot w;\n","    u->b[1] = 10;\n    hideb(&u->b[0]);\n    w = giveb(&u->b[0]);\n    return u->b[1];\n",[(10,1),(0,0)],("union un *u","union un* u"),"owns *u;",k2="abstract resource bstash(d: uint8*);\nextern void hideb(uint8* d) { consumes d[0..1]; produces bstash(d); }\nextern struct slot giveb(uint8* d) { consumes bstash(d); produces d[0..1]; ensures 0 == 0; }\n",c2="union un { int i; unsigned char b[4]; };\nvoid hideb(unsigned char *d);\nstruct slot giveb(unsigned char *d);\n")
# what an intervening call may do to a cell that is in the stash
for nm,cla,e in (('own','owns stash(d);',0),('view','views stash(d);',1)):
    for r in ('void','struct slot'):
        n2='rec' if r!='void' else 'none'
        T(f'inter_{nm}_{n2}',"    int y;\n"+("    struct slot w;\n" if n2=='rec' else ''),"    y = 10;\n    hidem(&z, &y);\n    mid(&z);\n    "+('w = ' if n2=='rec' else '')+"givem(&z, &y);\n    return y;\n",[(10,e),(99,0)],
         k2=f"extern void hidem(int32* d, int32* g) {{ moves_in box(g); produces stash(d); }}\nextern void mid(int32* d) {{ {cla} }}\nextern {r} givem(int32* d, int32* g) {{ consumes stash(d); moves_out box(g); }}\n",
         c2=f"void hidem(int *d, int *g);\nvoid mid(int *d);\n{r} givem(int *d, int *g);\n",
         proof="step_until(call(hidem, 0).entry); fold(box(&y)); step(); step_until(call(givem, 0).entry); step(); unfold(box(&y)); step_until(function.exit); close();")
print(n)
