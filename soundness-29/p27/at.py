import subprocess,os,sys
S=os.environ['S']; C=[]
T='#include <stdlib.h>\nstruct bx { int *p; int *q; };\n'
def P(n,top,sig,b,k,main=''): C.append((n,T+top+'int h(%s) { %s }\n'%(sig,b),k,main))
R='if (r == z) { return 1; } return 0;'
# the viewed cell may lie in the freed block
P('F_in1','','struct bx *b, struct bx *m','int *z = b->p; free(m); int *r = b->p; '+R,'int32 h(struct bx* b, struct bx* m) { views b->p; consumes *m; consumes allocation(m, 16); requires b == m; ensures result == 1; }')
P('F_in2','','struct bx *b, struct bx *m','int *z = b->p; free(m); int *r = b->p; '+R,'int32 h(struct bx* b, struct bx* m) { views b->p; consumes *m; consumes allocation(m, 16); ensures result == 1; }')
P('F_in3','','struct bx *m','struct bx *b = m; int *z = b->p; free(m); int *r = b->p; '+R,'int32 h(struct bx* m) { consumes *m; consumes allocation(m, 16); ensures result == 1; }')
P('F_in4','','int **a, int i','int *z = a[1]; free(a); int *r = a[1]; '+R,'int32 h(int32** a, int32 i) { consumes a[0..2]; consumes allocation(a, 16); ensures result == 1; }')
P('F_call1','void rel(struct bx *m) { free(m); }\n','struct bx *b','int *z = b->p; rel(b); int *r = b->p; '+R,'void rel(struct bx* m) { consumes *m; consumes allocation(m, 16); }\nint32 h(struct bx* b) { consumes *b; consumes allocation(b, 16); ensures result == 1; }')
P('F_call2','void rel(struct bx *m) { free(m); }\n','struct bx *b, struct bx *m','int *z = b->p; rel(m); int *r = b->p; '+R,'void rel(struct bx* m) { consumes *m; consumes allocation(m, 16); }\nint32 h(struct bx* b, struct bx* m) { views b->p; requires b == m; consumes *m; consumes allocation(m, 16); ensures result == 1; }')
# the call that frees also changes the cell
P('F_chg','void rel(struct bx *b, int *m, int *n) { b->p = n; free(m); }\n','struct bx *b, int *m, int *n','int *z = b->p; rel(b, m, n); int *r = b->p; '+R,'void rel(struct bx* b, int32* m, int32* n) { owns b->p; consumes m[0..1]; consumes allocation(m, 4); }\nint32 h(struct bx* b, int32* m, int32* n) { owns b->p; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
P('F_chg2','','struct bx *b, int *m, int *n','int *z = b->p; free(m); b->p = n; int *r = b->p; '+R,'int32 h(struct bx* b, int32* m, int32* n) { owns b->p; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
P('F_chg3','void st(struct bx *b, int *n) { b->p = n; }\n','struct bx *b, int *m, int *n','int *z = b->p; free(m); st(b, n); int *r = b->p; '+R,'void st(struct bx* b, int32* n) { owns b->p; }\nint32 h(struct bx* b, int32* m, int32* n) { owns b->p; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
P('F_loop','','struct bx *b, int *m, int *n','int *z = b->p; free(m); int i = 0; while (i < 2) { b->p = n; i = i + 1; } int *r = b->p; '+R,'int32 h(struct bx* b, int32* m, int32* n) { owns b->p; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; } }')
P('F_sib','','struct bx *b, int *m, int *n','int *z = b->q; free(m); b->q = n; int *r = b->q; '+R,'int32 h(struct bx* b, int32* m, int32* n) { views b->p; owns b->q; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
# usable pointers stay usable
P('T_other','','struct bx *b, int *m','int *z = b->p; free(m); int *r = b->p; '+R,'int32 h(struct bx* b, int32* m) { views b->p; views b->p[0..1]; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
P('T_val','','struct bx *b, int *m','int z = *b->p; free(m); int r = *b->p; '+R,'int32 h(struct bx* b, int32* m) { views b->p; views b->p[0..1]; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
P('T_unk','','struct bx *b, int *m','free(m); int *r = b->p; if (r == 0) { return 1; } return 1;','int32 h(struct bx* b, int32* m) { views b->p; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
P('T_list','','struct bx *b, struct bx *m','int *z = b->p; free(m->p); free(m); int *r = b->p; '+R,'int32 h(struct bx* b, struct bx* m) { views b->p; views b->p[0..1]; consumes m->p[0..1]; consumes allocation(m->p, 4); consumes *m; consumes allocation(m, 16); ensures result == 1; }')
P('T_self','','struct bx *m','free(m->p); free(m); return 1;','int32 h(struct bx* m) { consumes m->p[0..1]; consumes allocation(m->p, 4); consumes *m; consumes allocation(m, 16); ensures result == 1; }')
P('T_null','','struct bx *b','free(b->p); b->p = 0; if (b->p == 0) { return 1; } return 0;','int32 h(struct bx* b) { owns b->p; consumes b->p[0..1]; consumes allocation(b->p, 4); ensures result == 1; }')
P('T_renew','','struct bx *b','free(b->p); b->p = malloc(4); if (b->p == 0) { return 1; } free(b->p); return 1;','int32 h(struct bx* b) { owns b->p; consumes b->p[0..1]; consumes allocation(b->p, 4); ensures result == 1; }')
P('T_two','','struct bx *b, int *m','free(m); if (b->p == 0) { return 1; } return 1;','int32 h(struct bx* b, int32* m) { views b->p; views b->q; requires b->q == m; consumes m[0..1]; consumes allocation(m, 4); ensures result == 1; }')
for n,c,k,m in C:
    f='n/%s.md'%n; open(f,'w').write('# x\n```c filename=t.c\n%s```\n```click\nverifying "t.c";\n%s\n```\n```expect\npass\n```\n'%(c,k)); o=[]
    for b in sys.argv[1].split(','):
        p=subprocess.run([S+'/bin/click-'+b,'verify',f],capture_output=True,text=True); z=' '.join((p.stdout+p.stderr).split()); o.append('ok' if p.returncode==0 else 'REF')
    print(n,*o,('!!' if n[0]=='F' else '') if o[-1]=='ok' else ('-- ' if n[0]=='T' else '')+z[:260])
