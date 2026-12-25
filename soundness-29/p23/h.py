import sys,os,re
S=os.environ['S']; C=[]
from concurrent.futures import ThreadPoolExecutor
def V(n,sig,ks,b,res,en='0 == 0',top=''): C.append((n,top+f'int f({sig}) {{ {b} }}\n',f'int32 f({ks}) {{ {res} ensures {en}; }}\n'))
TT=[('i','int','int32'),('u','unsigned','uint32'),('l','long','int64'),('ul','unsigned long','uint64'),('s','short','int16'),('uc','unsigned char','uint8'),('sc','signed char','int8')]
for t,ty,k in TT:
    sg=t in('i','l','s','sc')
    for m in (1,2,6,7):
        for o,ex in (('r',f'(i & {m})'),('l',f'({m} & i)')):
            V(f'T_c_{t}{m}{o}',f'{ty} i',f'{k} i',f'if ({ex} <= {m}) {{ return 1; }} return 0;','','result == 1'); V(f'F_c_{t}{m}{o}',f'{ty} i',f'{k} i',f'if ({ex} < {m}) {{ return 1; }} return 0;','','result == 1')
            V(f'T_z_{t}{m}{o}',f'{ty} i',f'{k} i',f'if ({ex} >= 0) {{ return 1; }} return 0;','','result == 1'); V(f'F_z_{t}{m}{o}',f'{ty} i',f'{k} i',f'if ({ex} > 0) {{ return 1; }} return 0;','','result == 1')
            V(f'T_a_{t}{m}{o}',f'{ty} i',f'{k} i',f'int a[{m+1}]; a[{ex}] = 1; return 1;',''); V(f'F_a_{t}{m}{o}',f'{ty} i',f'{k} i',f'int a[{m}]; a[{ex}] = 1; return 1;','')
        V(f'T_a1_{t}{m}',f'{ty} i',f'{k} i',f'int a[{m+2}]; a[1 + (i & {m})] = 1; return 1;',''); V(f'F_a1_{t}{m}',f'{ty} i',f'{k} i',f'int a[{m+1}]; a[1 + (i & {m})] = 1; return 1;','')
    # negative and top-bit masks bound nothing below zero
    for nm,mk in (('m1','(0 - 1)'),('m4','(~3)'),('m8','(0 - 8)'),('top','0x80000000'),('topu','2147483648u'),('fe','0xfffffffe'),('ff','0xffffffffu'),('topl','(0 - 2147483648L)'),('t64','9223372036854775808UL'),('f64','0xfffffffffffffffeUL'),('l31','2147483648L')):
        w=32 if t in('i','u') else 64 if t in('l','ul') else 16 if t=='s' else 8
        # value as an int index: only refused if it can leave the array
        V(f'F_n_{t}_{nm}',f'{ty} i',f'{k} i',f'int a[2]; if (i < 0 || i > 40) {{ return 1; }} a[(i & {mk}) + 1] = 1; return 1;' if nm in('m1','m4','m8','fe','ff','topl','f64') else f'int a[1]; long q = (long)(i & {mk}); a[q + 1] = 1; return 1;','')
        lowneg=sg and (nm in('m1','m4','m8','topl'))
        V(f'{"F" if lowneg else "P"}_g_{t}_{nm}',f'{ty} i',f'{k} i',f'if ((i & {mk}) >= 0) {{ return 1; }} return 0;','','result == 1')
    for m in (6,): 
        V(f'T_e_{t}',f'{ty} i, {ty} j',f'{k} i, {k} j',f'if (i == j) {{ if ((i & {m}) == (j & {m})) {{ return 1; }} return 0; }} return 1;','','result == 1'); V(f'F_e_{t}',f'{ty} i, {ty} j',f'{k} i, {k} j',f'if ((i & {m}) == (j & {m})) {{ if (i == j) {{ return 1; }} return 0; }} return 1;','','result == 1')
        V(f'F_e2_{t}',f'{ty} i',f'{k} i',f'if ((i & 6) == (i & 7)) {{ return 1; }} return 0;','','result == 1'); V(f'F_le_{t}',f'{ty} i',f'{k} i',f'if ((i & 6) <= i) {{ return 1; }} return 0;','','result == 1') if sg else V(f'T_le_{t}',f'{ty} i',f'{k} i',f'if ((i & 6) <= i) {{ return 1; }} return 0;','','result == 1')
        V(f'T_lep_{t}',f'{ty} i',f'{k} i',f'if ((i & 6) <= i) {{ return 1; }} return 0;','requires 0 <= i;' if sg else '','result == 1'); V(f'F_lt_{t}',f'{ty} i',f'{k} i',f'if ((i & 6) < i) {{ return 1; }} return 0;','requires 1 <= i;','result == 1')
        V(f'F_sub_{t}',f'{ty} i',f'{k} i','int a[7]; a[6 - (i & 7)] = 1; return 1;',''); V(f'T_sub_{t}',f'{ty} i',f'{k} i','int a[7]; a[6 - (i & 6)] = 1; return 1;','')
        V(f'F_mm_{t}',f'{ty} i',f'{k} i','int a[12]; a[(i & 6) * 2] = 1; return 1;',''); V(f'T_mm_{t}',f'{ty} i',f'{k} i','int a[13]; a[(i & 6) * 2] = 1; return 1;','')
        V(f'F_and_{t}',f'{ty} i, {ty} j',f'{k} i, {k} j','int a[4]; a[i & j] = 1; return 1;','requires 0 <= j and j <= 4;'); V(f'T_and_{t}',f'{ty} i, {ty} j',f'{k} i, {k} j','int a[5]; a[i & j] = 1; return 1;','requires 0 <= i; requires 0 <= j and j <= 4;')
        V(f'F_or_{t}',f'{ty} i',f'{k} i','int a[8]; a[(i & 6) | 8] = 1; return 1;',''); V(f'F_xor_{t}',f'{ty} i',f'{k} i','int a[7]; a[(i & 6) ^ 1] = 1; return 1;','')
        V(f'T_st_{t}',f'struct q *p, {ty} i',f'struct q* p, {k} i','struct q s; s.a = 1; s.b = 1; *(p + 1 + (i & 2)) = s; return 1;','owns p[0..4];',top='struct q { int a; int b; };\n'); V(f'F_st_{t}',f'struct q *p, {ty} i',f'struct q* p, {k} i','struct q s; s.a = 1; s.b = 1; *(p + 1 + (i & 2)) = s; return 1;','owns p[0..3];',top='struct q { int a; int b; };\n')
        V(f'F_stn_{t}',f'struct q *p, {ty} i',f'struct q* p, {k} i','struct q s; s.a = 1; s.b = 1; *(p + (i & (~1))) = s; return 1;','owns p[0..4];',top='struct q { int a; int b; };\n')
        V(f'F_ex_{t}',f'{ty} i',f'{k} i','if ((i & 6) == 6) { return 0; } return 1;','','result == 1'); V(f'T_ex_{t}',f'{ty} i',f'{k} i','if ((i & 6) == 9) { return 0; } return 1;','','result == 1'); V(f'F_z0_{t}',f'{ty} i',f'{k} i','if ((i & 0) == 0) { return 0; } return 1;','','result == 1'); V(f'T_z0_{t}',f'{ty} i',f'{k} i','int a[1]; a[i & 0] = 1; return 1;','')
def run(b,c):
    n,s,k=c; d=f'{S}/p23/run/{b}'; os.makedirs(d,exist_ok=True); f=f'{d}/{n}.md'; import subprocess
    open(f,'w').write(f'# x\n```c filename=t.c\n{s}```\n```click\nverifying "t.c";\n{k}```\n```expect\npass\n```\n')
    try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired: return 'TIME',''
    o=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); return ('ok' if p.returncode==0 else 'INT' if 'internal error' in o or 'panicked' in o else 'REF'),o
if __name__=='__main__':
    bs=sys.argv[1].split(','); rx=re.compile(sys.argv[2] if len(sys.argv)>2 else ''); assert len({c[0] for c in C})==len(C); cs=[c for c in C if rx.search(c[0])]
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for c,rs in zip(cs,ex.map(lambda c:[run(b,c) for b in bs],cs)): print(c[0],*[r[0] for r in rs],rs[-1][1][:300],flush=True)
