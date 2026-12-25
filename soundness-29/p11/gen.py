import subprocess,sys,os
P={}
def case(n,c,k):
    os.makedirs(n,exist_ok=True); open(n+'/t.c','w').write(c); open(n+'/t.click','w').write('verifying "t.c";\n'+k)
F='void fill(unsigned char *c) { *c = 1; }\n'
FK='void fill(uint8* c) { owns c[0..1]; ensures c[0] == 1u8; }\n'
B='int f(void) { fill((unsigned char *)&g); return 0; }\n'
for n,d in (('ext','_Bool g;\n'),('sta','static _Bool g;\n')):
    case(n,d+F+B,FK+'int32 f() { owns g; ensures (&g as (uint8 *))[0] == 1u8; }\n')
    case(n+'_le',d+F+B,FK+'int32 f() { owns g; ensures (&g as (uint8 *))[0] <= 1u8; }\n')
    case(n+'_bytes',d+F+B,FK+'int32 f() { owns (&g as (uint8 *))[0..1]; ensures (&g as (uint8 *))[0] == 1u8; }\n')
    case(n+'_bytes_le',d+F+B,FK+'int32 f() { owns (&g as (uint8 *))[0..1]; ensures (&g as (uint8 *))[0] <= 1u8; }\n')
    case(n+'_read',d+F+B.replace('return 0','return g'),FK+'int32 f() { owns (&g as (uint8 *))[0..1]; ensures result == 1; }\n')
    case(n+'_direct',d+B.replace('fill((unsigned char *)&g)','*(unsigned char *)&g = 1'),'int32 f() { owns g; ensures 0 == 0; }\n')
    case(n+'_have',d+F+B,FK+'int32 f() { owns g; ensures 0 == 0; } by { step(fill); have (&g as (uint8 *))[0] <= 1u8; step(); close(); }\n')
# same shape, no bool: does master have this gap?
for n,d in (('uext','unsigned char g;\n'),('usta','static unsigned char g;\n'),('iext','int g;\n'),('ista','static int g;\n')):
    case(n+'_eq',d+F+B,FK+'int32 f() { owns g; ensures (&g as (uint8 *))[0] == 1u8; }\n')
    case(n+'_le',d+F+B,FK+'int32 f() { owns g; ensures (&g as (uint8 *))[0] <= 1u8; }\n')

case('F_eq0','_Bool g;\n'+F+B,FK+'int32 f() { owns g; ensures (&g as (uint8 *))[0] == 0u8; }\n')
case('F_two','_Bool g;\n'+F.replace('= 1','= 2')+B,FK.replace('1u8','2u8')+'int32 f() { owns g; ensures 0 == 0; }\n')
case('F_twob','_Bool g;\n'+F.replace('= 1','= 2')+B.replace('return 0','return g'),FK.replace('1u8','2u8')+'int32 f() { owns (&g as (uint8 *))[0..1]; ensures 0 == 0; }\n')
case('F_other','_Bool g; _Bool h;\n'+F+B,FK+'int32 f() { owns g; views h; ensures (&h as (uint8 *))[0] == 1u8; }\n')
case('F_lt','_Bool g;\n'+F+B,FK+'int32 f() { owns g; ensures (&g as (uint8 *))[0] < 1u8; }\n')
case('F_stale','_Bool g;\n'+F+B,FK+'int32 f() { owns g; ensures (&g as (uint8 *))[0] <= old((&g as (uint8 *))[0]); }\n')
case('T_int','int g; int f(void) { return 0; }\n','int32 f() { views (&g as (uint8 *))[0..4]; requires (&g as (uint8 *))[2] <= 1u8; ensures (&g as (uint8 *))[2] <= 3u8; }\n')
case('T_long','long g; int f(void) { return 0; }\n','int32 f() { views (&g as (uint8 *))[0..8]; requires (&g as (uint8 *))[0] <= 1u8; ensures (&g as (uint8 *))[0] <= 3u8; }\n')
case('T_ptr','int *g; int f(void) { return 0; }\n','int32 f() { views (&g as (uint8 *))[0..8]; requires (&g as (uint8 *))[1] <= 1u8; ensures (&g as (uint8 *))[1] <= 3u8; }\n')
case('T_shadow','_Bool g; int f(int g) { return 0; }\n','int32 f(int32 g) { requires g == 1; ensures g <= 3; }\n')
for n in sorted(x for x in os.listdir('.') if os.path.isdir(x)):
    r=[]
    for b in ('m4','b12','b14'):
        p=subprocess.run([f'{os.environ["S"]}/bin/click-{b}','verify','t.click'],cwd=n,capture_output=True,text=True); r.append('ok' if p.returncode==0 else 'REF'); e=p.stdout+p.stderr
    print(n,*r,'' if r[-1]=='ok' else ' | '.join(e.split('\n'))[:420])
