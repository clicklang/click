import d; from d import *; C=d.C; C.clear()
SG='unsigned char *o, struct rc *d, const struct rc *s'; SK='uint8* o, struct rc* d, const struct rc* s'
EQ='requires o == (d as (uint8*)); requires aligned(d, 4); '
X8='void t8(unsigned char *q) { }\n'; XK='void t8(uint8* q) { owns q[0..8]; }\n'
def W(n,body,res,c=RC,k=RK,sg=SG,sk=SK,tail='',eq=EQ): A(n,c+X8+'void f(%s) { %s }\n'%(sg,body),k+XK+'void f(%s) { %s %s }\n'%(sk,res,eq),False)
OW='owns o[0..8]; views *s; '
W('F_min',';cp(d, s);'.lstrip(';'),OW)
EX='struct rc { char c; int x; };\nvoid cp(struct rc *d);\n'; EK='extern void cp(struct rc* d) { owns *d; }\n'; S2=('unsigned char *o, struct rc *d','uint8* o, struct rc* d')
W('F_ext','cp(d);','owns o[0..8]; ',EX,EK,*S2); W('F_extcp','cp(d);','owns o[0..8]; ',EX,EK.replace('owns *d;','consumes *d; produces *d;'),*S2); W('F_extun','cp(d);','owns o[0..8]; ',EX,EK.replace('owns *d;','consumes *d; produces uninitialized(*d);'),*S2)
W('F_struct','cp(d);','owns *d; ',EX,EK,'struct rc *d','struct rc* d',eq=''); W('F_s2b','','consumes *d; produces o[0..8]; ',EX,EK,*S2); W('F_s2b1','cp(d);','consumes *d; produces o[0..8]; ',EX,EK,*S2); W('F_s2t','t8(o);','consumes *d; ',EX,EK,*S2); W('F_s2r','unsigned char y = o[1];','consumes *d; ',EX,EK,*S2)
W('F_cast','cp((struct rc *)(void *)o);','owns o[0..8]; requires aligned(o, 4); ',EX,EK,'unsigned char *o','uint8* o',eq=''); W('F_two','cp(d); cp(d);','owns o[0..8]; ',EX,EK,*S2); W('F_pad','cp(d); un1(o + 1);','owns o[0..8]; ',EX+'void un1(unsigned char *q);\n',EK+'extern void un1(uint8* q) { owns q[0..1]; }\n',*S2)
W('F_arr','cp(d + 1);','owns o[0..16]; requires o == (d as (uint8*)); requires aligned(d, 4); ',EX,EK,*S2,eq='')
W('F_fun1','cp(d); un1(o + 1);','consumes o[0..8]; ',EX+'void un1(unsigned char *q);\n',EK+'extern void un1(uint8* q) { consumes uninitialized(q[0..1]); }\n',*S2)
if __name__=='__main__':
    for n,ok,m in T(3).map(go,C): print(n,'ok' if ok else 'REF '+m)
