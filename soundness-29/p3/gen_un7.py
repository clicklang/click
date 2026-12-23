exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7668f'
U='union w { int i; int *q; };\nstruct u { int tag; union w w; };\n'
o='owns p->tag; owns p->w.i; owns o->tag; owns o->w.i; '
C='int f(struct u *p, struct u *o) { *o = *p; return p->tag; }'
def t(n,req='',by='',c=C,own=o,e='result == old(p->tag)',D=U): cfd(O,'T_'+n,D+c,'int32 f(struct u* p, struct u* o) { %s%s ensures %s; }%s'%(own,req,e,by))
t('min'); t('sep1','requires separate(memory(p->tag), memory(o->w));'); t('sep1i','requires separate(memory(p->tag), memory(o->w.i));'); t('sep2','requires separate(memory(*p), memory(*o));'); t('sep3','requires separate(memory(p->tag), memory(o->w.q));')
t('have','',' by { have separate(memory(p->tag), memory(o->w.i)) by { close(); } step(); step(); close(); }'); t('haveq','',' by { have separate(memory(p->tag), memory(o->w.q)) by { close(); } step(); step(); close(); }'); t('hv','',' by { step(); have p->tag == old(p->tag) by { close(); } step(); close(); }')
t('ownq',own='owns p->tag; owns p->w.q; owns o->tag; owns o->w.q; '); t('ownw',own='owns p->tag; owns p->w; owns o->tag; owns o->w; '); t('ownall',own='owns *p; owns *o; ')
t('viewsrc',own='views p->tag; views p->w.i; owns o->tag; owns o->w.i; ')
t('locdst',c='int f(struct u *p, struct u *o) { struct u t; t = *p; return p->tag; }'); t('ret',c='struct u mk(struct u *p) { return *p; }\nint f(struct u *p, struct u *o) { *o = *p; return o->tag; }',e='result == old(p->tag)')
t('nounion',D='struct u { int tag; int w; };\n',own='owns p->tag; owns p->w; owns o->tag; owns o->w; ')
t('otherobj',c='int f(struct u *p, struct u *o) { struct u t = *o; *o = *p; return p->tag - t.tag; }',e='result == 0' ,req='requires p->tag == 4; requires o->tag == 4;')
