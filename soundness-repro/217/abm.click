target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "abm.c";
resource cell(o: struct object*) { field v: int32; owns o->v; fact o->v == v; }
void* ab(void* argument) {
    owns (argument as (struct pair *))->l;
    owns (argument as (struct pair *))->r;
    owns ua: mutex_use(&(argument as (struct pair *))->l->mu, cell((argument as (struct pair *))->l));
    owns ub: mutex_use(&(argument as (struct pair *))->r->mu, cell((argument as (struct pair *))->r));
    requires separate(memory(*(argument as (struct pair *))->l), memory(*(argument as (struct pair *))));
    requires separate(memory(*(argument as (struct pair *))->r), memory(*(argument as (struct pair *))));
    requires separate(memory(*(argument as (struct pair *))->l), memory(*(argument as (struct pair *))->r));
} by {
    step(); step(); step(); step(); step(); step();
    let { guard: g1, state: s1 } = step(pthread_mutex_lock, { access: ua });
    let { guard: g2, state: s2 } = step(pthread_mutex_lock, { access: ub });
    step(pthread_mutex_unlock, { access: ub, guard: g2, state: s2 });
    step(pthread_mutex_unlock, { access: ua, guard: g1, state: s1 });
    step();
    close();
}
int32 run() {
    ensures result == -1 or result == 0 or result == 1;
} by {
    step(); step(); step();
    branch { true => { step(); close(); } false => {} }
    step(); step();
    branch { true => { step(); step(); close(); } false => {} }
    step(); step();
    branch { true => { step(); step(); step(); close(); } false => {} }
    step(); step();
    let cl = fold(cell(l), { v: 0 });
    let cr = fold(cell(r), { v: 0 });
    let { lifetime: tl } = step(pthread_mutex_init, { state: cl });
    let { lifetime: tr } = step(pthread_mutex_init, { state: cr });
    step(); step();
    have p->l == l by { close(); }
    have p->r == r by { close(); }
    have separate(memory(*p->l), memory(*p)) by { rewrite(p->l, l); close(); }
    have separate(memory(*p->r), memory(*p)) by { rewrite(p->r, r); close(); }
    have separate(memory(*p->l), memory(*p->r)) by { rewrite(p->l, l); rewrite(p->r, r); close(); }
    step();
    branch { true => {
        step(pthread_mutex_destroy, { lifetime: tl });
        step(pthread_mutex_destroy, { lifetime: tr });
        unfold(cl); unfold(cr);
        step(); step(); step(); step(); close();
    } false => {} }
    step(); step(); step(); step(); step();
    step(pthread_mutex_destroy, { lifetime: tl });
    step(pthread_mutex_destroy, { lifetime: tr });
    unfold(cl); unfold(cr);
    step(); step(); step(); step(); close();
}
