target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
import click::separation;
verifying "mfield_F.c";
resource st(p: struct box*, d: int32*) { field tag: int32; owns p->n; owns d[0..p->n]; fact 1 <= p->n; fact p->n <= 2; }
void f(struct box* p, int32* d, int32* slot) { owns access: mutex_use(&p->mu, st(p, d)); consumes d[1..2]; requires slot == &d[1]; } by { let { guard: g, state: h } = step(pthread_mutex_lock, { access: access }); unfold(h); if p->n == 1 { step(); fold(h); have separate(h, memory(*slot)) by close(); unfold(h); step(); fold(h); step(pthread_mutex_unlock, { access: access, guard: g, state: h }); let { guard: g2, state: h2 } = step(pthread_mutex_lock, { access: access }); have separate(h2, memory(*slot)) by close(); step(pthread_mutex_unlock, { access: access, guard: g2, state: h2 }); step_until(function.exit); close(); } else { step(); step(); fold(h); step(pthread_mutex_unlock, { access: access, guard: g, state: h }); step_until(function.exit); close(); } }