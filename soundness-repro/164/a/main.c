int main(void) { struct S s = {{0, 0}, 0}; int o = s.t.a; h(&s); printf("claim: s->t unchanged; old a=%d new a=%d\n", o, s.t.a); return 0; }
