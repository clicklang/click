import sys
U=int(sys.argv[1]); R=range(U); F='`'*3
cp=''.join(f', int *u{i}' for i in R); kp=''.join(f', int32* u{i}' for i in R)
rq=' '.join(f'requires separate(l, memory(*u{i}));' for i in R); iv=rq.replace('requires','invariant')
print(f'''{F}c filename=a.c
struct vec {{ int *data; int len; int cap; }};
void f(struct vec *n, int *q, int *z{cp}) {{ {{ int i = 0; while (i < 3) {{ n->len = 1; i = i + 1; }} }} }}
{F}

{F}click
import click::separation;
verifying "a.c";
resource R(p: struct vec*) {{ field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }}
void f(struct vec* n, int32* q, int32* z{kp}) {{
 owns l: R(n); owns *q; {rq} requires separate(l, memory(*z)); ensures separate(l, memory(*z));
}} by {{ step_until(loop(0).entry); loop {{ invariant 0 <= i; invariant i <= 3; invariant separate(l, memory(*z)); {iv} decreases 3 - i; owns l: R(n); owns *q; maintain by {{ unfold(l); step(); fold(l); step(); close(); }} }} step_until(function.exit); close(); }}
{F}

{F}expect
pass
{F}
''')
