# A separation survives when an address is read from a struct owned whole

`p->next` lies inside `*p`, which the resource owns, so writing `*q` cannot change it.

```c filename=a_separation_survives_when_an_address_is_read_from_a_whole_struct.c
struct node { int value; struct node *next; };
void f(struct node *n, int *q, int *z) { *q = 1; }
```

```click
import click::separation;
verifying "a_separation_survives_when_an_address_is_read_from_a_whole_struct.c";
resource cell(p: struct node*) { owns *p; owns p->next->value; }
void f(struct node* n, int32* q, int32* z) { owns cell(n); owns *q; requires separate(cell(n), memory(*z)); ensures separate(cell(n), memory(*z)); } by { step_until(function.exit); close(); }
```

```expect
pass
```
