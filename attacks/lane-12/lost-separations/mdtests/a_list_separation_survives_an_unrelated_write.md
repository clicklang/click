# A list stays separate across an unrelated write

`slist` owns its nodes whole and reads each link from them. Writing `*q` changes no link.

```c filename=a_list_separation_survives_an_unrelated_write.c
struct node { int value; struct node *next; };
void f(struct node *n, int *q, int *z) { *q = 1; }
```

```click
import click::separation;
verifying "a_list_separation_survives_an_unrelated_write.c";
resource slist(p: struct node*) { if p != 0 { owns *p; owns slist(p->next); } }
void f(struct node* n, int32* q, int32* z) { owns slist(n); owns *q; requires separate(slist(n), memory(*z)); ensures separate(slist(n), memory(*z)); } by { step_until(function.exit); close(); }
```

```expect
pass
```
