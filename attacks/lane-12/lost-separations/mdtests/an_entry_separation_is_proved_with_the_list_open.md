# An entry separation is proved with the list open

`*q` was owned beside the list at entry. Opening the list since then changes nothing at entry.

```c filename=an_entry_separation_is_proved_with_the_list_open.c
struct node { int value; struct node *next; };
void f(struct node *n, int *q, int *z) { *q = 1; }
```

```click
import click::separation;
verifying "an_entry_separation_is_proved_with_the_list_open.c";
resource slist(p: struct node*) { if p != 0 { owns p->value; owns p->next; owns slist(p->next); } }
void f(struct node* n, int32* q, int32* z) { owns slist(n); owns *q; requires n != 0;  } by { unfold(slist(n)); have separate(memory(*q), at(function.entry, slist(n))) by { close(); } fold(slist(n)); step_until(function.exit); close(); }
```

```expect
pass
```
