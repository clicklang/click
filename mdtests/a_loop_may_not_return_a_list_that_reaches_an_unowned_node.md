# A loop may not return a list that reaches an unowned node

After `p->next = q`, `list(p)` covers the list at `q`. The loop holds the old tail
instead.

```c filename=a_loop_may_not_return_a_list_that_reaches_an_unowned_node.c
struct node { struct node *next; int v; };
void f(struct node *p, struct node *q) { int k = 0; while (k < 2) { p->next = q; k = k + 1; } }
```

```click
verifying "a_loop_may_not_return_a_list_that_reaches_an_unowned_node.c";
resource list(p: struct node*) { if p != 0 { owns p->next; owns p->v; owns list(p->next); } }
void f(struct node* p, struct node* q) { owns list(p); requires p != 0; } by { step(); step(); loop { owns list(p); invariant 0 <= k; invariant k <= 2; decreases 2 - k; maintain by { unfold(list(p)); step(); step(); close(); } } step(); close(); }
```

```expect
fail: loop state join changes resource ownership
```
