# A pointer to a conditional list is not usable after a call frees it

The list owns its first node only if `p` is not null, which nothing decides.

```c filename=t.c
struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q) { drop(p); return q == 0; }
```
```click
verifying "t.c";
resource lst(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns lst(p->next); } }
extern void drop(struct node* p) { consumes lst(p); }
int32 f(struct node* p, struct node* q) { consumes lst(p);  requires q == p; ensures 0 == 0;
} by {
    step(drop); step_until(function.exit); close(); }
```
```expect
fail: use of a pointer into a freed allocation
```
