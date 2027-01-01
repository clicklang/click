# A list is freed when a call returns a block at another address

The contract compares the two addresses as integers.

```c filename=t.c
struct node { struct node *next; int v; };
struct node *renew(struct node *p);
void free(void *x);
int f(struct node *p, struct node *y) {
    struct node *n = renew(p);
    int same = p == y;
    free(n);
    return same;
}
```
```click
verifying "t.c";
resource list(p: struct node*) {
    if p != 0 {
        owns allocation(p, sizeof(struct node));
        owns *p;
        owns list(p->next);
    }
}
extern struct node* renew(struct node* p) {
    consumes list(p);
    produces allocation(result, sizeof(struct node));
    produces *result;
    ensures (result as uint64) != (p as uint64);
}
int32 f(struct node* p, struct node* y) {
    requires p != 0;
    consumes list(p);
    ensures 0 == 0;
}
```
```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
