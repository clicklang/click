# Owned objects are compared after a store

What is owned where a comparison runs shows that both objects are live. A store
into one of them does not change that, in a `return` or an assignment as in the
condition of an `if`.

```c filename=t.c
struct node { struct node *next; int count; };
int f(struct node *s, struct node *q) {
    s->count = 1;
    int same = s == q;
    q->count = 2;
    if (s == q)
        return same;
    return s == q;
}
```

```click
verifying "t.c";

int32 f(struct node* s, struct node* q) {
    owns *s;
    owns *q;
    ensures result == 0;
}
```

```expect
pass
```
