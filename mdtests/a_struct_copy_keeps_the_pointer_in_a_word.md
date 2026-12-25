# A struct copy keeps the pointer in a word

A 64-bit word may hold a pointer with tag bits. Copying the whole struct
copies that word, so it still converts back to the pointer, as it does after
copying the member alone.

```c filename=word.c
struct n { unsigned long w; struct n *l; };
struct n *f(struct n *v, struct n *u, struct n *q) {
    *u = *v;
    return (struct n *)(u->w & ~3ul);
}
```

```click
verifying "word.c";

struct n* f(struct n* v, struct n* u, struct n* q) {
    owns *u;
    owns *v;
    requires ((v->w & ~3u64) as (struct n *)) == q;
    ensures result == q;
} by {
    have ((v->w & ~3u64) as (struct n *)) == q by close();
    step_until(statement(1).entry);
    have u->w == old(v->w) by close();
    have ((u->w & ~3u64) as (struct n *)) == q by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
