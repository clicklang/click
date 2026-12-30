# A loop lends a struct through a moving pointer on one exit

```c filename=lend.c
struct item { int *p; int k; };
void update(struct item *item);

void f(struct item *a, int n)
{
    struct item *at = a;
    while (n > 0) {
        update(at);
        if (at->k)
            break;
        at = a;
        n = n - 1;
    }
}
```

The two ways out differ in the name under which the struct was last lent. Each
leaves its padding unwritten and all else the same.

```click
extern void update(struct item* item) { owns *item; }

verifying "lend.c";

void f(struct item* a, int32 n) {
    owns *a;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n;
        owns *a;
        invariant at == a;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
