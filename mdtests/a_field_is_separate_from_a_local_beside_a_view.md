# A viewed field is separate from a local whose address is taken

The function holds a view of the field and the local has not ended, so both are
alive and the proof can state that they are separate.

```c filename=t.c
struct pair { int a; int b; };
int f(struct pair *p) {
    int x = 1;
    int *q = &x;
    *q = 2;
    return p->b;
}
```

```click
verifying "t.c";
int32 f(struct pair *p) {
    views *p;
    ensures result == p->b;
} by {
    step();
    step();
    step();
    step();
    have separate(memory(q[0..1]), memory(p->b)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
