# a loop keeps memory the function owns under an equal name

The loop keeps `cell(o)`, so its exit state holds a new copy of that resource.
The function still owns `*q`, and `p == q` still makes `*p` that memory.

```c filename=loop_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    int i = 0;
    while (i < n) {
        i = i + 1;
    }
    *p = 1;
}
```

```click
verifying "loop_keeps_memory_owned_under_an_equal_name.c";

resource cell(o: int32*) { owns *o; }

void f(int32* p, int32* q, int32* o, int32 n) {
    owns *q;
    owns cell(o);
    requires p == q;
    requires n >= 0;
    ensures *p == 1;
} by {
    step();
    step();
    loop {
        owns cell(o);
        invariant i >= 0;
        invariant i <= n;
        decreases n - i;
    }
    step();
    step();
    close();
}
```

```expect
pass
```
