# A written call step beside a view replays without search

`bump` writes only what `pool(k)` owns. `f` holds that owner beside its view of
`a[0..n]`, so its resources already separate the two and the call owes no
separation proof. The bare `step();` says the same with and without search.

```c filename=element.c
void bump(int k);
int f(int k, int *a, int n) {
    bump(k);
    return 0;
}
```

```click checked-only
verifying "element.c";
abstract resource pool(k: int32);
extern void bump(int32 k) { owns pool(k); }
int32 f(int32 k, int32* a, int32 n) {
    owns pool(k);
    views a[0..n];
    requires 0 <= n;
    ensures result == 0;
} by {
    step();
    step();
    close();
    close();
}
termination by {
    check_termination_local("f");
    check_termination_component("f", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
