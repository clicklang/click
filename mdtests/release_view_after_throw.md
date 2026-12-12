# Release a view after a later throw

The first call produces a view of the caller's owned cell. The second
call leaves the view held on both its returned and thrown paths. Releasing
it in each arm restores the ownership owed by the caller's contract.

```c filename=caller.c
int *first(int *p) { return p; }
int helper(int x) { return x; }
int caller(int *p, int x) { first(p); return helper(x); }
```

```click
verifying "caller.c";
int32* first(int32* p) {
    views *p;
    produces view(*p);
    ensures result == p;
}
int helper(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}
int caller(int* p, int x) throws int32 {
    owns *p;
    ensures result == x;
    exceptional ensures exception == 7;
} by {
    step();
    outcomes {
        returned => { step(); release_view(*p); close(); }
        threw => { release_view(*p); close(); }
    }
}
```

```expect
pass
```
