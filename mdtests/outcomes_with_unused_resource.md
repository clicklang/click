# A module’s unused resource does not block a throwing call

The two outcomes of a modular call remain available when its module declares
a composite resource outside the callee’s contract. Both arms return the
caller’s borrowed memory.

```c filename=outcomes_with_unused_resource.c
int helper(int *p, int x) { return x; }
int caller(int *p, int *q, int x) { return helper(p, x); }
```
```click
verifying "outcomes_with_unused_resource.c";
resource unused() {}

int helper(int* p, int x) throws int32 {
    owns *p;
    ensures result == x;
    exceptional ensures exception == 7;
}
int caller(int *p, int *q, int x) throws int32 {
    owns *p;
    owns *q;
    ensures result == x;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned => { step(); close(); }
        threw => { close(); }
    }
}
```

```expect
pass
```
