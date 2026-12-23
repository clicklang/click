# A selected struct copy over a scalar local leaves no old value

The false counterpart of
`a_selected_struct_copy_over_a_scalar_local_changes_the_local.md`. The copy
used to leave the name `x` reading as 1.

```c filename=copy.c
struct s { int a; };
int f(int c) {
    int x = 1;
    struct s v; struct s w;
    v.a = 5; w.a = 6;
    void *q = &x;
    struct s *p = q;
    *p = c ? v : w;
    return x;
}
```

```click
verifying "copy.c";

int32 f(int32 c) {
    requires c != 0;
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 5, right side evaluated to 1
```
