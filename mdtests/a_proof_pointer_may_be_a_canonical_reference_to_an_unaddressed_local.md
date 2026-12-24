# A canonical declaration reference also writes a local's address

`f.local(0)` is `i`, so `&f.local(0)` and `f.local(0).storage(implicit)` form
the address the C never takes, without writing the name `i`.

```c filename=f.c
int f(void) {
    int i;
    i = 1;
    i = 2;
    return i;
}
```

```click
verifying "f.c";

int32 f() {
    ensures result == 7;
} by {
    step();
    step();
    have forall (p: int32*) { p != (f.local(0).storage(implicit) as (int32 *)) } by {
        intro() { close(); }
    }
    instantiate(
        forall (p: int32*) { p != (f.local(0).storage(implicit) as (int32 *)) },
        (f.local(0).storage(implicit) as (int32 *))
    );
    step();
    step();
    close();
}
```

```expect
fail: could not establish `p != (("f.c"::f.local(0).storage(implicit) as (uint8 *)) as (int32 *))`
```
