# Enumerating reads through a pointer returned by a specification function

The first two premises cover the zero and nonzero displacements. Substituting
each index must give the same address as writing the index directly.
The last goal also uses the binder in the call that supplies the base.

```c filename=reads.c
int check(unsigned char *p) { return 0; }
```

```click
verifying "reads.c";

function base(p: uint8*, i: int32) -> uint8* { p }

int check(uint8* p) {
    views p[0..2];
    requires defined(base(p, 0)[0]);
    requires defined(base(p, 0)[1]);
    requires defined(base(p, 1)[1]);
    ensures result == 0;
} by {
    have forall (k: int32) {
        0 <= k and k < 2 implies defined(base(p, 0)[k])
    } by { enumerate(); }
    have forall (k: uint64) {
        0u64 <= k and k < 2u64 implies defined(base(p, 0)[k])
    } by { enumerate(); }
    have forall (k: int32) {
        0 <= k and k < 2 implies defined(base(p, k)[k])
    } by { enumerate(); }
    step();
    close();
}

termination by {
    check_termination_local("check");
    check_termination_component("check", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
