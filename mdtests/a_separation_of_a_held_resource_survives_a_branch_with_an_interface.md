# A separation of a held resource survives a branch with an interface

Neither arm writes `*n`, so `vec(n, d)` covers after the join what it covered
at entry, although the interface publishes it again there.

```c filename=a_separation_of_a_held_resource_survives_a_branch_with_an_interface.c
int f(int *n, int *d, int *slot, int *r, int c) {
    if (c) {
        *r = 2;
    } else {
        *r = 3;
    }
    return 1;
}
```

```click
import click::separation;
verifying "a_separation_of_a_held_resource_survives_a_branch_with_an_interface.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot, int32* r, int32 c) {
    owns vec(n, d);
    owns *r;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    branch ensuring { owns vec(n, d); } {
        true => { step(); }
        false => { step(); }
    }
    step();
    close();
}
```

```expect
pass
```
