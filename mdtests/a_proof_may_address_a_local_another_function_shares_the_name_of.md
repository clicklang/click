# A proof may address a local another function shares the name of

`g`'s proof writes the address of `g`'s own `i`, both as an expansion spells it
and as `&i`.
`f` also has an `i`, whose address nothing writes, so `f`'s proof may still
keep it apart from every pointer.

```c filename=s.c
void set(int *p) { *p = 4; }

int g(void) {
    int i;
    i = 1;
    set(&i);
    return i;
}

int f(void) {
    int i;
    i = 1;
    i = 2;
    return i;
}
```

```click
import click::separation;
verifying "s.c";

function idp(p: int32*) -> int32 { 1 }
predicate ok2(p: int32*) { idp(p) == 1 }

void set(int32* p) {
    requires ok2(p);
    owns p[0..1];
    ensures p[0] == 4;
}

int32 g() {
    ensures result == 4;
} by {
    have ok2(("s.c"::g.local(0).storage(implicit) as (int32 *))) by {
        reveal(ok2(("s.c"::g.local(0).storage(implicit) as (int32 *))));
        reveal(idp(("s.c"::g.local(0).storage(implicit) as (int32 *))));
        close();
    }
    step();
    have &i == &g.local(0) by { close(); }
    step_until(function.exit);
    close();
}

int32 f() {
    ensures result == 2;
} by {
    step();
    step();
    have forall (q: int32*) { separate(memory(*q), memory(i)) } by {
        intro() { close(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
