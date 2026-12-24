# a separation fact holds of the resource folded again

`r(0)` hides another pointer after the refold, and is separate from what is held
beside it then.

```c filename=a_separation_fact_holds_of_the_resource_folded_again.c
int f(int *a, int *b) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource box(p: int32*) { owns cell(p); }

verifying "a_separation_fact_holds_of_the_resource_folded_again.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f(int32* a, int32* b) {
    consumes *a;
    consumes *b;
    ensures result == 1;
} by {
    fold(cell(a));
    fold(r(0));
    have separate(r(0), memory(*b)) by close();
    let { q: x } = unfold(r(0));
    fold(box(x));
    fold(cell(b));
    fold(r(0));
    have separate(r(0), box(x)) by close();
    step();
    close();
}
```

```expect
pass
```
