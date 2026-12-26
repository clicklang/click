# a fact about an opened resource that hides a pointer is refused

Two `r(0)` are held. The one that is opened contains `cell(x)`, but `r(0)` does not
say which one is meant, so this true fact is refused.

```c filename=one_of_two_equal_resources_contains_what_it_opened.c
int f(void) {
    return 1;
}
```

```click
import click::separation;

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "one_of_two_equal_resources_contains_what_it_opened.c";

theorem ne(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

int32 f() {
    consumes r(0);
    consumes r(0);
    ensures result == 1;
} by {
    let { q: x } = unfold(r(0));
    have contains(r(0), cell(x)) by close();
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
