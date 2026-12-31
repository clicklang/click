# a resource viewing a hidden pointer is not named in a fact

`o(0)` views `r(0)`, so its arguments do not say what it covers either.

```c filename=a_resource_viewing_a_hidden_pointer_is_not_named_in_a_fact.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource o(k: int32) { views r(k); }

verifying "a_resource_viewing_a_hidden_pointer_is_not_named_in_a_fact.c";

int32 f(int32* b) {
    views o(0);
    consumes *b;
    ensures result == 1;
} by {
    have separate(o(0), memory(*b)) by close();
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `o`, which hides a pointer
```
