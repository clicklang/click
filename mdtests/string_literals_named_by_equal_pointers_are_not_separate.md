# String literals named by equal pointers are not separate

`first` and `second` are results that equal two literals. gcc and clang store the
two literals once, so `both` returns 1: knowing the literals only through equal
pointers does not separate them either.

```c filename=string_literals_named_by_equal_pointers_are_not_separate.c
const char *id(const char *p) { return p; }
int same(const char *a, const char *b) { return a == b; }
int both(void) {
    const char *first = id("ab");
    const char *second = id("ab");
    return same(first, second);
}
```

```click
verifying "string_literals_named_by_equal_pointers_are_not_separate.c";

const char *id(const char *p) { ensures result == p; }

int32 same(const char *a, const char *b) {
    requires separate(memory(a[0..3]), memory(b[0..3]));
    ensures result == 0;
}

int32 both() { ensures result == 0; }
```

```expect
fail: separate(memory(
```
