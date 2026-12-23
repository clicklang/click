# Equal string literals are not separate

A C implementation may give two occurrences of one string the same storage, and
gcc and clang do: `both` returns 1. The function holds each literal, but holding
two literals does not separate them, so `same`'s requirement is not met.

```c filename=equal_string_literals_are_not_separate.c
int same(const char *a, const char *b) { return a == b; }
int both(void) { return same("ab", "ab"); }
```

```click
verifying "equal_string_literals_are_not_separate.c";

int32 same(const char *a, const char *b) {
    requires separate(memory(a[0..3]), memory(b[0..3]));
    ensures result == 0;
}

int32 both() { ensures result == 0; }
```

```expect
fail: separate(memory(
```
