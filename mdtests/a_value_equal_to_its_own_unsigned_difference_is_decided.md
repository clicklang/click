# A value equal to its own unsigned difference is decided

`c / b` is `0`, so the result `(long)(c - c / b)` is `c`: the class of `c`
holds a difference over `c`'s own unsigned reading. Distributing the reading
over that difference makes a new reading, which could be distributed again
without end. A closure that has gone far folds each reading of a reading before
it distributes another, and ends.

```c filename=difference.c
long difference(unsigned long b, long c) { return (long)(c - c / b); }
```

```click
verifying "difference.c";

int64 difference(uint64 b, int64 c) {
    requires to_integer(b) == 75;
    requires to_integer(c) == 1;
    ensures to_integer(result) == 1;
}
```

```expect
pass
```
