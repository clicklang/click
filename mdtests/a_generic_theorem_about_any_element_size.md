# A generic theorem that holds at every element size applies to any

`step` states a distance in bytes, so it applies to 8-byte elements only.
`shorter` says how the ranges of one pointer lie and `same` compares two
pointers. Neither depends on the element's size, so they apply to any `T*`.

```click
import click::separation;

theorem step<T>(p: T*) {
    ensures address(p + 1) == address(p) + 8u64 by { close(); }
}

theorem shorter<T>(p: T*, n: int32) {
    requires 1 <= n;
    ensures contains(memory(p[0..n]), memory(p[0..1])) by {
        apply(separation::contains_subrange(p, 0, n, 0, 1));
        close();
    }
}

theorem same<T>(p: T*, q: T*) {
    requires p == q;
    ensures q == p by { close(); }
}

theorem uses(wide: int64*, links: int32**, narrow: int32*, bytes: uint8*, n: int32) {
    requires 1 <= n;
    ensures address(wide + 1) == address(wide) + 8u64 by { apply(step(wide)); close(); }
    ensures address(links + 1) == address(links) + 8u64 by { apply(step(links)); close(); }
    ensures address(narrow + 1) == address(narrow) + 4u64 by { close(); }
    ensures contains(memory(narrow[0..n]), memory(narrow[0..1])) by { apply(shorter(narrow, n)); close(); }
    ensures contains(memory(bytes[0..n]), memory(bytes[0..1])) by { apply(shorter(bytes, n)); close(); }
    ensures narrow == narrow by { apply(same(narrow, narrow)); close(); }
}
```

```expect
pass
```
