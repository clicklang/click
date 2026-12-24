# Arithmetic in a `let` body is exact in a comparison

A comparison that does arithmetic compares exact Integers, and the body of a
`let` is in the position the `let` is in. So `(let s = n; s + 1)` is one more
than `n` even when `n` is the largest `uint32`, as `n + 1` is. A type on the
body keeps the machine operation, and pointer arithmetic keeps its C meaning.

```c filename=let_body.c
int probe(unsigned n, int *p) { return 0; }
```

```click
verifying "let_body.c";

int32 probe(uint32 n, int32* p) {
    requires n == 4294967295u32;
    ensures (let s = n; s + 1) == 4294967296;
    ensures (let s = n; s + 1) > n;
    ensures (let s = n; let t = s; t * t) == 18446744065119617025;
    ensures (let s = n; s + 1) == to_integer(n) + 1;
    ensures (let s: Integer = n; s + 1) == 4294967296;
    ensures (let s = n; (s + 1 : uint32)) == 0;
    ensures (let q = p; q + 1) == p + 1;
}
```

```expect
pass
```
