# Constant ranges a whole address space apart are not separate

The two elements of `apart` have different offsets and one address: eight times
`2305843009213693952` is 2^64. One element nearer, they are separate.

```click
theorem nearer(p: uint64*) {
    ensures separate(memory(p[2305843009213693951u64..2305843009213693952u64]), memory(p[0u64..1u64])) by {
        close();
    }
}
theorem apart(p: uint64*) {
    ensures separate(memory(p[2305843009213693952u64..2305843009213693953u64]), memory(p[0u64..1u64])) by {
        close();
    }
}
```

```expect
fail: could not establish `separate(memory(p[2305843009213693952u64..2305843009213693953u64]), memory(p[0u64..1u64]))`
```
