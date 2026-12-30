# A rewritten address or range bound can be written

Rewriting `p + i` to `q` in a comparison of two addresses in one object leaves
a claim on two objects' address words, `address(q) != address(p + 1)`. Rewriting
the bound `1` to a `uint32` value leaves its conversion to `int32`.

```click
theorem moves_to_another_object(p: int32*, q: int32*, i: int64) {
    requires p + i == q;
    requires address(q) != address(p + 1);
    ensures p + i != p + 1 by { rewrite(p + i, q); close(); }
}

theorem converts_a_bound(p: int32*, i: uint32) {
    requires 1u32 == i;
    requires separate(memory(p[0..(i as int32)]), memory(p[-1..0]));
    ensures separate(memory(p[0..1]), memory(p[-1..0]))
        by { rewrite(1u32, i); close(); }
}
```

```expect
pass
```
