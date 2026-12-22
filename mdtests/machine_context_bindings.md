# Typed bindings and inline calculations agree across scopes

A signature or a pattern can supply an operand's type after parsing.
The last binding still widens the already wrapped result of a narrower sum.

```click
function pass<T>(x: T) -> T { x }

theorem scoped(x: uint32, y: uint32) {
    let conditional: uint32 = if x == y { 2147483647 + 1 } else { x };
    let called: uint32 = pass(x) + 4294967295;
    let nested: uint32 = let v: uint32 = x; v + 4294967295;
    let matched: uint32 = match Option<uint32>::Some(x) {
        Option::None => 0,
        Option::Some(v) => v + 4294967295,
    };
    ensures conditional == (if x == y { 2147483647 + 1 } else { x } : uint32);
    ensures called == (pass(x) + 4294967295 : uint32);
    ensures nested == (x + 4294967295 : uint32);
    ensures matched == nested;
}

theorem widen(x: uint32) {
    requires x == 4294967295u32;
    let wider: uint64 = pass(x) + 1;
    ensures (let v: uint32 = x; v + 1 : Integer) == 4294967296;
    ensures (match Option<uint32>::Some(x) {
        Option::None => 0,
        Option::Some(v) => v + 1,
    } : Integer) == 4294967296;
    ensures wider == 0 by {
        reveal(pass(x));
        close();
    }
}
```

```expect
pass
```
