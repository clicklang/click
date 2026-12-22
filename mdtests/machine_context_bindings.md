# Typed bindings and inline calculations agree across scopes

A signature or a pattern can supply an operand's type after parsing.
Widening after the sum preserves its wrap. Widening the operand first
lets the extra bit survive.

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
    let after: uint64 = (pass(x) + 1 : uint32) as uint64;
    let before: uint64 = (pass(x) as uint64) + 1;
    let exact: Integer = let v: uint32 = x; v + 1;
    ensures exact == 4294967296;
    ensures (let v: uint32 = x; v + 1 : Integer) == 4294967296;
    ensures (match Option<uint32>::Some(x) {
        Option::None => 0,
        Option::Some(v) => v + 1,
    } : Integer) == 4294967296;
    ensures after == 0 by {
        reveal(pass(x));
        close();
    }
    ensures before == 4294967296 by {
        reveal(pass(x));
        close();
    }
}
```

```expect
pass
```
