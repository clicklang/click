# Consecutive range binders

The second interval starts at the first choice. Both sets of bounds survive
opening the existential, and each witness must meet its own bounds.

```click
theorem opened(n: int32) {
    requires (0..n).any(|i| { (i..n).any(|j| { i == j }) });
    ensures 0 < n by {
        let (a, b) = obtain((0..n).any(|i| { (i..n).any(|j| { i == j }) }));
        have 0 <= a;
        have a < n;
        have a <= b;
        have b < n;
        have a == b;
        close();
    }
}

theorem together(n: int32) {
    requires 0 < n;
    ensures (0..n).any(|i| { (i..n).any(|j| { i == j }) }) by {
        witness(0, 0);
        close();
    }
}

theorem separately(n: int32) {
    requires 0 < n;
    ensures (0..n).any(|i| { (i..n).any(|j| { i == j }) }) by {
        witness(0);
        witness(0);
        close();
    }
}

theorem distinct_bounds(n: uint64) {
    requires 0u64 < n;
    requires 1u64 < n;
    ensures (0u64..n).any(|i| { (i..n).any(|j| { i < j }) }) by {
        witness(0u64, 1u64);
        close();
    }
}

predicate related(i: int32, j: int32) { i == j }

theorem guarded(n: int32, a: int32, b: int32) {
    requires (0..n).all(|i| { (i..n).all(|j| { related(i, j) }) });
    ensures (0 <= a and a < n) implies ((a <= b and b < n) implies related(a, b)) by {
        have h: (0..n).all(|i| { (i..n).all(|j| { related(i, j) }) });
        instantiate(h, a, b);
        close();
    }
}
```

```expect
pass
```
