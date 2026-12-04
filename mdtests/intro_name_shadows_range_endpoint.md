# A named range introduction can shadow its endpoint

The range endpoint still reads the parameter. The introduced range member
shadows its name inside the proof.

```click
theorem range_scope(n: int32) {
    ensures (0..n).all(|k| { k < n }) by {
        intro(n) {
            have n < outer.n by close();
            close();
        }
    }
}

theorem inherited_range_scope(n: int32) {
    ensures (0..n).all(|n| { n >= 0 }) by {
        intro() {
            have n < outer.n by close();
            close();
        }
    }
}
```

```expect
pass
```
