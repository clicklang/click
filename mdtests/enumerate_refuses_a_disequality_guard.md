# A disequality supplies no finite enumeration bounds

```click
theorem disequality_guard() {
    ensures forall (k: int32) { k != 2 implies k == 2 } by {
        enumerate();
    }
}
```

```expect
fail: `enumerate` requires a universal goal with constant bounds
```
