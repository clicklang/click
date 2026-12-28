# A failed equality preserves the two package tags

The same numeral has different keys here. Omitting the machine context
in the goal would turn the failed equality into a reflexive one.

```click
theorem mismatch() {
    ensures pack(1) == pack((1 : int32));
}
```

```expect
fail: goal: pack(1) == pack((1 : int32))
```
