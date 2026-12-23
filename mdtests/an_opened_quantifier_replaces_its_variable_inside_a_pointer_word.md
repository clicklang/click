# An opened quantifier replaces its variable inside a pointer's address word

As `mdtests/an_opened_quantifier_replaces_its_variable_inside_a_pointer_read.md`,
with the pointer read as its address. The machine comparison was kept as
written when its operand was an address.

```click
theorem every_entry_is_at_eight(pp: int32**) {
    requires exists (i: int32) { (pp[i] as uint64) == 8u64 };
    ensures forall (i: int32) { (pp[i] as uint64) == 8u64 } by {
        let w = obtain(exists (i: int32) { (pp[i] as uint64) == 8u64 });
        intro() { close(); }
    }
}
```

```expect
fail: could not establish `(pp[i] as uint64) == 8u64`
```
