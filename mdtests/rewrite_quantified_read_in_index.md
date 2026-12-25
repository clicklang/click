# Rewrite a byte indexed by a read and a quantified variable

Opening the quantifier substitutes a fresh variable into the index. The
nested load must retain its written point so both the subscript and the
explicit load raised for it still name the byte in the goal.

```click
theorem indexed_byte(s: uint8*, i: uint64*) {
    ensures forall (j: uint64) { s[i[0] + j] == 1u8 implies s[i[0] + j] != 2u8 } by {
        intro() { intro() {
            rewrite(s[i[0] + j], 1u8);
            close();
        } }
    }
}

theorem raised_byte(s: uint8*, i: uint64*) {
    ensures forall (j: uint64) { s[i[0] + j] == 1u8 implies s[i[0] + j] != 2u8 } by {
        intro() { intro() {
            rewrite(load<uint8>((s + (load<uint64>(i) + j)) as (uint8 *)), 1u8);
            close();
        } }
    }
}
```

```expect
pass
```
