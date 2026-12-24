# An opened quantifier replaces its variable inside a conditional pointer

Some index selects `q`, which does not make every index select it. The
condition of a conditional pointer used to keep the bound variable.

```click
theorem every_index_selects_q(p: int32*, q: int32*) {
    requires exists (i: int32) { (if i == 0 { p } else { q }) == q };
    ensures forall (i: int32) { (if i == 0 { p } else { q }) == q } by {
        let w = obtain(exists (i: int32) { (if i == 0 { p } else { q }) == q });
        intro() { close(); }
    }
}
```

```expect
fail: could not establish `(if i == 0 { p } else { q }) == q`
```
