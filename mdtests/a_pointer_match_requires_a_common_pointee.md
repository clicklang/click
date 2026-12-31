# A pointer match requires a common pointee

The type of the other field still matters when a premise determines
which pointer the match selects.

```click
spec enum Entry { Word(int32*), Byte(uint8*) }

theorem selected(e: Entry, p: int32*) {
    requires e == Entry::Word(p);
    ensures (match e { Entry::Word(x) => x, Entry::Byte(y) => y }) == p;
}
```

```expect
fail: incompatible arm result types int32* and uint8*
```
