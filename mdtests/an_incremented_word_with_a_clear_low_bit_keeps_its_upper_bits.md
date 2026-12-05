# An incremented word with a clear low bit keeps its upper bits

Adding 1 to a word whose low bit is clear changes only that bit, so the
word under `~3` is unchanged. Closing the postcondition used to overflow the
stack: splitting the equality by bounds proved each bound's lowering
requirements with `close()`, which split the same equality again.

```c filename=tag.c
unsigned long blacken(unsigned long word) { return word + 1; }
```

```click
verifying "tag.c";
unsigned long blacken(unsigned long word) {
    requires (word & 1) == 0;
    ensures (result & ~3) == (old(word) & ~3);
}
```

```expect
pass
```
