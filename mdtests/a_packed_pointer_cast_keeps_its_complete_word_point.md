# A packed pointer cast keeps the point of the complete word

```c filename=field.c
void probe(unsigned long *node, unsigned long *child, unsigned long *out) {
    *out = 7;
    *out = 9;
}
```

```click
verifying "field.c";
void probe(unsigned long *node, unsigned long *child, uint64 *out) {
    owns *node;
    owns out[0];
    requires ((load<uint64>(node) & ~1u64) as (uint64 *)) == child;
    ensures true;
} by {
    step();
    have separate(memory(out[0]), memory(*node)) by { close(); }
    have separate(statement(0).footprint, memory(*node)) by {
        deduce(separate(memory(out[0]), memory(*node)));
    }
    have load<uint64 *>(node) == at(statement(0).entry, load<uint64 *>(node)) by {
        preserve(memory(*node), statement(0));
    }
    have ((load<uint64>(node) & ~1u64) as (uint64 *)) == child by { close(); }
    mark selected;
    step();
    have at(selected, ((load<uint64>(node) & ~1u64) as (uint64 *))) == child by { close(); }
    have old(((load<uint64>(node) & ~1u64) as (uint64 *))) == child by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
