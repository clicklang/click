# Inline arrays of 16-bit cells keep the index stride

```c filename=shorts.c
struct block { unsigned short values[3]; };
unsigned short last(struct block *p) { return p->values[2]; }
unsigned short last_value(struct block b) { return b.values[2]; }
```

```click
verifying "shorts.c";

uint16 last(struct block *p) {
    views p->values;
    ensures result == p->values[2];
}

uint16 last_value(struct block b) {
    ensures result == b.values[2];
}
```

```expect
pass
```
