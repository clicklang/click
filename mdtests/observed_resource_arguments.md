# Arithmetic on observations in resource arguments

The callee changes the cell, keeping the ticket selected by its original
value. The caller checks the same ticket after the call.

```c filename=observe.c
void clear(uint64 *p) { *p = 0; }
void run(uint64 *p) { clear(p); }
```

```click
verifying "observe.c";

function key(n: uint64) -> uint64 { n }
abstract resource ticket(page: uint64, slot: uint64);

void clear(uint64 *p) {
    owns *p;
    consumes ticket(key(*p) / 2u64, key(*p) + 1u64);
    produces ticket(key(old(*p)) / 2u64, key(old(*p)) + 1u64);
    ensures *p == 0u64;
}

void run(uint64 *p) {
    owns *p;
    consumes ticket(key(*p) / 2u64, key(*p) + 1u64);
    produces ticket(key(old(*p)) / 2u64, key(old(*p)) + 1u64);
    ensures *p == 0u64;
}
```

```expect
pass
```
