# Memory given up unwritten leaves a global returned

Each function gives `r` up for good, so it holds nothing there when it
returns. It held `r` and the global separately at its entry, which keeps the
global apart from the unwritten bytes.

```c filename=memory_given_up_unwritte.c
unsigned char gg[4];

void un(unsigned char *q);

void destroy(unsigned char *r) {
    un(r);
}

void forget(unsigned char *r) {
}
```

```click
verifying "memory_given_up_unwritte.c";

extern void un(uint8* q) {
    consumes q[0..4];
    produces uninitialized(q[0..4]);
}

void destroy(uint8* r) {
    consumes r[0..4];
    owns gg[0..4];
}

void forget(uint8* r) {
    consumes uninitialized(r[0..4]);
    owns gg[0..4];
}
```

```expect
pass
```
