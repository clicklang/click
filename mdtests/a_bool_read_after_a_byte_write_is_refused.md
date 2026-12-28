# A `_Bool` read after a write through `unsigned char *` is refused

The callee may leave any byte in the field, so the read is undefined and a
compiled program returns 255.

```c filename=byte.c
struct flags { _Bool on; int count; };

int fill(unsigned char *c) { *c = 255; return 0; }

int read(struct flags *p) {
    fill((unsigned char *)&p->on);
    return p->on;
}
```

```click
verifying "byte.c";

int32 fill(uint8* c) {
    owns c[0..1];
    ensures result == 0;
}

int32 read(struct flags* p) {
    owns *p;
    ensures result == 0 or result == 1;
}
```

```expect
fail: undefined behavior: read of a `_Bool` whose byte may not be 0 or 1
```
