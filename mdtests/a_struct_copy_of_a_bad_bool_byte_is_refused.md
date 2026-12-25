# A `_Bool` read from a struct copy owes the byte the copy carried

The copy itself is defined whatever the member holds (C23 6.2.6.1p6) and
carries the byte 255 across; reading the copied member is undefined.

```c filename=byte.c
struct flags { _Bool on; int count; };

int fill(unsigned char *c) { *c = 255; return 0; }

int copy(struct flags *p) {
    fill((unsigned char *)&p->on);
    struct flags q = *p;
    return q.on;
}
```

```click
verifying "byte.c";

int32 fill(uint8* c) {
    owns c[0..1];
    ensures result == 0;
}

int32 copy(struct flags* p) {
    owns *p;
    ensures result == 0 or result == 1;
}
```

```expect
fail: undefined behavior: read of a `_Bool` whose byte may not be 0 or 1
```
