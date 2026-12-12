# Unfold a resource with the scalar argument selected at entry

```c filename=entry.c
void release(int *p, int *key) {
    *key = 4;
    *p = 9;
}
```

```click
verifying "entry.c";
resource selected(p: int32*, count: int32, kind: uint8) {
    owns *p;
}
void release(int32* p, int32* key) {
    owns *key;
    requires key[0] == 1;
    consumes selected(p, key[0] + 1, 251u8);
    produces *p;
    ensures p[0] == 9;
} by {
    step();
    unfold(selected(p, old(key[0] + 1), 251u8));
    step();
    step();
    close();
}
```

```expect
pass
```
