# owning a byte through one incomplete-struct pointer gives none through another

`clear` writes through `a`. Owning the byte `b` points to does not allow it.

```c filename=clear.c
struct s;
void clear(void *p);
int clear_first(struct s *a, struct s *b) {
    clear(a);
    return 0;
}
```

```click
verifying "clear.c";
extern void clear(void* p) {
    owns (p as (uint8*))[0..1];
    ensures (p as (uint8*))[0] == 0u8;
}
int32 clear_first(struct s* a, struct s* b) {
    owns (b as (uint8*))[0..1];
    ensures result == 0;
}
```

```expect
fail: missing resource fact `owns
```
