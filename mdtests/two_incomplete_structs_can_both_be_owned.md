# bytes behind two incomplete-struct pointers can both be owned

Owning both keeps them apart: writing through `a` leaves the byte behind `b`.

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
    owns (a as (uint8*))[0..1];
    owns (b as (uint8*))[0..1];
    ensures (a as (uint8*))[0] == 0u8;
    ensures (b as (uint8*))[0] == old((b as (uint8*))[0]);
}
```

```expect
pass
```
