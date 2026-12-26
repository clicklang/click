# Buffers held at entry stay apart after one is given up

`p` and `y` are held together as each function starts, so no byte of one is a
byte of the other. That stays so after `y` is given away unwritten, or after
calls fill it piece by piece, though no single owner of `y` is held by then.

```c filename=buffers_held_at_entry_stay_apart.c
void look(unsigned char *q, unsigned long a, unsigned long b);
void fill(unsigned char *q, unsigned long a, unsigned long b);
void take(unsigned char *q);

int gives_away(unsigned char *p, unsigned char *y, unsigned long n) {
    take(y);
    look(p, 0, n);
    return 0;
}

int gives_away_beside_a_view(unsigned char *p, unsigned char *y, unsigned long n) {
    take(y);
    look(p, 0, n);
    return 0;
}

int fills_part(unsigned char *p, unsigned char *y, unsigned long n) {
    fill(y, 0, 2);
    look(p, 0, n);
    fill(y, 2, 4);
    look(p, 0, n);
    return 0;
}
```

```click
verifying "buffers_held_at_entry_stay_apart.c";

extern void look(uint8* q, uint64 a, uint64 b) {
    views q[a..b];
}

extern void fill(uint8* q, uint64 a, uint64 b) {
    consumes uninitialized(q[a..b]);
    produces q[a..b];
}

extern void take(uint8* q) {
    consumes uninitialized(q[0..4]);
}

int32 gives_away(uint8* p, uint8* y, uint64 n) {
    consumes p[0..n];
    consumes uninitialized(y[0..4]);
    ensures result == 0;
}

int32 gives_away_beside_a_view(uint8* p, uint8* y, uint64 n) {
    views p[0..n];
    consumes uninitialized(y[0..4]);
    ensures result == 0;
}

int32 fills_part(uint8* p, uint8* y, uint64 n) {
    consumes p[0..n];
    consumes uninitialized(y[0..4]);
    ensures result == 0;
}
```

```expect
pass
```
