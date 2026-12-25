# Entry places and bounds that read differently later keep their entry reading

The same separation, for a field reached through the pointer `touch` gives
back, and for a range whose bound the function overwrites.

```c filename=entry_places.c
struct pt { int a; int b; };
struct buf { const struct pt *content; };
void touch(struct buf *b) { }
void set(int *p) { *p = 0; }
int run(struct buf *b) {
    int x = 0;
    touch(b);
    set(&x);
    return 0;
}
int bound(const int *c, int n) {
    int x = 0;
    n = 0;
    set(&x);
    return n;
}
```

```click
verifying "entry_places.c";

void touch(struct buf* b) {
    owns b->content;
    ensures b->content == old(b->content);
} by { step(); }

void set(int32* p) { owns p[0..1]; } by { step(); }

int32 run(struct buf* b) {
    owns b->content;
    views b->content->a;
    ensures result == 0;
} by { step(); step(); step(); step(); }

int32 bound(const int32* c, int32 n) {
    requires n >= 0;
    views c[0..n];
    ensures result == 0;
} by { step(); step(); step(); step(); }
```

```expect
pass
```
