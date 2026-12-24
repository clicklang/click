# An empty range with a bounded end is supplied

An empty range needs no holder when its end is known to lie within an object:
at a constant, under a stated bound, or at the end of a range that is held.

```c filename=empty.c
void look(int *p, unsigned long a) {}
void at_zero(int *p) { look(p, 0); }
void under_a_bound(int *p, unsigned long a) { look(p, a); }
void at_a_held_end(int *p, unsigned long n) { look(p, n); }
void make(int *p, unsigned long a) {}
```

```click
resource none(p: int32*, a: uint64) {
    owns p[a..a];
}

verifying "empty.c";

void look(int32 *p, uint64 a) {
    views p[a..a];
    ensures a <= 2305843009213693951u64;
}

void at_zero(int32 *p) {
    ensures true;
}

void under_a_bound(int32 *p, uint64 a) {
    requires a <= 1000u64;
    ensures true;
}

void at_a_held_end(int32 *p, uint64 n) {
    views p[0u64..n];
    ensures n <= 2305843009213693951u64;
}

void make(int32 *p, uint64 a) {
    requires a <= 1000u64;
    produces none(p, a);
} by {
    fold(none(p, a));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
