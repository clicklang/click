# A call in a loop updates a local through a loaded pointer

The loop runs once and writes `x` through `d->p`, which no recorded fact says is
`&x`. `x` is 5 at the return.

```c filename=a_call_in_a_loop_updates_a_local_through_a_loaded_pointer.c
struct box { int* p; int v; };
struct box* make(int* p);
void put(int* a, int v);
int f(void) { int x = 2; struct box* d = make(&x); put(d->p, 7); for (int i = 0; i < 1; i++) { put(d->p, 5); } return x; }
```

```click
verifying "a_call_in_a_loop_updates_a_local_through_a_loaded_pointer.c";
extern struct box* make(int* p) {
    produces *result;
    ensures aligned(result, 8);
    ensures result->p == p;
}
extern void put(int* a, int v) { owns *a; ensures *a == v; }
int f() { ensures result == 7; }
```

```expect
fail: `ensures result == 7` failed
```
