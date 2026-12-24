# A call updates a local whose address an external call kept

`make` returns a box holding `&x`, and both later calls write `x` through
`d->p`. No statement reads `d->p` between them, so no recorded fact says it
still is `&x`. `x` is 5 at the return.

```c filename=a_call_updates_a_local_whose_address_an_external_call_kept.c
struct box { int* p; int v; };
struct box* make(int* p);
void set7(int* a);
void set5(int* a);
int f(void) { int x = 2; struct box* d = make(&x); set7(d->p); set5(d->p); return x; }
```

```click
verifying "a_call_updates_a_local_whose_address_an_external_call_kept.c";
extern struct box* make(int* p) {
    produces *result;
    ensures aligned(result, 8);
    ensures result->p == p;
}
extern void set7(int* a) { owns *a; ensures *a == 7; }
extern void set5(int* a) { owns *a; ensures *a == 5; }
int f() { ensures result == 7; }
```

```expect
fail: `ensures result == 7` failed
```
