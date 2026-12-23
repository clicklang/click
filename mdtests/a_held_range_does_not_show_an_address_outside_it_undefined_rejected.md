# Leaving a held range does not show that an address left its object

`g` owns one element of `f`'s ten, so it cannot claim that `&p[3]` is
undefined.

```c filename=run.c
void g(int *p) { }
int f(void) { int a[10]; a[0] = 1; g(a); return 0; }
```

```click
verifying "run.c";

void g(int32* p) {
    owns p[0..1];
    ensures not defined(&p[3]);
}

int32 f() { ensures result == 7; }
```

```expect
fail: cannot claim an element's address
```
