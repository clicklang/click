# `defined(p + i)` claims that the sum stays in the object

The requirement lets `g` form the sum. A held range shows it up to one past its
end, and a known array shows it from its own length.

```c filename=run.c
int g(int *p, int i) { int *q = p + i; return 0; }
int held(int *p, int i, int n) { return g(p, i); }
int main(void) { int x[4]; return g(x, 4); }
```

```click
verifying "run.c";

int32 g(int32* p, int32 i) { requires defined(p + i); ensures result == 0; }

int32 held(int32* p, int32 i, int32 n) {
    requires 0 <= i and i <= n;
    views p[0..n];
    ensures result == 0;
}

int32 main() { ensures result == 0; }
```

```expect
pass
```
