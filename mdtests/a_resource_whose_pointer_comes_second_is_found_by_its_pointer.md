# A resource whose pointer comes second is found by its pointer

`f` holds one `at` resource, filed by its number. The number in the call equals the
held one only by arithmetic.

```c filename=at.c
void use(int n, int *p);
void f(int n, int *p, int *q) { use(n + 1, p); }
```

```click
verifying "at.c";
abstract resource at(n: int32, p: int32*);
extern void use(int32 n, int32 *p) { owns at(n, p); }

void f(int32 n, int32 *p, int32 *q) {
    requires n < 100;
    owns at(1 + n, p);
}
```

```expect
pass
```
