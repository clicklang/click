# A struct store may cross ranges owned under two names of an array

`p` is `ga`, so the two clauses together own the whole array.

```c filename=a.c
struct q { int a; int b; };
struct q s;
int ga[2];
void st(struct q *d) {
    d->a = 1;
    d->b = 2;
}
int f(int *p) {
    st((struct q *)(void *)ga);
    return ga[1];
}
int g(int *p) {
    *(struct q *)(void *)ga = s;
    return ga[1];
}
```

```click
verifying "a.c";
void st(struct q* d) { owns *d; }
int32 f(int32* p) {
    owns p[0..1];
    owns ga[1..2];
    requires p == ga;
    ensures result == result;
}
int32 g(int32* p) {
    views s;
    owns p[0..1];
    owns ga[1..2];
    requires p == ga;
    ensures result == result;
}
```

```expect
pass
```
