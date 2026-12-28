# Borrowed memory a call returned unwritten is not returned written

`f` lends `*p` out and gets it back unwritten, so it cannot hand it to its own
caller as `owns *p` without a store.

```c filename=t.c
void un(int *q);
void f(int *p) { un(p); }
```

```click
verifying "t.c";
extern void un(int32* q) {
    consumes *q;
    produces uninitialized(*q);
}
void f(int32* p) {
    owns *p;
}
```

```expect
fail: has not initialized every byte
```
