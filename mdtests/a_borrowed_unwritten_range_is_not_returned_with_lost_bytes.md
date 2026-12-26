# A borrowed unwritten range is not returned with lost bytes

`borrow` holds `owns uninitialized(a[0..1])`, so its caller goes on reading what
it wrote there before the call. `take` hands the byte back unwritten, and `borrow`
returns without writing it again.

```c filename=t.c
void take(unsigned char *a);
void borrow(unsigned char *a) { a[0] = 1; take(a); }
int f(unsigned char *a) { a[0] = 7; borrow(a); return a[0]; }
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void borrow(uint8* a) {
    owns uninitialized(a[0..1]);
}
int32 f(uint8* a) {
    owns a[0..1];
}
```

```expect
fail: the function borrows `uninitialized(a[0])`, and a call it made returned bytes of it unwritten that the function's caller may have written; write them again before returning
```
