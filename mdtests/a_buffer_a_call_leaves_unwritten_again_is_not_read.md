# A buffer a call leaves unwritten again is not read

The byte written before the call is not there to read after it.

```c filename=calls.c
int t;
void fill(unsigned char *u, unsigned long n);
void spoil(unsigned char *u, unsigned long n);
void drop(int *d);
int f(unsigned char *u, unsigned long n) { fill(u, n); u[0] = 4; spoil(u, n); return u[0]; }
```

```click
verifying "calls.c" as file;

extern void fill(uint8* u, uint64 n) {
    consumes uninitialized(u[0..n]);
    produces u[0..n];
}
extern void spoil(uint8* u, uint64 n) {
    consumes u[0..n];
    produces uninitialized(u[0..n]);
}
extern void drop(int32* d) {
    consumes *d;
    produces uninitialized(*d);
}
int32 f(uint8* u, uint64 n) {
    requires 1 <= n and n < 50;
    consumes uninitialized(u[0..n]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
