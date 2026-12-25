# A converted choice between narrow values keeps its value

`f` stores the 1 that `c` converts to, not 0.

```c filename=t.c
long f(long a, long d, _Bool c, unsigned long w) {
    a = d ? (int)c : w;
    return a;
}
unsigned long g(unsigned long w, long a, long d, _Bool c) {
    w = d ? c : a;
    return w;
}
long h(long a, unsigned int b, short c) {
    c = (c >= b) ? a : (c ? 0 : b);
    return c;
}
```

```click
verifying "t.c";
int64 f(int64 a, int64 d, bool c, uint64 w) {
    requires d == 1;
    requires c == true;
    ensures result == 0;
}
uint64 g(uint64 w, int64 a, int64 d, bool c) {
    requires d == 1;
    requires c == true;
    ensures result == 1;
}
int64 h(int64 a, uint32 b, int16 c) {
    requires b == 4294967295;
    requires c == 0 - 32768;
    ensures result == 0;
}
```

```expect
fail: `ensures result == 0` failed
```
