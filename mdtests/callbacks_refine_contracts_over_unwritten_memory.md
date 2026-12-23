# Callbacks may refine contracts over unwritten memory

`init` writes the cell `Init` promises. `wide` does the same for a range of
unknown length. `ignore` asks for less than `Plain` supplies: it takes as
unwritten a cell that `Plain` hands over written, and the cell stays written.

```c filename=callback.c
void init(int32 *p) { p[0] = 1; }
void ignore(int32 *p) { return; }
void wide(int32 *p, int32 n);
int32 use(void (*f)(int32 *)) { int32 x; f(&x); return x; }
int32 keep(void (*f)(int32 *)) { int32 x; x = 4; f(&x); return x; }
int32 top(void) { return use(&init); }
int32 kept(void) { return keep(&ignore); }
```

```click
verifying "callback.c";

contract void Init(int32* p) {
    consumes uninitialized(p[0..1]);
    produces p[0..1];
}
contract void Plain(int32* p) {
    owns p[0..1];
}
contract void Fill(int32* p, int32 n) {
    requires 0 < n and n < 100;
    consumes uninitialized(p[0..n]);
    produces p[0..n];
}
void init(int32* p) {
    consumes uninitialized(p[0..1]);
    produces p[0..1];
}
void ignore(int32* p) {
    owns uninitialized(p[0..1]);
}
extern void wide(int32* p, int32 n) {
    requires 0 < n and n < 100;
    consumes uninitialized(p[0..n]);
    produces p[0..n];
}
int32 use(void (*f)(int32*)) {
    requires Init(f);
    ensures result == result;
}
int32 keep(void (*f)(int32*)) {
    requires Plain(f);
    ensures result == result;
}
int32 top() {
    ensures result == result;
}
int32 kept() {
    ensures result == result;
}
theorem wide_is_fill() {
    ensures Fill(&wide) by { reveal(Fill(&wide)); close(); }
}
```

```expect
pass
```
