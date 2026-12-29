# An undecided case does not make its bytes written

One arm of `m` owns `*p` plainly and the other holds it unwritten. While the
case is unknown, the caller learns nothing about whether `*p` is written.

```c filename=program.c
void w(int *p);
int f(int *p) { w(p); return 0; }
```
```click
verifying "program.c";
spec enum M { A, B }
resource m(p: int32*) { field s: M; match s { M::A => { owns *p; }, M::B => { owns uninitialized(*p); }, } }
extern void w(int32* p) { consumes uninitialized(*p); produces x: m(p); }
int32 f(int32* p) { consumes uninitialized(*p); produces x: m(p); ensures defined(*p); } by { let { x: x } = step(w); step(); have defined(*p) by { close(); } close(); }
```
```expect
fail: could not establish `defined(*p)`
```
