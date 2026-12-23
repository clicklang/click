# A refinement theorem may not read memory its contract leaves unwritten

An explicit refinement theorem owes the same initialization as an automatic
one.

```c filename=callback.c
int32 get(int32 *p) { return p[0]; }
```

```click
verifying "callback.c";

contract int32 Reader(int32* p) {
    owns uninitialized(p[0..1]);
}
int32 get(int32* p) {
    owns p[0..1];
}
theorem get_is_reader() {
    ensures Reader(&get) by { reveal(Reader(&get)); close(); }
}
```

```expect
fail: the source contract reads memory the target contract leaves unwritten
```
