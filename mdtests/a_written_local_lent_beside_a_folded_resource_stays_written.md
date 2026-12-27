# A written local lent beside a folded resource stays written

The call may leave bytes unwritten only inside `bufu(z)`. The local it borrows
through a clause of its own is still written when it comes back.

```c filename=program.c
void w(int *q, int *z);
int f(int *z) { int x; x = 1; w(&x, z); return x; }
```
```click
verifying "program.c";
resource bufu(z: int32*) { owns uninitialized(z[0..4]); }
extern void w(int32* q, int32* z) { owns *q; owns bufu(z); }
int32 f(int32* z) { owns bufu(z); ensures result == result; }
```
```expect
pass
```
