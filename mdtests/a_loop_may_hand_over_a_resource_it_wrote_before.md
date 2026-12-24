# A loop may hand over a resource written before it

The bytes were written before the loop and `bufu(q)` claims nothing about them.
The loop never reads them.

```c filename=t.c
void w(int *q); int f(int *q) { int i; i = 0; q[1] = 3; while (i < 3) { w(q); i = i + 1; } return 0; }
```

```click
verifying "t.c";
resource bufu(q: int32*) { owns uninitialized(q[0..4]); }
resource out(q: int32*) { owns bufu(q); }
extern void w(int32* q) { owns bufu(q); }
int32 f(int32* q) { owns bufu(q); ensures result == result; } by { step(); step(); unfold(bufu(q)); step(); fold(bufu(q)); loop l { decreases 3 - to_integer(i); invariant 0 <= i and i <= 3; owns bufu(q); initialize by close(); maintain by { step(); step(); close(); } } step(); close(); }
```

```expect
pass
```
