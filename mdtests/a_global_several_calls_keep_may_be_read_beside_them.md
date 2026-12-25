# A global several calls keep may be read beside them

No call leaves `x` changed, so it reads as 1 before, between and after them. `touch`
restores it itself: C does not read the other operand in the middle of a call.

```c filename=order.c
static int x = 1;
static int touch(int a) { x = 2; x = 1; return a; }
int f(int c) { x = 1; return x + ((touch(c) && touch(1)) || touch(touch(1))); }
```

```click
verifying "order.c";
int32 f(int32 c) {
    owns x;
    ensures result == 2;
}
```

```expect
pass
```
