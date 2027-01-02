# A partial overlap rules out a nested unit

The other owner holds only the second integer of the pair.

```c filename=bag.c
void nested(int *x, int n) {}
```

```click
verifying "bag.c";

resource pair(x: int32*) { owns x[0..2]; }
resource packet(x: int32*) { owns pair(x); }
resource batch(x: int32*, n: int32) { owns n of packet(x); }
resource other(x: int32*) { owns x[1]; }

void nested(int32* x, int32 n) {
    owns batch(x, n);
    owns other(x);
    ensures n == 0;
}
```

```expect
pass
```
