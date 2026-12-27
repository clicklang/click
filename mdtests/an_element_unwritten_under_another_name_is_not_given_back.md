# An element unwritten under another name is not given back

The iterated clause holds its elements as written. `lose` leaves the element
unwritten through `q`, an equal pointer.

```c filename=t.c
void lose(int *p);

void release(int *data, int *occupied, int n, int i, int *q) {
    lose(q);
    occupied[i] = 0;
}
```

```click
resource arena(data: int32*, occupied: int32*, n: int32) {
    owns occupied[0..n];
    forall (k: int32) where 0 <= k and k < n {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

verifying "t.c";

extern void lose(int32* p) { consumes *p; produces uninitialized(*p); }

void release(int32* data, int32* occupied, int32 n, int32 i, int32* q) {
    consumes data[i..i + 1];
    owns arena(data, occupied, n);
    requires q == data + i;
    requires 0 <= i;
    requires i < n;
} by {
    unfold(arena(data, occupied, n));
    step_until(function.exit);
    fold(arena(data, occupied, n)[i]);
    fold(arena(data, occupied, n));
    close();
}
```

```expect
fail: the elements are held as initialized memory
```
