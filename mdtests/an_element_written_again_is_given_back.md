# An element written again is given back

The control for
[an_element_unwritten_under_another_name_is_not_given_back.md](an_element_unwritten_under_another_name_is_not_given_back.md).

```c filename=t.c
void lose(int *p);

void release(int *data, int *occupied, int n, int i, int *q) {
    lose(q);
    data[i] = 1;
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
pass
```
