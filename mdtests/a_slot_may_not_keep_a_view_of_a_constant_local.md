# A slot may not keep a view of a constant local

Nothing can write `x`, but its storage ends when `put` returns, and the slot
would still point at it.

```c filename=main.c
void put(int** z) {
    const int x = 3;
    *z = (int*)&x;
}
```

```click filename=main.click
resource slot(z: int32**) {
    owns *z;
    views **z;
}

verifying "main.c";

void put(int32** z) {
    owns slot(z);
} by {
    step();
    unfold(slot(z));
    step();
    fold(slot(z));
    step_until(function.exit);
    close();
}
```

```expect
fail: body views memory no borrow holds
```
