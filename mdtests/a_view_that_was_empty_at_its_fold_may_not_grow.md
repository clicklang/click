# A view that was empty at its fold may not grow

`grow` lengthens the viewed prefix while the resource is open. At the close the
prefix has one cell, which `grow` itself owns and no borrow keeps.

```c filename=main.c
void grow(int* len, int* q) {
    *len = 0;
    *len = 1;
    *q = 5;
}
```

```click filename=main.click
resource prefix(len: int32*, q: int32*) {
    owns *len;
    views q[0..*len];
}

verifying "main.c";

void grow(int32* len, int32* q) {
    owns *len;
    owns *q;
} by {
    step();
    fold(prefix(len, q));
    with(prefix(len, q)) {
        step();
    }
    step();
    unfold(prefix(len, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: body views memory no borrow holds
```
