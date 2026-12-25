# A callback that writes a byte inside an int forgets the int

A call through a pointer writes what its contract owns, here byte 3 of `*p`.

```c filename=callback_byte_in_int.c
void f(int *p, void (*g)(unsigned char *)) {
    *p = 5;
    g(((unsigned char *)(void *)p) + 3);
}
```

```click
verifying "callback_byte_in_int.c";

contract void Write(uint8* q) { owns *q; }

void f(int32* p, void (*g)(uint8*)) {
    requires Write(g);
    owns *p;
    ensures *p == 5;
} by {
    step();
    step(Write);
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures *p == 5` failed
```
