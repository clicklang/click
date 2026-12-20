# Capture a pointer through two slots before the cursor advances

The result of each subscript retains the remaining pointer depth. Click
uses the type of the old cursor both for the pointer addition and for the
read of the byte written through it.

```c filename=write.c
void write_byte(unsigned char ***output) {
    (**output)[0] = 42;
    (**output)++;
}
```

```click
verifying "write.c";

void write_byte(uint8*** output) {
    owns output[0..1];
    owns output[0][0..1];
    owns output[0][0][0..4];

    let cursor = old(output[0][0]);
    ensures output[0][0] == cursor + 1u64 and to_integer(cursor[0]) == 42;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
