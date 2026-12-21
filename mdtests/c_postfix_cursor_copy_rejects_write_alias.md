# A byte store cannot overlap the last byte of the source cursor

The input cursor occupies eight bytes on the supported target. The byte
store conflicts with the source cursor update even at the far end of its
representation.

```c filename=cursor_write_alias.c
void copy_byte(void) {
    unsigned char src[2] = {7, 11};
    unsigned char *input = src;
    unsigned char *output = (unsigned char *)(void *)&input + 7;
    *output++ = *input++;
}
```

```click
verifying "cursor_write_alias.c";

void copy_byte() { ensures true; }
```

```expect
fail: unsequenced update of `input`
```
