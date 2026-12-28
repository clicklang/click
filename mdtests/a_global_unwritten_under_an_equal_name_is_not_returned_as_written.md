# A global unwritten under an equal name is not returned as written

`r + 1` is the second byte of the global.

```c filename=a_global_unwritten_under_an_equal_name_is_not_returned_as_written.c
void un(unsigned char *q);

unsigned char table[3];

void f(unsigned char *r) {
    un(r + 1);
}
```

```click
verifying "a_global_unwritten_under_an_equal_name_is_not_returned_as_written.c";

extern void un(uint8* q) {
    consumes q[0..1];
    produces uninitialized(q[0..1]);
}

void f(uint8* r) {
    requires r == table;
    consumes r[0..3];
    produces table[0..3];
}
```

```expect
fail: as initialized memory, but has not initialized every byte of it
```
