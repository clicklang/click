# The first byte of an int written again lets it be returned

The call hands back one byte of `*p` unwritten, and the store writes it again.
The other bytes were never unwritten.

```c filename=the_first_byte_of_an_int_written_again_lets_it_be_returned.c
void un(unsigned char *q);

void first(int *p) {
    un(((unsigned char *)(void *)p));
    ((unsigned char *)(void *)p)[0] = 1;
}

void last(int *p) {
    un(((unsigned char *)(void *)p) + 3);
    ((unsigned char *)(void *)p)[3] = 1;
}
```

```click
verifying "the_first_byte_of_an_int_written_again_lets_it_be_returned.c";

extern void un(uint8* q) {
    consumes q[0..1];
    produces uninitialized(q[0..1]);
}

void first(int32* p) {
    owns *p;
}

void last(int32* p) {
    owns *p;
}
```

```expect
pass
```
