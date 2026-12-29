# A range a call gives back in two pieces keeps the caller's name

`cut` consumes three cells and produces them as two pieces. The pieces come
back as part of the array the caller handed over, written the way the caller
held it, so it can be read and handed on by either name.

```c filename=a_range_a_call_gives_back_in_two_pieces_keeps_the_callers_name.c
void cut(unsigned char *cells);

int through_the_array(unsigned char *a, unsigned char *d) {
    cut(a + 1);
    return d[2];
}

int the_whole_range(unsigned char *a, unsigned char *d) {
    cut(d + 2);
    return a[3];
}

void the_middle_through_an_equal_name(unsigned char *a, unsigned char *d) {
    cut(d + 2);
    cut(a + 1);
    cut(a + 3);
}
```

```click
verifying "a_range_a_call_gives_back_in_two_pieces_keeps_the_callers_name.c";

extern void cut(uint8 *cells) {
    consumes cells[0..3];
    produces cells[0..1];
    produces cells[1..3];
}

int32 through_the_array(uint8 *a, uint8 *d) {
    requires d == a;
    consumes a[1..4];
}

int32 the_whole_range(uint8 *a, uint8 *d) {
    requires d == a;
    consumes a[2..5];
}

void the_middle_through_an_equal_name(uint8 *a, uint8 *d) {
    requires d == a;
    consumes a[1..6];
}
```

```expect
pass
```
