# An external contract reads a record and a record array

Both objects have external linkage. The second field follows a byte and
padding. The array subscript also advances by the complete record size.

```c filename=reader.c
struct data { char tag; int value; };
struct data header;
struct data entries[2];
void check(void);

void caller(void) {
    header.value = 1;
    entries[1].value = 2;
    check();
}
```

```click
verifying "reader.c";

extern void check() {
    requires header.value == 1;
    requires entries[1].value == 2;
    ensures true;
}

void caller() {
    owns header.value;
    owns entries[0..2];
    ensures true;
} by {
    step();
    step();
    step();
}
```

```expect
pass
```
