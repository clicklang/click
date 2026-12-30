# The first statement can pass a 64-bit parameter's address

A 64-bit parameter's stored value keeps the form it was written in, so the
state a function enters is built on new storage each time. The first call's
requirement about `&k` still belongs to that state. See
`mdtests/a_first_statement_passes_the_address_of_a_parameter.md` for `int`.

```c filename=address.c
#include <string.h>

void use(long *d, unsigned long n);
void use_unsigned(unsigned long *d, unsigned long n);

int copied(long *h, long p) {
    memcpy(h, &p, sizeof(p));
    return 0;
}

int passed(long k, unsigned long n) {
    use(&k, n);
    return 1;
}

int passed_unsigned(unsigned long k) {
    use_unsigned(&k, 8);
    return 1;
}

int written(long k, unsigned long n) {
    use(&k, n);
    return 1;
}
```

```click
import click::bytes;

verifying "address.c";

extern void use(int64* d, uint64 n) {
    requires n == 0u64 implies d != 0;
    ensures 0 == 0;
}

extern void use_unsigned(uint64* d, uint64 n) {
    requires n == 8u64 implies d != 0;
    ensures 0 == 0;
}

int32 copied(int64* h, int64 p) {
    owns h[0..1];
    ensures result == 0;
} by {
    step();
    apply(bytes::decode_signed(at(statement(0).entry, &p)));
    have at(statement(0).entry, defined((&p)[0])) by { close(); }
    apply(bytes::decode_signed(h));
    have defined(h[0]) by { close(); }
    step();
    close();
}

int32 passed(int64 k, uint64 n) {
    ensures result == 1;
}

int32 passed_unsigned(uint64 k) {
    ensures result == 1;
}

int32 written(int64 k, uint64 n) {
    ensures result == 1;
} by {
    have &k != 0 by { close(); }
    step() by { close(); }
    step();
    close();
}
```

```expect
pass
```
