# An external contract infers a slice element from a typed pointer parameter

An external function's contract is applied without a body. A slice built
from one of its parameters takes its element type from the parameter's
declared type: `slice::from_raw_parts(p, n)` of a `const unsigned char *p`
is a slice of `uint8`, so the contract applies and the caller's
postcondition follows from it.

```c filename=x.c
unsigned long measure(const unsigned char *p, unsigned long n);
unsigned long use(const unsigned char *p, unsigned long n) { return measure(p, n); }
```

```click
import click::rust::slice;
verifying "x.c";
extern unsigned long measure(const unsigned char *p, unsigned long n) {
    ensures result == slice::len(slice::from_raw_parts(p, n));
}
unsigned long use(const unsigned char *p, unsigned long n) {
    ensures result == n;
}
```

```expect
pass
```
