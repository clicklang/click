# An overflowing offset sum does not name the base

Four steps of 2^59 eight-byte elements are 2^64 bytes. A pointer offset is an
exact integer, so the sum is not zero and `around` is refused. If it were
accepted beside a `distinct` with no bound on `i`, `assoc` would give `false`
for every pointer, and `run` would prove 5 where it returns 7.

```c filename=k2.c
int run(unsigned long *p) { return 7; }
int main(void) { unsigned long x = 0; return run(&x); }
```

```click
verifying "k2.c";
theorem assoc(p: uint64*, i: uint64, j: uint64) {
  requires i <= 2305843009213693952u64;
  requires j <= 2305843009213693952u64;
  ensures p + (i + j) == p + i + j;
}
theorem distinct(p: uint64*, i: uint64) {
  requires i != 0u64;
  requires i <= 2305843009213693951u64;
  ensures p + i != p;
}
theorem around(p: uint64*) {
  ensures p + 576460752303423488u64 + 576460752303423488u64 + 576460752303423488u64 + 576460752303423488u64 == p;
}
theorem bad(p: uint64*, a: uint64, b: uint64, c: uint64) {
  requires a == 576460752303423488u64;
  requires b == 1152921504606846976u64;
  requires c == 2305843009213693952u64;
  ensures false by {
    apply(assoc(p, b, b));
    have p + (b + b) == p + b + b by { close(); }
    have b + b == c by { close(); }
    have p + c == p + b + b by { close(); }
    apply(assoc(p, a, a));
    have a + a == b by { close(); }
    have p + b == p + a + a by { close(); }
    apply(assoc(p + b, a, a));
    have p + b + b == p + b + a + a by { close(); }
    have p + b + b == p + a + a + a + a by { close(); }
    apply(around(p));
    have p + a == p + 576460752303423488u64 by { close(); }
    have p + a + a == p + 576460752303423488u64 + 576460752303423488u64 by { close(); }
    have p + a + a + a == p + 576460752303423488u64 + 576460752303423488u64 + 576460752303423488u64 by { close(); }
    have p + a + a + a + a == p by { close(); }
    have p + c == p by { close(); }
    apply(distinct(p, c));
    close();
  }
}
int32 run(uint64* p) {
  ensures result == 5;
} by {
  apply(bad(p, 576460752303423488u64, 1152921504606846976u64, 2305843009213693952u64));
  close();
}
int32 main() {
  ensures result == 5;
}
```

```expect
fail: could not establish `(p + 576460752303423488u64 + 576460752303423488u64 + 576460752303423488u64 + 576460752303423488u64) == p`
```
