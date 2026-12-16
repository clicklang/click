# A partitioned return match keeps an Integer payload in its written arm

The scrutinee has several live constructors after return. The `Other` arm
uses its mathematical Integer field in a checked fact.

```c filename=match_binds_an_integer_payload_after_return.c
int read(int* p) { return *p; }
```

```click
verifying "match_binds_an_integer_payload_after_return.c";

spec enum Tri { Zero, One, Other(Integer) }

resource cell(p: int*) {
    field model: Tri;
    owns p[0..1];
}

int read(int* p) {
    owns c: cell(p);
    ensures result == p[0];
    ensures c.model == old(c.model);
} by {
    step_until(function.exit);
    match old(c.model) {
        Tri::Zero => { finish(); close(); },
        Tri::One => { finish(); close(); },
        Tri::Other(value) => { finish(); have old(c.model) == Tri::Other(value); },
    }
}
```

```expect
pass
```
