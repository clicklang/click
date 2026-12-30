# A resource argument takes its parameter's integer type

A resource parameter follows the rule for implicit conversions that a
predicate parameter follows. An integer literal takes the parameter's type, and
a value whose every value that type holds is widened, so `slot(i)` and
`slot(i as int64)` are one resource wherever the argument is written.

```c filename=t.c
int widen(int i, unsigned char b) { return 0; }
int literals(void) { return 0; }
int nested(int i) { return 0; }
int opened(int i) { return 0; }
int keep(int i) { return i; }
int calls(int i) { return keep(i); }
```

```click
verifying "t.c";
abstract resource slot(k: int64);
resource box(k: int64) {
    owns slot(k);
}
abstract resource byte(k: uint8);
abstract resource word(k: uint32);
abstract resource size(k: uint64);
resource held(q: int32) {
    owns slot(q);
    owns slot(-1);
}
int32 widen(int32 i, uint8 b) {
    consumes slot(i);
    consumes size(b);
    produces slot(i as int64);
    produces size(b as uint64);
    ensures result == 0;
}
int32 literals() {
    consumes byte(255);
    consumes word(4294967295);
    consumes size(0);
    consumes slot(-9223372036854775808);
    produces byte((255 : uint8));
    produces word((4294967295 : uint32));
    produces size((0 : uint64));
    produces slot(-9223372036854775808i64);
    ensures result == 0;
}
int32 nested(int32 i) {
    consumes held(i);
    produces box(i);
    produces box(-1);
    ensures result == 0;
} by {
    unfold(held(i));
    fold(box(i));
    fold(box(-1));
    step();
    close();
}
int32 opened(int32 i) {
    owns box(i);
    ensures result == 0;
} by {
    unfold(box(i));
    have contains(box(i), slot(i)) by { close(); }
    fold(box(i));
    step();
    close();
}
int32 keep(int32 i) {
    owns box(i);
    ensures result == i;
}
int32 calls(int32 i) {
    owns box(i as int64);
    ensures result == i;
}
```

```expect
pass
```
