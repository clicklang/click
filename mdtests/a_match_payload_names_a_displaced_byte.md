# A match arm can use its pointer and index to name a byte in a postcondition

```c filename=out.c
int show(char *buf, const char *s);
int run(char *buf, const char *s) { return show(buf, s); }
```
```click
verifying "out.c";
spec enum PrintByte {
    Rendered(uint8),
    Copy(uint8*, uint64),
}
function source(p: uint8*, i: uint64) -> PrintByte {
    PrintByte::Copy(p, i)
}
extern int show(uint8 buf[], const uint8 *s) {
    owns buf[0..1];
    views s[0..1];
    ensures result == 0;
    ensures forall (k: uint64) { k < 1u64 implies buf[k] == match source(s, k) {
        PrintByte::Rendered(b) => b,
        PrintByte::Copy(p, j) => p[j],
    } };
}
int run(char buf[], const char *s) {
    owns buf[0..1];
    views s[0..1];
    ensures result == 0;
} by { step(); }
```

```expect
pass
```
