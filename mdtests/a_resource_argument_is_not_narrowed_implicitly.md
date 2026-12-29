# A resource argument is not converted where that could change it

Some `int32` values are no `uint32`, so the conversion is written. The check
let this pair through, and the argument was refused later as an internal error.

```c filename=t.c
int f(int i) { return 0; }
```

```click
verifying "t.c";
abstract resource word(k: uint32);
int32 f(int32 i) {
    owns word(i);
}
```

```expect
fail: resource `word` argument 0 expects uint32, got int32 in requires clause in `f`; a conversion that can change the value is written
```
