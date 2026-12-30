# A generic resource reads the field its type parameter shares a name with

`p->T` is the field `T` in every instance. The type parameter `T` names no
field. In `Scale < T >> 1` the last `T` is the value parameter, since a shift
closes no list of type arguments.

```c filename=sample.c
struct sample { int T; int Scale; };
int set(struct sample* p) { p->T = 1; p->Scale = 2; return 0; }
```

```click
verifying "sample.c";

spec enum Scale { Unit }

resource temperature<T>(p: struct sample*, value: int32) {
    owns *p;
    fact p->T == value;
}

resource half<T>(T: uint32, Scale: uint32) {
    fact Scale < T >> 1;
}

int set(struct sample* p) {
    consumes *p;
    produces temperature<Scale>(p, 1);
    produces half<Scale>(20, 5);
    produces half<int32>(20, 5);
} by {
    step_until(function.exit);
    fold(temperature<int32>(p, 1));
    unfold(temperature<int32>(p, 1));
    fold(temperature<Scale>(p, 1));
    fold(half<Scale>(20, 5));
    fold(half<int32>(20, 5));
    close();
}
```

```expect
pass
```
