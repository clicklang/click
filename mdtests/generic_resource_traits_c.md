# A C contract calls the operation selected for its resource

The cell uses the C spelling `int`. Its contract selects the instance
declared for `int32` and reads the old value before opening the cell.

```c filename=box.c
int get(int* p) { return *p; }
```

```click
verifying "box.c";

bound Label<T> { function value(x: T) -> T; }
function identify(x: int32) -> int32 { x }
instance Label<int32> { function value = identify; }

resource cells<T: Copy + Label>(p: T*) {
    owns *p;
}

int get(int* p) {
    owns cells<int>(p);
    ensures result == Label::value<int32>(old(*p));
} by {
    reveal(Label::value<int32>(old(*p)));
    unfold(cells<int32>(p));
    step();
    fold(cells<int32>(p));
    close();
}
```

```expect
pass
```
