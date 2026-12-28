# A generic resource is used at a Click integer type

`int32` and `int` are one type, so `cells<int32>` and `cells<int>` are one
resource. `outer` holds the instance under one name and lends it to `get`
under the other. Both spellings select the same checked `Label`
implementation. The postcondition applies it to the entry value.

```cpp filename=box.cpp function=outer profile=normal_only
int get(int* p) noexcept { return *p; }
int outer(int* p) noexcept { return get(p); }
```

```click
verifying "box.cpp";

bound Label<T> { function value(x: T) -> T; }
function identify(x: int32) -> int32 { x }
instance Label<int32> { function value = identify; }

resource cells<T: Copy + Label>(p: T*) {
    owns *p;
}

int get(int* p) {
    owns cells<int32>(p);
    ensures result == Label::value<int32>(old(*p));
} by {
    reveal(Label::value<int32>(old(*p)));
    unfold(cells<int32>(p));
    step();
    fold(cells<int32>(p));
    close();
}

int outer(int* p) {
    owns cells<int>(p);
    ensures result == Label::value<int32>(old(*p));
}
```

```expect
pass
```
