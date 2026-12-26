# A generic resource is used at a Click integer type

`int32` and `int` are one type, so `cells<int32>` and `cells<int>` are one
resource. `outer` holds the instance under one name and lends it to `get`
under the other.

```cpp filename=box.cpp function=outer profile=normal_only
int get(int* p) noexcept { return *p; }
int outer(int* p) noexcept { return get(p); }
```

```click
verifying "box.cpp";

resource cells<T: Copy>(p: T*) {
    owns *p;
}

int get(int* p) {
    owns cells<int32>(p);
    ensures result == result;
} by {
    unfold(cells<int32>(p));
    step();
    fold(cells<int32>(p));
    close();
}

int outer(int* p) {
    owns cells<int>(p);
    ensures result == result;
}
```

```expect
pass
```
