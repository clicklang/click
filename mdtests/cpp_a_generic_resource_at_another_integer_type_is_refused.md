# A generic resource at another integer type is refused

`p` points to an `int`, not to the `uint32` that `cells<uint32>` owns.

```cpp filename=box.cpp function=get profile=normal_only
int get(int* p) noexcept { return *p; }
```

```click
verifying "box.cpp";

resource cells<T>(p: T*) {
    owns *p;
}

int get(int* p) {
    owns cells<uint32>(p);
    ensures result == result;
}
```

```expect
fail: argument 0 expects uint32*, got int32*
```
