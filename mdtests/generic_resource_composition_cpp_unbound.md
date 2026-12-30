# A nested resource argument needs a type in scope

The abstract resource accepts any type. Its declaration grants no
meaning to a name supplied as the payload of `Option`.

```cpp filename=unknown.cpp function=identity profile=normal_only
int identity(int x) noexcept { return x; }
```

```click
verifying "unknown.cpp";

abstract resource ticket<A>();

int identity(int x) {
    owns ticket<Option<Ghost>>();
    ensures result == x;
}
```

```expect
fail: unknown type `Ghost` in resource `ticket`
```
