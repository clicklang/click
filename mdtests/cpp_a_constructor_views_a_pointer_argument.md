# A constructor views a pointer argument

The constructor owns the object it writes and views the memory it reads.

```cpp filename=reader.cpp function=f profile=normal_only
struct Reader {
    int value;
    Reader(const int* source) noexcept : value(*source) {}
};

int f(const int* source) noexcept {
    Reader reader(source);
    return reader.value;
}
```

```click
verifying "reader.cpp";

Reader::Reader(const int* source) {
    views source[0..1];
    owns this->value;
    ensures this->value == source[0];
}

int f(const int* source) {
    views source[0..1];
    ensures result == source[0];
}
```

```expect
pass
```
