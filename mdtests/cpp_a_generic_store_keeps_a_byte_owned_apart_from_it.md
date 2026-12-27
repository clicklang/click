# A generic store keeps a byte owned apart from it

The store to `v` writes the whole `T` that `owns v` holds, whatever its size.
`raw[0]` is owned beside it, so it keeps its value.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw) noexcept {
        raw[0] = 1;
        v = value;
        return;
    }
};

int use(Box<int>& b, int& v, unsigned char* raw) noexcept {
    b.run(v, raw);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::run(T& v, unsigned char* raw) {
    owns v;
    owns raw[0..1];
    views this->value;
    ensures raw[0] == 1u8;
}
```

```expect
pass
```
