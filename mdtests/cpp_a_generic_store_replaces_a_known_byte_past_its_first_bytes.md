# A generic store replaces a known byte past its first bytes

`v = value` writes a whole `T`, here at least nine bytes long, so it replaces
byte 8, which `raw` names. Counting the store as eight bytes kept the 1 that
was there.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw, unsigned char* out) noexcept {
        raw[0] = 1;
        v = value;
        out[0] = raw[0];
        return;
    }
};

int use(Box<int>& b, int& v, unsigned char* raw) noexcept {
    b.run(v, raw, raw + 9);
    return 1;
}
```

```click
verifying "box.cpp";

template<class T> void Box<T>::run(T& v, unsigned char* raw, unsigned char* out) {
    requires sizeof(T) >= 9u64;
    requires raw == (&v as (uint8*)) + 8;
    owns out[0..1];
    owns v;
    views this->value;
    ensures out[0] == 1u8;
} by {
    step_until(function.exit);
}
```

```expect
fail: `ensures out[0] == 1u8` failed
```
