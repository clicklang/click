# A byte inside a generic value is named by its offset

The size of `T` differs between its instances, so `&v + 1` has no meaning in
Click. The byte eight past the start of `v` is spelled at that offset, which
Click reads back as the same byte. It is not shown as a second value, `v[1]`.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    void run(T& v, unsigned char* raw, unsigned char* out) noexcept;
};
template<class T> void Box<T>::run(T& v, unsigned char* raw, unsigned char* out) noexcept {
    out[0] = 1;
}
int use(Box<int>& b, int& v, unsigned char* raw, unsigned char* out) noexcept {
    b.run(v, raw, out);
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
    ensures out[0] == 1u8;
} by {
    step_until(function.exit);
    have raw[0] == 5u8 by { rewrite(raw, (&v as (uint8*)) + 8); close(); }
    close();
}
```

```expect
fail: could not establish `load<uint8>(byte_offset(&v, 8) as (uint8 *)) == 5`
```
