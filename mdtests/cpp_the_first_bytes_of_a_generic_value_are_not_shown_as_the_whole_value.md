# The first bytes of a generic value are not shown as the whole value

`memory(v)` is all `sizeof(T)` bytes of `v`. A goal about its first eight bytes
is shown as those bytes.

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
    have separate(memory((&v as (uint8*))[0..8]), memory((&v as (uint8*))[7..8])) by { close(); }
    close();
}
```

```expect
fail: goal: separate(memory(((char *)&v)[0..8]), memory(((char *)&v)[7]))
```
