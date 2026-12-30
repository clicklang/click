# A byte of a generic value is named by its offset

`v` and the value `q` points to are whole `T`s, here at least nine bytes long.
Click does not know what `&v + 1` or `p + 1` steps by, so facts about byte 8
name it by its byte offset.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T* q;
    int run(T& v, unsigned char* raw, unsigned char* far) noexcept {
        T* p = q;
        raw[0] = 1;
        far[0] = 2;
        return raw[0] + far[0];
    }
};

int use(Box<int>& b, int& v, unsigned char* raw, unsigned char* far) noexcept {
    return b.run(v, raw, far);
}
```

```click
verifying "box.cpp";

template<class T> int32 Box<T>::run(T& v, unsigned char* raw, unsigned char* far) {
    requires sizeof(T) >= 9u64;
    requires raw == (&v as (uint8*)) + 8;
    requires far == (this->q as (uint8*)) + 8;
    views this->q;
    owns v;
    owns far[0..1];
    ensures result == 3;
    ensures raw == byte_offset(&v, 8) as (uint8*);
} by {
    step();
    have far == byte_offset(p, 8) as (uint8*) by { close(); }
    step_until(function.exit);
}
```

```expect
pass
```
