# A call writes past the first bytes of a generic value

`v` is a whole `T`, here at least nine bytes long, and `poke` writes byte 8.
That the first eight bytes of `v` are apart from the written one says nothing
about the ninth, so `v` need not keep the value it was assigned. Counting a
`T` as eight bytes kept it.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
extern "C" void poke(unsigned char* p) noexcept;

template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw) noexcept {
        v = value;
        poke(raw);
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

extern void poke(uint8* p) {
    owns uninitialized(p[0..1]);
    ensures p[0] == 7u8;
}

template<class T> void Box<T>::run(T& v, unsigned char* raw) {
    requires sizeof(T) >= 9u64;
    requires raw == (&v as (uint8*)) + 8;
    owns v;
    views this->value;
    ensures v == old(this->value);
} by {
    have separate(memory((&v as (uint8*))[0..8]), memory(raw[0..1]));
    step_until(function.exit);
}
```

```expect
fail: `ensures v == old(this->value)` failed
```
