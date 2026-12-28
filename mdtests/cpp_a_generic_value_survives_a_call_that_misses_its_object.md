# A generic value survives a call that misses its object

`poke` writes one byte apart from the whole `Box<T>`. `value` lies inside the
box whatever the size of `T`, so it keeps its value across the call.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
extern "C" void poke(unsigned char* p) noexcept;

template<class T> struct Box {
    T value;
    T other;
    void run(unsigned char* raw) noexcept {
        poke(raw);
        return;
    }
};

int use(Box<int>& b, unsigned char* raw) noexcept {
    b.run(raw);
    return 1;
}
```

```click
verifying "box.cpp";

extern void poke(uint8* p) {
    owns p[0..1];
    ensures p[0] == 7u8;
}

template<class T> void Box<T>::run(unsigned char* raw) {
    owns *this;
    owns raw[0..1];
    ensures this->value == old(this->value);
} by {
    have separate(memory(*this), memory(raw[0..1]));
    step_until(function.exit);
}
```

```expect
pass
```
