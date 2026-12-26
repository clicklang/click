# Bytes written over a generic value are lent as written

`T` may be a padded struct, so a stored `T` does not have every byte written.
`memset` writes each byte of it after that, and says so in its contract.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
extern "C" void* memset(void* p, int c, unsigned long n) noexcept;
int look(const unsigned char* p) noexcept;

template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw) noexcept {
        v = value;
        memset(raw, 0, 4);
        look(raw);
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

extern void* memset(void* p, int c, unsigned long n) {
    consumes uninitialized((p as (uint8*))[0..n]);
    produces (p as (uint8*))[0..n];
    ensures result == p;
}

extern int look(const uint8* p) {
    views p[0..4];
    ensures 0 == 0;
}

template<class T> void Box<T>::run(T& v, unsigned char* raw) {
    requires sizeof(T) == 4;
    requires raw == (&v as (uint8*));
    owns v;
    views this->value;
    ensures 0 == 0;
}

int use(Box<int>& b, int& v, uint8* raw) {
    requires raw == (&v as (uint8*));
    owns v;
    views b.value;
    ensures 0 == 0;
}
```

```expect
pass
```
