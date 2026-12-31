# A loop that stores a generic value does not start with its bytes written

`memset` writes every byte of `v` before the loop, and the first pass lends
them. The store at the end of a pass may leave padding of a `T` unwritten, and
the next pass would lend that.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
extern "C" void* memset(void* p, int c, unsigned long n) noexcept;
int look(const unsigned char* p) noexcept;

template<class T> struct Box {
    T value;
    T other;
    void run(T& v, unsigned char* raw, int n) noexcept {
        v = value;
        memset(raw, 0, 4);
        int i = 0;
        while (i < n) {
            look(raw);
            v = value;
            i = i + 1;
        }
        return;
    }
};

int use(Box<int>& b, int& v, unsigned char* raw) noexcept {
    b.run(v, raw, 2);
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

template<class T> void Box<T>::run(T& v, unsigned char* raw, int n) {
    requires sizeof(T) == 4;
    requires raw == (&v as (uint8*));
    requires 0 <= n and n <= 5;
    owns v;
    views this->value;
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    loop {
        owns v;
        views this->value;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}

int use(Box<int>& b, int& v, uint8* raw) {
    requires raw == (&v as (uint8*));
    owns v;
    views b.value;
    ensures 0 == 0;
}
```

```expect
fail: the caller has not initialized every byte of it
```
