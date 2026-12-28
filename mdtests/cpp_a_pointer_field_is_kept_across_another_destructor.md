# A pointer field is kept across another destructor

Both objects point at `value`. On each return path the destructor of
`second` returns ownership of that cell. The caller still owns the
fields of `first`, so its pointer still names `value` and its saved
integer still holds the entry value. The destructor of `first` can
therefore restore the original integer.

```cpp filename=restore_twice.cpp function=restore_twice profile=normal_only
struct Restore {
    int* p;
    int saved;

    explicit Restore(int* slot) noexcept : p(slot), saved(*slot) {
        *p = 7;
    }

    ~Restore() noexcept {
        *p = saved;
    }
};

int restore_twice(bool early, int& value) noexcept {
    Restore first(&value);
    Restore second(&value);
    if (early) {
        return value;
    }
    value = 9;
    return value;
}
```

```click
verifying "restore_twice.cpp";

Restore::Restore(int32* slot) {
    owns this->p;
    owns this->saved;
    owns slot[0..1];
    ensures this->p == slot;
    ensures this->saved == old(slot[0]);
    ensures slot[0] == 7;
}

Restore::~Restore() {
    requires separate(memory(*this), memory(this->p[0..1]));
    owns this->p;
    owns this->saved;
    owns this->p[0..1];
    ensures this->p == old(this->p);
    ensures this->saved == old(this->saved);
    ensures this->p[0] == old(this->saved);
}

int32 restore_twice(bool early, int32& value) {
    owns value;
    ensures early == true implies result == 7;
    ensures early == false implies result == 9;
    ensures value == old(value);
}
```

```expect
pass
```
