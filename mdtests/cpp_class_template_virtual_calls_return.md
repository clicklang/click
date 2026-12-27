# Two calls through a class template's virtual methods return

`Holder<T>::put` and `Holder<T>::get` have no bodies: a call to either runs
an override. `store` calls both on one holder, and no override calls back, so
it returns.

```cpp filename=holder.cpp function=store;through profile=normal_only templates=Holder<T>;Wrap<T>
template<class T> struct Holder {
    virtual void put(T x) noexcept = 0;
    virtual T get() const noexcept = 0;
};

template<class T> struct Wrap : Holder<T> {
    T value;
    void put(T x) noexcept override { value = x; }
    T get() const noexcept override { return value; }
};

int store(Holder<int>& holder, int x) noexcept {
    holder.put(x);
    return holder.get();
}

int through(Wrap<int>& wrap, int x) noexcept {
    return store(wrap, x);
}
```

```click
verifying "holder.cpp";

template<class T> class Holder<T> {
    function held(this) -> T;
}
template<class T> extern void Holder<T>::put(T x) {
    ensures held(this) == x;
}
template<class T> extern T Holder<T>::get() const {
    ensures result == held(this);
}
template<class T> class Wrap<T> : Holder<T> {
    function held(this) -> T { this->value }
}
template<class T> void Wrap<T>::put(T x) {
}
template<class T> T Wrap<T>::get() const {
}

int store(Holder<int>& holder, int x) {
    ensures result == x;
}

int through(Wrap<int>& wrap, int x) {
    owns wrap;
    ensures result == x;
}
```

```expect
pass
```
