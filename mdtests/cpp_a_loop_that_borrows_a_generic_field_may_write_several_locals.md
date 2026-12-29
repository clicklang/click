# A loop that borrows a generic field may write several locals

The loop holds `first`, a part of an object written in full, so `first` is
written at the head of every pass. Nothing the pass writes changes that.

```cpp filename=pair.cpp function=use profile=normal_only templates=Pair<T>
template<class T> struct Pair {
    T first;
    T second;

    void whole() noexcept { return; }

    void run(int n, T v) noexcept {
        int i = 0;
        int last = 0;
        while (i < n) { last = i; i = i + 1; }
        whole();
    }
};

int use(Pair<int>& p) noexcept { p.run(2, 1); return 1; }
```

```click
verifying "pair.cpp";

template<class T> void Pair<T>::whole() { owns *this; }
template<class T> void Pair<T>::run(int n, T v) {
    owns *this;
    requires 0 <= n and n <= 5;
} by {
    step();
    step();
    loop {
        owns this->first;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
int32 use(Pair<int>& p) { owns p; ensures result == 1; }
```

```expect
pass
```
