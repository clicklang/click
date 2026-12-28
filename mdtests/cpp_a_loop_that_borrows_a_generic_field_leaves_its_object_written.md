# A loop that borrows a generic field leaves its object written

The loop holds `first` alone and the rest of the object stays outside it. Both
are written, so `whole` gets a written object after the loop.

```cpp filename=pair.cpp function=use profile=normal_only templates=Pair<T>
template<class T> struct Pair {
    T first;
    T second;

    void whole() noexcept { return; }

    void run(int n, T v) noexcept {
        int i = 0;
        while (i < n) { i = i + 1; }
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
