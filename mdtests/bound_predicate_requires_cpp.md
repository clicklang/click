# A predicate can select the contract of a qualified C++ function

```cpp filename=prog.cpp function=caller profile=normal_only
namespace task {
    int twice(int x) noexcept { return x + x; }
}
int caller(int x) noexcept { return task::twice(x); }
```

```click
verifying "prog.cpp";

bound Access<T> { predicate permitted(n: T); }
instance Access<int32> { predicate permitted = requires(task::twice); }

int task::twice(int x) {
    requires x >= 0;
    requires x < 100;
    ensures result == x + x;
}
int caller(int x) {
    requires Access::permitted(x);
    ensures result == x + x;
} by {
    reveal(Access::permitted(x));
    step_until(function.exit);
}
```

```expect
pass
```
