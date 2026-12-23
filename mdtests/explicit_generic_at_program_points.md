# A C alias and its underlying type select one instance at a saved state

```c filename=main.c
typedef long long wide;
wide copy(wide x) { return x; }
```

```click
verifying "main.c";

function identity<T>(value: T) -> T { value }

theorem specific<T>(x: T) {
    ensures identity<T>(x) == x by {
        reveal(identity<T>(x));
        close();
    }
}

wide copy(wide x) {
    ensures result == old(identity<int64_t>(x)) by {
        step_until(function.exit);
        reveal(old(identity<long>(x)));
        close();
    }
    ensures result == identity<int64>(x) by {
        step_until(function.exit);
        apply(specific<long long>(x));
        close();
    }
    ensures identity<long long>(x) == x by {
        step_until(function.exit);
        reveal(at(function.entry, identity<int64>(x)));
        close();
    }
}
```

```expect
pass
```
