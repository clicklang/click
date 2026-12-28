# A generic result retains Integer variables from the surrounding scope

```click
function amount<T: uintn>() -> Integer { (7 : Integer) }

function preserve<T: uintn>(x: T, amount: Integer) -> T { x }

theorem example<T: uintn>(x: T, n: Integer) {
    ensures preserve<T>(x, n + amount<T>()) == x by {
        reveal(preserve<T>(x, n + amount<T>()));
        close();
    }
}
```

```expect
pass
```
