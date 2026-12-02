# Each joining proposition arm owes the interface

The current goal is true. The interface still has to hold in the other arm.
```click
theorem missing_interface_fact(n: int32) {
    ensures n == n by {
        if n == 0 ensuring { fact n == 0; } then {
        } else {
        }
        close();
    }
}
```
```expect
fail: could not establish
```
