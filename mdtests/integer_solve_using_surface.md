# Integer goals close by `deduce`

```click
theorem integer_solve_using_success(x: Integer) {
    ensures x + 1 > x by {
        deduce();
    }
}

theorem integer_constant_solve_using(x: Integer) {
    ensures 0 == 0 by {
        deduce();
    }
}
```

```expect
pass
```
