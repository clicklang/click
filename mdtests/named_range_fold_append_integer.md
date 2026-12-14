# Apply the library append law at an Integer endpoint

```click
function sum_to(hi: Integer) -> Integer {
    ((0 : Integer)..hi).fold(0, |acc, k| { acc + k })
}

theorem append_one(k: Integer) {
    requires k >= 0;
    ensures sum_to(k + 1) == sum_to(k) + k by {
        reveal(sum_to(k));
        reveal(sum_to(k + 1));
        apply(click::fold::integer_append(0, k, 0, |a: Integer, i: Integer| -> Integer { a + i }));
        close();
    }
}
```

```expect
pass
```
