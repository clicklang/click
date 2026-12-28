# Rewriting an algebraic branch can leave just the common value

```click
theorem equal_arms(x: Integer, y: Option<Integer>) {
    requires y == Option<Integer>::None;
    ensures (if x < 0 { Option<Integer>::None } else { y }) == Option<Integer>::None by {
        rewrite(y, Option<Integer>::None);
        close();
    }
    ensures Option<Option<Integer>>::Some(if x < 0 { Option<Integer>::None } else { y }) ==
        Option<Option<Integer>>::Some(Option<Integer>::None) by {
        rewrite(y, Option<Integer>::None);
        close();
    }
}
```

```expect
pass
```
