# An exact addition must pay the upper bound even when only the checked value is used

```click
import click::range;

theorem overflow() {
    let x: int8 = 127;
    let y: int8 = 1;
    ensures range::checked_add(x, y) == Option<int8>::Some(range::saturating_add(x, y)) by {
        reveal(IntRange::lo<int8>());
        reveal(IntRange::hi<int8>());
        apply(range::exact_add(x, y));
        close();
    }
}
```

```expect
fail: requirement
```
