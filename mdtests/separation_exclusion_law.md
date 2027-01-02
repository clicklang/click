# Overlapping children cannot occur together under separate roots

```click
import click::separation;
theorem exclusive(A: Resource, B: Resource, X: Resource, Y: Resource) {
    requires separate(A, B);
    requires not separate(X, Y);
    ensures (contains(A, X) and contains(B, Y)) implies false by {
        apply(separation::separate_exclude(A, B, X, Y));
        close();
    }
}

theorem guarded(A: Resource, B: Resource, X: Resource, Y: Resource, n: int32, m: int32) {
    requires separate(A, B);
    requires not separate(X, Y);
    requires n == 2 implies contains(A, X);
    requires m < 5 implies contains(B, Y);
    ensures not (n == 2 and m < 5) by close();
}
```

```expect
pass
```
