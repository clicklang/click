# Exclusion requires evidence that the parts overlap

```click
import click::separation;
theorem exclusive(A: Resource, B: Resource, X: Resource, Y: Resource) {
    requires separate(A, B);
    ensures (contains(A, X) and contains(B, Y)) implies false by {
        apply(separation::separate_exclude(A, B, X, Y));
        close();
    }
}

```

```expect
fail: has an unproved obligation: `not separate(X, Y)`
```
