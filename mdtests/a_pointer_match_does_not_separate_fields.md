# A pointer match does not separate fields

The same pointer can occupy both fields.

```click
spec enum Pair { Two(int32*, int32*) }

theorem separate(pair: Pair) {
    ensures (match pair { Pair::Two(p, q) => p })
         != (match pair { Pair::Two(p, q) => q });
}
```

```expect
fail: could not establish `match pair { Pair::Two(p, q) => p } != match pair { Pair::Two(p, q) => q }`
```
