# A cyclic comparison has no proof of transitivity

```click
bound Strict<K> {
    function lt(a: K, b: K) -> Bool;
    law transitive(a: K, b: K, c: K) {
        requires lt(a, b);
        requires lt(b, c);
        ensures lt(a, c);
    }
}

function beats(a: int32, b: int32) -> Bool {
    if a == 0 { b == 1 } else {
        if a == 1 { b == 2 } else { b == 0 }
    }
}

theorem counterexample() {
    ensures beats(0, 1) by { reveal(beats(0, 1)); close(); }
    ensures beats(1, 2) by { reveal(beats(1, 2)); close(); }
    ensures not beats(0, 2) by { reveal(beats(0, 2)); close(); }
}

theorem transitive(a: int32, b: int32, c: int32) {
    requires beats(a, b);
    requires beats(b, c);
    ensures beats(a, c) by {
        reveal(beats(a, b));
        reveal(beats(b, c));
        reveal(beats(a, c));
        close();
    }
}

instance Strict<int32> {
    function lt = beats;
    law transitive = transitive;
}
```

```expect
fail: beats(a, c)
```
