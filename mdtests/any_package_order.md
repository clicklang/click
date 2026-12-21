# The first matching typed pattern wins after substitution

```click
function choose<T: Packable>(a: any, witness: T) -> int32 {
    match a {
        pack<T>(first) => 1,
        pack<int32>(second) => 2,
        _ => 3,
    }
}

theorem ordered(i: int32, u: uint32) {
    ensures choose(pack(i), u) == 2 by {
        reveal(choose(pack(i), u));
        close();
    }
    ensures choose(pack(i), i) == 1 by {
        reveal(choose(pack(i), i));
        close();
    }
    ensures choose(pack(u), i) == 3 by {
        reveal(choose(pack(u), i));
        close();
    }
}
```

```expect
pass
```
