# A rewritten match with a Boolean arm argument

```c filename=flag.c
void noop(void) {}
```

```click
verifying "flag.c";

spec enum T { Empty, Node(Bool, T) }

function set_flag(t: T, flag: Bool) -> T {
    match t {
        T::Empty => T::Empty,
        T::Node(previous, rest) => T::Node(flag, rest),
    }
}

function drop(t: T) -> T {
    match t {
        T::Empty => T::Empty,
        T::Node(flag, rest) => set_flag(rest, flag),
    }
}

theorem drop_single(t: T, flag: Bool) {
    requires t == T::Node(flag, T::Empty);
    ensures drop(t) == T::Empty by {
        reveal(drop(t));
        rewrite(drop(t), match t { T::Empty => T::Empty, T::Node(bit, rest) => set_flag(rest, bit) });
        close();
    }
}
```

```expect
pass
```
