# Abstract members retain their binder and select one implementation at a concrete type

```click
bound Labeled<T> {
    function value(x: T) -> Integer;
    function start() -> T;
}

bound Key<T> extends Labeled<T> {}

spec enum Direction { Backward, Still, Forward }

function displacement(d: Direction) -> Integer {
    match d {
        Direction::Backward => -1,
        Direction::Still => 0,
        Direction::Forward => 1,
    }
}

function stationary() -> Direction { Direction::Still }

instance Labeled<Direction> {
    function value = displacement;
    function start = stationary;
}

instance Key<Direction> {}

function first<T: Key>() -> Integer {
    Labeled::value(Labeled::start<T>())
}

theorem abstract_step<T: Key>() {
    ensures first<T>() == Labeled::value<T>(Labeled::start<T>()) by {
        reveal(first<T>());
        close();
    }
}

theorem concrete(x: Direction) {
    ensures Labeled::value(x) == displacement(x);
    ensures Labeled::start<Direction>() == stationary();
    ensures first<Direction>() == 0 by {
        apply(abstract_step<Direction>());
        have first<Direction>() == displacement(stationary());
        reveal(Labeled::start<Direction>());
        have stationary() == Direction::Still;
        rewrite(first<Direction>(), displacement(stationary()));
        rewrite(stationary(), Direction::Still);
        reveal(Labeled::value(Direction::Still));
        close();
    }
}
```

```expect
pass
```
