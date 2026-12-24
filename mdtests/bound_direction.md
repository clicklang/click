# A range proof uses the laws once at an arbitrary type and specializes to Direction

```click
import click::integer;

function least() -> Integer { -1 }
function greatest() -> Integer { 1 }
function clip(n: Integer, l: Integer, h: Integer) -> Integer {
    if n < l { l } else { if n > h { h } else { n } }
}

theorem clip_inside(n: Integer, l: Integer, h: Integer) {
    requires l <= n;
    requires n <= h;
    ensures clip(n, l, h) == n by {
        reveal(clip(n, l, h));
        have not (n < l) by { close(); }
        have not (n > h) by { close(); }
        have (if n > h { h } else { n }) == n by { close(); }
        have (if n < l { l } else { if n > h { h } else { n } }) ==
            (if n > h { h } else { n }) by { close(); }
        close();
    }
}

bound IntRange<T> {
    function lo() -> Integer;
    function hi() -> Integer;
    function value(x: T) -> Integer;
    function clamp(n: Integer) -> T;

    law limits() {
        ensures lo() <= hi();
    }
    law read(n: Integer) {
        ensures value(clamp(n)) == clip(n, lo(), hi());
    }
    law rebuild(x: T) {
        ensures clamp(value(x)) == x;
    }
}

spec enum Direction {
    Backward,
    Still,
    Forward,
}

function displacement(d: Direction) -> Integer {
    match d {
        Direction::Backward => -1,
        Direction::Still => 0,
        Direction::Forward => 1,
    }
}

function select_direction(n: Integer) -> Direction {
    if n < 0 { Direction::Backward } else {
        if n == 0 { Direction::Still } else { Direction::Forward }
    }
}

theorem direction_roundtrip(n: Integer) {
    requires -1 <= n;
    requires n <= 1;
    ensures displacement(select_direction(n)) == n by {
        if n < 0 {
            have n == -1 by { close(); }
            rewrite(n, (-1 : Integer));
            reveal(select_direction(-1));
            rewrite(select_direction(-1), Direction::Backward);
            reveal(displacement(Direction::Backward));
            close();
        } else {
            if n == 0 {
                rewrite(n, (0 : Integer));
                reveal(select_direction(0));
                rewrite(select_direction(0), Direction::Still);
                reveal(displacement(Direction::Still));
                close();
            } else {
                have 0 < n by { apply(integer::lt_of_le_of_ne(0, n)); }
                have 1 <= n by { apply(integer::add_one_le_of_lt(0, n)); }
                have n == 1 by { close(); }
                rewrite(n, (1 : Integer));
                reveal(select_direction(1));
                rewrite(select_direction(1), Direction::Forward);
                reveal(displacement(Direction::Forward));
                close();
            }
        }
    }
}

// A distinct obligation. Reading a code and reconstructing an element
// must give the original element, even if the model has several fields.
theorem direction_rebuild(d: Direction) {
    ensures select_direction(displacement(d)) == d by {
        match d {
            Direction::Backward => {
                rewrite(d, Direction::Backward);
                reveal(displacement(Direction::Backward));
                rewrite(displacement(Direction::Backward), (-1 : Integer));
                reveal(select_direction(-1));
                close();
            }
            Direction::Still => {
                rewrite(d, Direction::Still);
                reveal(displacement(Direction::Still));
                rewrite(displacement(Direction::Still), (0 : Integer));
                reveal(select_direction(0));
                close();
            }
            Direction::Forward => {
                rewrite(d, Direction::Forward);
                reveal(displacement(Direction::Forward));
                rewrite(displacement(Direction::Forward), (1 : Integer));
                reveal(select_direction(1));
                close();
            }
        }
    }
}

theorem clamp_base(n: Integer) {
    ensures displacement(select_direction(n)) ==
        (if n < -1 { (-1 : Integer) } else { if n > 1 { (1 : Integer) } else { n } }) by {
        if n < -1 {
            have n < 0 by { close(); }
            reveal(select_direction(n));
            have select_direction(n) == Direction::Backward by { close(); }
            rewrite(select_direction(n), Direction::Backward);
            reveal(displacement(Direction::Backward));
            close();
        } else {
            if n > 1 {
                have not (n < 0) by { close(); }
                have n != 0 by { close(); }
                have not (n == 0) by { close(); }
                reveal(select_direction(n));
                have (if n == 0 { Direction::Still } else { Direction::Forward })
                    == Direction::Forward by { close(); }
                have select_direction(n) ==
                    (if n == 0 { Direction::Still } else { Direction::Forward }) by { close(); }
                have select_direction(n) == Direction::Forward by { close(); }
                rewrite(select_direction(n), Direction::Forward);
                reveal(displacement(Direction::Forward));
                close();
            } else {
                apply(direction_roundtrip(n));
                close();
            }
        }
    }
}

theorem direction_limits() {
    ensures least() <= greatest() by { reveal(least()); reveal(greatest()); close(); }
}
theorem direction_clamp(n: Integer) {
    ensures displacement(select_direction(n)) == clip(n, least(), greatest()) by {
        reveal(least());
        reveal(greatest());
        rewrite(least(), (-1 : Integer));
        rewrite(greatest(), (1 : Integer));
        reveal(clip(n, -1, 1));
        apply(clamp_base(n));
        close();
    }
}

theorem clip_range(x: Integer, l: Integer, h: Integer) {
    requires l <= h;
    ensures l <= clip(x, l, h) by {
        reveal(clip(x, l, h));
        if x < l { close(); } else {
            if x > h { close(); } else { close(); }
        }
    }
    ensures clip(x, l, h) <= h by {
        reveal(clip(x, l, h));
        if x < l { close(); } else {
            if x > h { close(); } else { close(); }
        }
    }
}

instance IntRange<Direction> {
    function lo = least;
    function hi = greatest;
    function value = displacement;
    function clamp = select_direction;

    law limits = direction_limits;
    law read = direction_clamp;
    law rebuild = direction_rebuild;
}

theorem range<T: IntRange>(x: T) {
    ensures IntRange::lo<T>() <= IntRange::value(x) by {
        apply(IntRange::limits<T>());
        apply(IntRange::rebuild(x));
        apply(IntRange::read<T>(IntRange::value(x)));
        apply(clip_range(IntRange::value(x), IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
    ensures IntRange::value(x) <= IntRange::hi<T>() by {
        apply(IntRange::limits<T>());
        apply(IntRange::rebuild<T>(x));
        apply(IntRange::read<T>(IntRange::value(x)));
        apply(clip_range(IntRange::value(x), IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}

theorem next_increases<T: IntRange>(x: T) {
    let n: Integer = IntRange::value(x);
    requires n < IntRange::hi<T>();
    ensures IntRange::value(IntRange::clamp<T>(n + 1)) > n by {
        apply(range<T>(x));
        have IntRange::lo<T>() <= n + 1;
        have n + 1 <= IntRange::hi<T>();
        apply(IntRange::read<T>(n + 1));
        apply(clip_inside(n + 1, IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}

theorem progress() {
    ensures displacement(select_direction(displacement(Direction::Still) + 1)) >
            displacement(Direction::Still) by {
        reveal(displacement(Direction::Still));
        reveal(greatest());
        have displacement(Direction::Still) < greatest();
        apply(next_increases<Direction>(Direction::Still));
        close();
    }
}
```

```expect
pass
```
