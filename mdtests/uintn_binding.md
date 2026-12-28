# A generic calculation keeps the selected domain across a binding

```click
function first<A>(x: A, y: A) -> A { x }

function flip<T: uintn>(x: T) -> T {
    let same: T = x;
    -same
}
function choose<T: uintn>(x: T, y: T) -> T {
    if x < y { x - 1 } else { y * 2 }
}

theorem moved<T: uintn>(x: T, y: T) {
    let sum: T = x + y;
    let exact: Integer = x + y;
    let result_word: T = flip(x);
    ensures result_word == flip(x);
    ensures type_of(sum) == type(T);
    ensures type_of(first(x, 1)) == type(T);
    ensures type_of(first<T>(x + y, x)) == type(T);
    ensures type_of(first(x + y, x)) == type(T);
    ensures tag(pack(first(x + y, x))) == type(T);
    ensures type_of(exact) == type(Integer);
    ensures exact == to_integer(x) + to_integer(y);
    ensures tag(pack((x + y : T))) == type(T);
    ensures first(x + y, x) == first<T>(sum, x);
    ensures first(x, x + y) == first<T>(x, sum);
    ensures flip(x) == (0 - x : T) by {
        reveal(flip(x));
        close();
    }
}

theorem select() {
    ensures choose<uint8>(0, 1) == 255 by {
        reveal(choose<uint8>(0, 1));
        close();
    }
    ensures choose<uint16>(32768, 32768) == 0 by {
        reveal(choose<uint16>(32768, 32768));
        close();
    }
}
```

```expect
pass
```
