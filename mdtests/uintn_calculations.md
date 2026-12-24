# The return type fixes arithmetic at an arbitrary unsigned format

```click
function plus<T: uintn>(x: T, y: T) -> T { x + y }
function increment<T: uintn>(x: T) -> T { x + 1 }
function double<T: uintn>(x: T) -> T {
    let two: T = 2;
    two * x
}

theorem generic<U: uintn>(x: U) {
    let next: U = x + 1;
    ensures type_of(next) == type(U);
    ensures tag(pack(next)) == type(U);
    ensures increment(x) == next by {
        reveal(increment(x));
        close();
    }
    ensures plus(x, 1) == next by {
        reveal(plus(x, 1));
        close();
    }
    ensures plus(1, x) == (1 + x : U) by {
        reveal(plus<U>(1, x));
        close();
    }
    ensures double(x) == (2 * x : U) by {
        reveal(double(x));
        close();
    }
}

theorem concrete() {
    let x: uint8 = 255;
    let next: uint8 = x + 1;
    ensures increment(x) == 0 by {
        apply(generic(x));
        close();
    }
    ensures next == 0;
    ensures x + 1 == 256;
    ensures plus<uint16>(256, 1) == 257 by {
        reveal(plus<uint16>(256, 1));
        close();
    }
}
```

```expect
pass
```
