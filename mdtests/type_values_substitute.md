# Quotation commutes with substitution

```click
function same_kind<T, U>(x: T, y: U) -> Bool {
    type(T) == type(U)
}

function quoted<T>(x: T) -> type {
    type(T)
}

theorem generic_identity<T>(x: T) {
    ensures quoted(x) == type(T) by {
        reveal(quoted(x));
        close();
    }
    ensures quoted(type(T)) == type(type) by {
        reveal(quoted(type(T)));
        close();
    }
}

function element_type<T>(xs: List<T>) -> type {
    type(T)
}

function nested<T>(x: T) -> type {
    element_type(List<List<T>>::Nil)
}

theorem instances(a: int32, b: uint32) {
    ensures same_kind(a, a) == true by {
        reveal(same_kind(a, a));
        close();
    }
    ensures same_kind(a, b) == false by {
        reveal(same_kind(a, b));
        close();
    }
}

theorem reverse_order(a: uint32, b: int32) {
    ensures same_kind(a, b) == false by {
        reveal(same_kind(a, b));
        close();
    }
    ensures same_kind(a, a) == true by {
        reveal(same_kind(a, a));
        close();
    }
    ensures nested(a) == type(List<uint32>) by {
        reveal(nested(a));
        reveal(element_type(List<List<uint32>>::Nil));
        close();
    }
}

theorem pointer_type<T, U>(x: T*, y: U*) {
    requires type(T) == type(U);
    ensures type(T*) == type(U*);
}

theorem injective<T, U>(x: T, y: U) {
    requires type(List<T>) == type(List<U>);
    ensures type(T) == type(U);
}

theorem congruent<T, U>(x: T, y: U) {
    requires type(T) == type(U);
    ensures type(List<T>) == type(List<U>);
    ensures type(List<T>) != type(int32);
}
```

```expect
pass
```
