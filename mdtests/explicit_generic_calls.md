# Written types select the same instance as inference

```click
function identity<T>(x: T) -> T { x }
function first<T>(a: T, b: T) -> T { a }
function empty<T>() -> List<T> { List<T>::Nil }
function kind<T>() -> type { type(T) }

predicate same<T, U>() { type(T) == type(U) }
predicate matches_kind<T>(x: T) { type(T) == type(uint8) }

theorem hidden<T>() {
    ensures kind<T>() == type(T) by {
        reveal(kind<T>());
        close();
    }
}

theorem nested<T>() {
    ensures kind<List<T>>() == type(List<T>) by {
        apply(hidden<List<T>>());
        close();
    }
}

theorem chosen(x: uint32, a: uint8) {
    ensures identity<type>(type(uint32)) == identity(type(uint32));
    ensures identity<any>(pack(x)) == identity(pack(x));
    ensures identity<unsigned int>(x) == identity(x);
    ensures first<uint8>(1, a) == first(1, a);
    ensures first<uint8>(a, 1) == first(a, 1);
    ensures identity<List<uint32>>(List::Nil) == empty<uint32>() by {
        reveal(identity<List<uint32>>(List<uint32>::Nil));
        reveal(empty<uint32>());
        close();
    }
    ensures kind<List<uint32>>() == type(List<uint32>) by {
        apply(nested<uint32>());
        close();
    }
    ensures matches_kind<uint8>(1) by {
        reveal(matches_kind<uint8>(1));
        close();
    }
    ensures same<int, int32>() by {
        reveal(same<int, int32>());
        close();
    }
    ensures same<uint32, int32>() implies false by {
        intro() {
            reveal(same<uint32, int32>());
            close();
        }
    }
}
```

```expect
pass
```
