# generic pure functions and predicates over algebraic datatypes

Logical declarations use Rust-like type parameters. Call sites infer concrete
arguments from their values, while constructors continue to state their
concrete datatype application explicitly.

```c filename=algebraic_generic_functions.c
int32 passthrough(int32 value) {
    return value;
}
```

```click
verifying "algebraic_generic_functions.c";

spec enum TestList<T> {
    Nil,
    Cons(T, TestList<T>),
}

function example_list_length<T>(xs: TestList<T>) -> int32
    decreases xs
{
    match xs {
        TestList::Nil => 0,
        TestList::Cons(head, tail) => 1 + example_list_length(tail),
    }
}

function append<T>(xs: TestList<T>, ys: TestList<T>) -> TestList<T>
    decreases xs
{
    match xs {
        TestList::Nil => ys,
        TestList::Cons(head, tail) => TestList<T>::Cons(head, append(tail, ys)),
    }
}

function identity<T>(value: T) -> T {
    value
}

function head_or<T>(xs: TestList<T>, fallback: T) -> T {
    match xs {
        TestList::Nil => fallback,
        TestList::Cons(head, tail) => head,
    }
}

predicate is_empty<T>(xs: TestList<T>) {
    xs == TestList<T>::Nil
}

predicate same<T>(left: T, right: T) {
    left == right
}

theorem generic_list_instances(
    value: int32,
    tail: TestList<int32>,
    ys: TestList<int32>
) {
    ensures example_list_length(TestList<int32>::Nil) == 0 by {
        reveal(example_list_length(TestList<int32>::Nil));
        close();
    }
    ensures append(TestList<int32>::Cons(value, tail), ys)
        == TestList<int32>::Cons(value, append(tail, ys)) by {
        reveal(append(TestList<int32>::Cons(value, tail), ys));
        close();
    }
    ensures is_empty(TestList<int32>::Nil) by {
        reveal(is_empty(TestList<int32>::Nil));
        close();
    }
    ensures identity<int32>(7) == 7 by {
        reveal(identity<int32>(7));
        close();
    }
    ensures head_or(TestList<int32>::Cons(value, tail), 0) == value by {
        reveal(head_or(TestList<int32>::Cons(value, tail), 0));
        close();
    }
    ensures same(value, value) by {
        reveal(same(value, value));
        close();
    }
}

int32 passthrough(int32 value) {
    ensures result == identity(value);
} by {
    reveal(identity(value));
    step();
    close();
}
```

```expect
pass
```
