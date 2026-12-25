# A predicate of a sum with a match operand is looked up

A premise states a predicate of a `uint64` computed from a `match`, and the
goal is the same predicate. Each theorem closes by that premise. Looking one
up once panicked, because the fact's hash needed a native value and these
words have none.

```click
import click::list;

predicate accepted(size: uint64) { size < 100u64 }

function rest(xs: List<uint64>) -> List<uint64> {
    match xs {
        List::Nil => List<uint64>::Nil,
        List::Cons(value, tail) => tail,
    }
}

theorem match_operand(xs: List<uint64>, n: uint64) {
    requires accepted(n + match xs { List::Nil => 0u64, List::Cons(value, tail) => value });
    ensures accepted(n + match xs { List::Nil => 0u64, List::Cons(value, tail) => value }) by {
        close();
    }
}

theorem complemented_match(xs: List<uint64>) {
    requires accepted(~(match xs { List::Nil => 0u64, List::Cons(value, tail) => value }));
    ensures accepted(~(match xs { List::Nil => 0u64, List::Cons(value, tail) => value })) by {
        close();
    }
}

theorem match_of_a_call(xs: List<uint64>) {
    requires accepted(match rest(xs) { List::Nil => 0u64, List::Cons(value, tail) => value });
    ensures accepted(match rest(xs) { List::Nil => 0u64, List::Cons(value, tail) => value }) by {
        close();
    }
}

theorem nested_match(xs: List<uint64>) {
    requires accepted(match xs {
        List::Nil => 0u64,
        List::Cons(value, tail) => match tail {
            List::Nil => 1u64,
            List::Cons(next, last) => next,
        },
    });
    ensures accepted(match xs {
        List::Nil => 0u64,
        List::Cons(value, tail) => match tail {
            List::Nil => 1u64,
            List::Cons(next, last) => next,
        },
    }) by {
        close();
    }
}
```

```expect
pass
```
