# Literal defaults reach the body of a generic predicate

An inferred predicate instance and its explicit spelling bind both values
as Integers. A caller's machine variable can have the same name as a
predicate parameter.

```click
predicate same<T>(a: T, b: T) { a == b }

predicate exact_tag<T: Packable>(v: T) { tag(pack(v)) == type(Integer) }

predicate same_integer(a: Integer, b: Integer) { a == b }

function echo_integer(x: Integer) -> Integer { x }

theorem instances(a: uint32, n: Integer) {
    let one = 1;
    ensures same(1, 1) by {
        reveal(same(1, 1));
        close();
    }
    ensures same<Integer>(n, n) by {
        reveal(same<Integer>(n, n));
        close();
    }
    ensures same(2147483647 + 1, 2147483648);
    ensures same(18446744073709551616, 18446744073709551616);
    ensures same(n + 0, n);
    ensures same<Integer>(n, n + 0);
    ensures same_integer(1, 1);
    ensures same_integer(1 + 2, 3);
    ensures same_integer(one + 1, 2);
    ensures echo_integer(1 + 2) == 3 by {
        reveal(echo_integer(1 + 2));
        close();
    }
    ensures exact_tag(1);
    ensures exact_tag(1 + 2);
    ensures same(a, a) by {
        reveal(same(a, a));
        close();
    }
}
```

```expect
pass
```
