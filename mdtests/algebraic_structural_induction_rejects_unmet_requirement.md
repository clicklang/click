# a generalized induction hypothesis carries the theorem's requirements

An instantiated hypothesis states the theorem at the given parameters, so the
theorem's `requires` clauses are checked at those parameters too. Here the
proof instantiates only one side of the transport, and the requirement
`list::length(Cons(head, a)) == list::length(b)` is not available.

```click
function rev_onto(xs: List<int32>, acc: List<int32>) -> List<int32>
    decreases xs
{
    match xs {
        List::Nil => acc,
        List::Cons(head, tail) => rev_onto(tail, List<int32>::Cons(head, acc)),
    }
}

theorem rev_onto_length_transport(xs: List<int32>, a: List<int32>, b: List<int32>) {
    requires list::length(a) == list::length(b);
    ensures list::length(rev_onto(xs, a)) == list::length(rev_onto(xs, b)) by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(rev_onto(List<int32>::Nil, a));
                reveal(rev_onto(List<int32>::Nil, b));
                close();
            }
            List::Cons(head, tail) => {
                have list::length(List<int32>::Cons(head, a))
                    == list::length(List<int32>::Cons(head, b)) by {
                    reveal(list::length(List<int32>::Cons(head, a)));
                    reveal(list::length(List<int32>::Cons(head, b)));
                    rewrite(list::length(List<int32>::Cons(head, a)), Nat::Succ(list::length(a)));
                    rewrite(list::length(List<int32>::Cons(head, b)), Nat::Succ(list::length(b)));
                    rewrite(list::length(a), list::length(b));
                    close();
                }
                apply(ih(tail, List<int32>::Cons(head, a), b));
                reveal(rev_onto(List<int32>::Cons(head, tail), a));
                reveal(rev_onto(List<int32>::Cons(head, tail), b));
                close();
            }
        }
    }
}
```

```expect
fail: induction premise is not exactly available
```
