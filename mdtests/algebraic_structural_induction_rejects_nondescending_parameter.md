# a generalized induction hypothesis still has to descend

Instantiating the other theorem parameters never relaxes the inducted
position: it must name a field this arm's pattern bound. Here the proof leaves
the inducted parameter itself in that position, which would assume the theorem
it is proving.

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
                    rewrite(list::length(List<int32>::Cons(head, a)), Nat::Succ(list::length(a)));
                    reveal(list::length(List<int32>::Cons(head, b)));
                    rewrite(list::length(List<int32>::Cons(head, b)), Nat::Succ(list::length(b)));
                    rewrite(list::length(a), list::length(b));
                    close();
                }
                apply(ih(xs, List<int32>::Cons(head, a), List<int32>::Cons(head, b)));
                reveal(rev_onto(List<int32>::Cons(head, tail), a));
                reveal(rev_onto(List<int32>::Cons(head, tail), b));
                close();
            }
        }
    }
}
```

```expect
fail: structural induction hypothesis expects an immediate recursive field
```
