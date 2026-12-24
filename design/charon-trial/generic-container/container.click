import click::integer;
verifying "stack.rs";

// Each link stores its address and the child's two model fields.
// Clients use only the sequence of elements, top first.
spec enum Chain<P, T> {
    Nil,
    Cons(P, T, List<T>, Chain<P, T>),
}

resource nodes<T: Copy>(link: Option<Box<generic_container::Node<T>>>) {
    field values: List<T>;
    field chain: Chain<Box<generic_container::Node<T>>, T>;
    match chain {
        Chain::Nil => {
            fact link == Option<Box<generic_container::Node<T>>>::None;
            fact values == List<T>::Nil;
        },
        Chain::Cons(p, v, rest, links) => {
            owns allocation(p, sizeof(generic_container::Node<T>));
            owns *p;
            owns tail: nodes<T>(p.next);
            fact link == Option<Box<generic_container::Node<T>>>::Some(p);
            fact p != 0;
            fact p.value == v;
            fact values == List::Cons(v, rest);
            fact tail.values == rest;
            fact tail.chain == links;
        },
    }
}

function first<T>(xs: List<T>) -> Option<T> {
    match xs {
        List::Nil => Option<T>::None,
        List::Cons(v, rest) => Option<T>::Some(v),
    }
}

function rest<T>(xs: List<T>) -> List<T> {
    match xs {
        List::Nil => List<T>::Nil,
        List::Cons(v, tail) => tail,
    }
}

function length<T>(xs: List<T>) -> Integer
    decreases xs
{
    match xs {
        List::Nil => 0,
        List::Cons(v, rest) => length(rest) + 1,
    }
}

theorem length_nonnegative<T>(xs: List<T>) {
    ensures length(xs) >= 0 by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(length(List<T>::Nil));
                rewrite(length(List<T>::Nil), (0 : Integer));
                close();
            }
            List::Cons(value, rest) => {
                apply(ih(rest));
                reveal(length(List<T>::Cons(value, rest)));
                rewrite(length(List<T>::Cons(value, rest)), ((length(rest) + 1) : Integer));
                deduce(length(rest) >= 0);
            }
        }
    }
}

// The compiler's drop of a node drops its `next` box, which drops that
// node in turn and frees it; the node's value, of the abstract `T`, has no
// drop at the scalar types the stack is used at.
impl<T> Destruct for generic_container::Node<T> {
    fn drop_glue(&mut self) {
        owns self.value;
        owns self.next;
        consumes rest: nodes<T>(self.next);
        decreases rest;
    } by {
        match rest.chain {
            Chain::Nil => {
                let {} = unfold(rest);
                step_until(function.exit);
            }
            Chain::Cons(ptr, v, tail_values, tail_nodes) => {
                let { tail: tail } = unfold(rest);
                step_until(function.exit);
            }
        }
    }
}

// A stack's drop drops its head.
impl<T> Destruct for generic_container::Stack<T> {
    fn drop_glue(&mut self) {
        owns self.head;
        owns self.len;
        consumes rest: nodes<T>(self.head);
    } by {
        match rest.chain {
            Chain::Nil => {
                let {} = unfold(rest);
                step_until(function.exit);
            }
            Chain::Cons(ptr, v, tail_values, tail_nodes) => {
                let { tail: tail } = unfold(rest);
                step_until(function.exit);
            }
        }
    }
}

// Each method is verified once for every `T`; `len` is the list's length.
impl<T> generic_container::Stack<T> {
    fn new() -> generic_container::Stack<T> {
        produces after: nodes<T>(result.head);
        ensures after.values == List<T>::Nil;
        ensures result.len == 0usize;
        ensures to_integer(result.len) == length(after.values);
    } by {
        step_until(function.exit);
        let after = fold(nodes<T>(result.head), {
            values: List<T>::Nil,
            chain: Chain<Box<generic_container::Node<T>>, T>::Nil
        });
        reveal(length(List<T>::Nil));
    }

    fn push(&mut self, value: T) {
        owns self.head;
        owns self.len;
        consumes before: nodes<T>(self.head);
        produces after: nodes<T>(self.head);
        requires to_integer(self.len) == length(before.values);
        requires self.len < 18446744073709551615usize;
        ensures after.values == List::Cons(value, old(before.values));
        ensures to_integer(self.len) == length(after.values);
    } by {
        step_until(function.exit);
        have self.head == Option<Box<generic_container::Node<T>>>::Some(statement(1).call(0).result);
        let after = fold(nodes<T>(self.head), {
            values: List::Cons(value, old(before.values)),
            chain: Chain::Cons(statement(1).call(0).result, value, old(before.values), old(before.chain)),
            tail: before
        });
        reveal(length(List::Cons(value, old(before.values))));
        have to_integer(old(self.len) + 1u64) == to_integer(old(self.len)) + to_integer(1u64);
        close();
    }

    fn pop(&mut self) -> Option<T> {
        owns self.head;
        owns self.len;
        consumes before: nodes<T>(self.head);
        produces after: nodes<T>(self.head);
        requires to_integer(self.len) == length(before.values);
        ensures result == first(old(before.values));
        ensures after.values == rest(old(before.values));
        ensures to_integer(self.len) == length(after.values);
    } by {
        match before.chain {
            Chain::Nil => {
                let {} = unfold(before);
                step_until(function.exit);
                let after = fold(nodes<T>(self.head), {
                    values: List<T>::Nil,
                    chain: Chain<Box<generic_container::Node<T>>, T>::Nil
                });
                reveal(first(List<T>::Nil));
                reveal(rest(List<T>::Nil));
            }
            Chain::Cons(ptr, v, tail_values, tail_nodes) => {
                let { tail: tail } = unfold(before);
                have separate(memory(*ptr), memory(self.head));
                reveal(length(List::Cons(v, tail_values)));
                apply(length_nonnegative(tail_values));
                have to_integer(self.len) >= 1 by deduce(
                    to_integer(self.len) == length(List::Cons(v, tail_values)),
                    length(List::Cons(v, tail_values)) == length(tail_values) + 1,
                    length(tail_values) >= 0
                );
                reveal(first(List::Cons(v, tail_values)));
                reveal(rest(List::Cons(v, tail_values)));
                step_until(function.exit);
                match tail_nodes {
                    Chain::Nil => {
                        finish();
                        let {} = unfold(tail);
                        let after = fold(nodes<T>(self.head), {
                            values: List<T>::Nil,
                            chain: Chain<Box<generic_container::Node<T>>, T>::Nil
                        });
                        have to_integer(old(self.len) - 1u64) == to_integer(old(self.len)) - to_integer(1u64);
                        reveal(length(List<T>::Nil));
                        have to_integer(old(self.len) - 1u64) == 0 by deduce(
                            to_integer(old(self.len) - 1u64) == to_integer(old(self.len)) - 1,
                            to_integer(old(self.len)) == length(List::Cons(v, List<T>::Nil)),
                            length(List::Cons(v, List<T>::Nil)) == length(List<T>::Nil) + 1,
                            length(List<T>::Nil) == 0
                        );
                    }
                    Chain::Cons(next_ptr, w, more, next_nodes) => {
                        finish();
                        let { tail: next } = unfold(tail);
                        let after = fold(nodes<T>(self.head), {
                            values: List::Cons(w, more),
                            chain: Chain::Cons(next_ptr, w, more, next_nodes),
                            tail: next
                        });
                        have to_integer(old(self.len) - 1u64) == to_integer(old(self.len)) - to_integer(1u64);
                        have to_integer(old(self.len) - 1u64) == length(List::Cons(w, more)) by deduce(
                            to_integer(old(self.len) - 1u64) == to_integer(old(self.len)) - 1,
                            to_integer(old(self.len)) == length(List::Cons(v, List::Cons(w, more))),
                            length(List::Cons(v, List::Cons(w, more))) == length(List::Cons(w, more)) + 1
                        );
                    }
                }
            }
        }
    }

    fn size(&self) -> usize {
        views self.head;
        views self.len;
        owns list: nodes<T>(self.head);
        requires to_integer(self.len) == length(list.values);
        ensures to_integer(result) == length(old(list.values));
        ensures list.values == old(list.values);
    }
}

// A value pushed onto a new stack is the one popped, and the stack's drop
// frees what is left.
fn generic_container::round_trip(x: u32) -> Option<u32> {
    ensures result == Option<u32>::Some(x);
} by {
    step_until(statement(0).call(0).entry);
    let { after: empty } = step(generic_container::Stack::<u32>::new);
    step_until(statement(1).call(0).entry);
    let { after: pushed } = step(generic_container::Stack::<u32>::push, { before: empty });
    step_until(statement(2).call(0).entry);
    let { after: remaining } = step(generic_container::Stack::<u32>::pop, { before: pushed });
    step_until(function.exit);
    reveal(first(List::Cons(x, List<u32>::Nil)));
}

// One layer of `first` and `rest` on a list whose tail is abstract.
theorem first_cons<T>(v: T, xs: List<T>) {
    ensures first(List::Cons(v, xs)) == Option<T>::Some(v) by {
        reveal(first(List::Cons(v, xs)));
        rewrite(first(List::Cons(v, xs)), Option<T>::Some(v));
        close();
    }
}

theorem rest_cons<T>(v: T, xs: List<T>) {
    ensures rest(List::Cons(v, xs)) == xs by {
        reveal(rest(List::Cons(v, xs)));
        rewrite(rest(List::Cons(v, xs)), xs);
        close();
    }
}

// Every container holds a list of values, top first, and its size.
trait generic_container::Container<T> {
    function items(self) -> List<T>;
    function size(self) -> usize;
    fn put(&mut self, value: T) {
        requires to_integer(size(self)) == length(items(self));
        requires size(self) < 18446744073709551615usize;
        ensures items(self) == List::Cons(value, old(items(self)));
        ensures to_integer(size(self)) == length(items(self));
    }
    fn take(&mut self) -> Option<T> {
        requires to_integer(size(self)) == length(items(self));
        ensures result == first(old(items(self)));
        ensures items(self) == rest(old(items(self)));
        ensures to_integer(size(self)) == length(items(self));
    }
    fn count(&self) -> usize {
        requires to_integer(size(self)) == length(items(self));
        ensures result == size(self);
    }
}

// The stack is a container for every `T`: its list is the nodes resource
// it holds beside the struct.
impl<T> generic_container::Container<T> for generic_container::Stack<T> {
    resource state: nodes<T>(self.head);
    function items(self) -> List<T> { state.values }
    function size(self) -> usize { self.len }
    fn put(&mut self, value: T) {
    }
    fn take(&mut self) -> Option<T> {
    }
    fn count(&self) -> usize {
    } by {
        have separate(state, memory(*self)) by close();
        step_until(function.exit);
    }
}

// Through any container of `u32`: what is put is what is taken, and the
// list is as it was. The proof names the object's state, `items(container)`,
// as the clauses do.
fn generic_container::round_trip_dyn(container: &mut dyn generic_container::Container<u32>, x: u32) -> Option<u32> {
    requires to_integer(size(container)) == length(items(container));
    requires size(container) < 18446744073709551615usize;
    ensures result == Option<u32>::Some(x);
    ensures items(container) == old(items(container));
} by {
    step_until(function.exit);
    apply(first_cons(x, old(items(container))));
    apply(rest_cons(x, old(items(container))));
    close();
}

// A new stack lent as a container returns what was put.
fn generic_container::through_dyn(x: u32) -> Option<u32> {
    ensures result == Option<u32>::Some(x);
} by {
    step_until(statement(0).call(0).entry);
    let { after: empty } = step(generic_container::Stack::<u32>::new);
    step_until(statement(1).call(0).argument(0).binding.entry);
    let { object_resource(): packed } = step(statement(1).call(0).argument(0).binding, { state: empty });
    have packed.size == 0u64 by close();
    have packed.items == List<u32>::Nil by close();
    step_until(function.exit);
}
