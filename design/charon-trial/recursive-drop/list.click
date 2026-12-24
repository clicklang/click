verifying "list.rs";

// Each link stores its address and the child's two model fields.
// Clients use only the sequence of elements, top first.
spec enum Chain<P, T> {
    Nil,
    Cons(P, T, List<T>, Chain<P, T>),
}

resource nodes(link: Option<Box<recursive_drop::Node>>) {
    field values: List<u32>;
    field chain: Chain<Box<recursive_drop::Node>, u32>;
    match chain {
        Chain::Nil => {
            fact link == Option<Box<recursive_drop::Node>>::None;
            fact values == List<u32>::Nil;
        },
        Chain::Cons(p, v, rest, links) => {
            owns allocation(p, sizeof(recursive_drop::Node));
            owns *p;
            owns tail: nodes(p.next);
            fact link == Option<Box<recursive_drop::Node>>::Some(p);
            fact p != 0;
            fact p.value == v;
            fact values == List::Cons(v, rest);
            fact tail.values == rest;
            fact tail.chain == links;
        },
    }
}

function first(xs: List<u32>) -> Option<u32> {
    match xs {
        List::Nil => Option<u32>::None,
        List::Cons(v, rest) => Option<u32>::Some(v),
    }
}

function rest(xs: List<u32>) -> List<u32> {
    match xs {
        List::Nil => List<u32>::Nil,
        List::Cons(v, tail) => tail,
    }
}

// The compiler's drop of a node drops its `next` box, which drops that
// node in turn and frees it: every node after this one is freed.
impl Destruct for recursive_drop::Node {
    fn drop_glue(&mut self) {
        owns self.value;
        owns self.next;
        consumes rest: nodes(self.next);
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

impl recursive_drop::Stack {
    // The returned stack's resource is over the struct the caller receives.
    fn new() -> recursive_drop::Stack {
        produces after: nodes(result.head);
        ensures after.values == List<u32>::Nil;
    } by {
        step_until(function.exit);
        let after = fold(nodes(result.head), {
            values: List<u32>::Nil,
            chain: Chain<Box<recursive_drop::Node>, u32>::Nil
        });
    }

    fn push(&mut self, value: u32) {
        owns self.head;
        consumes before: nodes(self.head);
        produces after: nodes(self.head);
        ensures after.values == List::Cons(value, old(before.values));
    } by {
        step_until(function.exit);
        have self.head == Option<Box<recursive_drop::Node>>::Some(statement(1).call(0).result);
        let after = fold(nodes(self.head), {
            values: List::Cons(value, old(before.values)),
            chain: Chain::Cons(statement(1).call(0).result, value, old(before.values), old(before.chain)),
            tail: before
        });
    }

    // `self.head.take()?` returns `None` from an empty stack; otherwise the
    // head node's `next` becomes the head and the node is freed.
    fn pop(&mut self) -> Option<u32> {
        owns self.head;
        consumes before: nodes(self.head);
        produces after: nodes(self.head);
        ensures result == first(old(before.values));
        ensures after.values == rest(old(before.values));
    } by {
        match before.chain {
            Chain::Nil => {
                let {} = unfold(before);
                step_until(function.exit);
                let after = fold(nodes(self.head), {
                    values: List<u32>::Nil,
                    chain: Chain<Box<recursive_drop::Node>, u32>::Nil
                });
                reveal(first(List<u32>::Nil));
                reveal(rest(List<u32>::Nil));
            }
            Chain::Cons(ptr, v, tail_values, tail_nodes) => {
                let { tail: tail } = unfold(before);
                step_until(function.exit);
                reveal(first(List::Cons(v, tail_values)));
                reveal(rest(List::Cons(v, tail_values)));
                match tail_nodes {
                    Chain::Nil => {
                        finish();
                        let {} = unfold(tail);
                        let after = fold(nodes(self.head), {
                            values: List<u32>::Nil,
                            chain: Chain<Box<recursive_drop::Node>, u32>::Nil
                        });
                    }
                    Chain::Cons(next_ptr, w, more, next_nodes) => {
                        finish();
                        let { tail: next } = unfold(tail);
                        let after = fold(nodes(self.head), {
                            values: List::Cons(w, more),
                            chain: Chain::Cons(next_ptr, w, more, next_nodes),
                            tail: next
                        });
                    }
                }
            }
        }
    }

    // Assigning `None` drops every node.
    fn clear(&mut self) {
        owns self.head;
        consumes before: nodes(self.head);
        ensures self.head == Option<Box<recursive_drop::Node>>::None;
    } by {
        match before.chain {
            Chain::Nil => {
                let {} = unfold(before);
                step_until(function.exit);
            }
            Chain::Cons(ptr, v, rest, tail_nodes) => {
                let { tail: tail } = unfold(before);
                step_until(function.exit);
            }
        }
    }
}

// A stack's drop drops its head.
impl Destruct for recursive_drop::Stack {
    fn drop_glue(&mut self) {
        owns self.head;
        consumes rest: nodes(self.head);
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

// The stack local is dropped at scope end, which hands the nodes `push`
// produced to its drop glue.
fn recursive_drop::pushed(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(0).call(0).entry);
    let { after: empty } = step(recursive_drop::Stack::new);
    step_until(statement(1).call(0).entry);
    let { after: pushed } = step(recursive_drop::Stack::push, { before: empty });
    step_until(function.exit);
}

// A value pushed onto a new stack is the one popped, and the stack's drop
// frees what is left.
fn recursive_drop::round_trip(x: u32) -> Option<u32> {
    ensures result == Option<u32>::Some(x);
} by {
    step_until(statement(0).call(0).entry);
    let { after: empty } = step(recursive_drop::Stack::new);
    step_until(statement(1).call(0).entry);
    let { after: pushed } = step(recursive_drop::Stack::push, { before: empty });
    step_until(statement(2).call(0).entry);
    let { after: remaining } = step(recursive_drop::Stack::pop, { before: pushed });
    step_until(function.exit);
    reveal(first(List::Cons(x, List<u32>::Nil)));
}
