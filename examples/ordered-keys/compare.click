import "order.click";
verifying "compare.rs";

trait ordered_keys::Compare {
    function count(self) -> i32;

    fn cmp(&mut self, a: i32, b: i32) -> i32 {
        requires count(self) < 2147483647;
        ensures count(self) == old(count(self)) + 1;
        ensures result < 0 implies TotalOrder::lt(a, b);
        ensures TotalOrder::lt(a, b) implies result < 0;
        ensures result == 0 implies a == b;
        ensures result > 0 implies TotalOrder::lt(b, a);
    }

    fn before(&mut self, a: i32, b: i32) -> bool {
        requires count(self) < 2147483647;
        ensures count(self) == old(count(self)) + 1;
        ensures result implies TotalOrder::lt(a, b);
        ensures TotalOrder::lt(a, b) implies result;
    } by {
        step_until(function.exit);
    }
}

impl ordered_keys::Compare for ordered_keys::Counted {
    function count(self) -> i32 { self.calls }
    fn cmp(&mut self, a: i32, b: i32) -> i32 {
    } by {
        reveal(TotalOrder::lt(a, b));
        reveal(TotalOrder::lt(b, a));
    }
}

impl ordered_keys::Compare for ordered_keys::Direct {
    function count(self) -> i32 { self.seen }
    fn cmp(&mut self, a: i32, b: i32) -> i32 {
    } by {
        reveal(TotalOrder::lt(a, b));
        reveal(TotalOrder::lt(b, a));
    }
    fn before(&mut self, a: i32, b: i32) -> bool {
    } by {
        reveal(TotalOrder::lt(a, b));
    }
}

fn ordered_keys::precedes<C: ordered_keys::Compare>(cmp: &mut C, a: i32, b: i32) -> bool {
    requires count(cmp) < 2147483647;
    ensures count(cmp) == old(count(cmp)) + 1;
    ensures result implies TotalOrder::lt(a, b);
    ensures TotalOrder::lt(a, b) implies result;
}

fn ordered_keys::dynamic(cmp: &mut dyn ordered_keys::Compare, pivot: i32, target: i32) -> i32 {
    requires count(cmp) < 2147483647;
    ensures count(cmp) == old(count(cmp)) + 1;
    ensures result < 0 implies TotalOrder::lt(pivot, target);
    ensures result == 0 implies pivot == target;
    ensures result > 0 implies TotalOrder::lt(target, pivot);
    ensures forall (k: int32) {
        not TotalOrder::lt(pivot, k) and result < 0 implies k != target
    } by {
        step_until(function.exit);
        intro(earlier) {
            intro() {
                apply(result < 0 implies TotalOrder::lt(pivot, target));
                apply(prefix(earlier, pivot, target));
                close();
            }
        }
    }
}

fn ordered_keys::via_default(a: i32, b: i32) -> bool {
    ensures result implies TotalOrder::lt(a, b);
    ensures TotalOrder::lt(a, b) implies result;
} by {
    step_until(statement(1).call(0).argument(0).binding.entry);
    let { object_resource(): packed } = step(statement(1).call(0).argument(0).binding);
    have packed.count == 0;
    have packed.count < 2147483647;
    step_until(function.exit);
}

fn ordered_keys::via_override(a: i32, b: i32) -> bool {
    ensures result implies TotalOrder::lt(a, b);
    ensures TotalOrder::lt(a, b) implies result;
} by {
    step_until(statement(1).call(0).argument(0).binding.entry);
    let { object_resource(): packed } = step(statement(1).call(0).argument(0).binding);
    have packed.count == 0;
    have packed.count < 2147483647;
    step_until(function.exit);
}

fn ordered_keys::via_dyn(a: i32, b: i32) -> i32 {
    ensures result < 0 implies TotalOrder::lt(a, b);
    ensures result == 0 implies a == b;
    ensures result > 0 implies TotalOrder::lt(b, a);
} by {
    step_until(statement(1).call(0).argument(0).binding.entry);
    let { object_resource(): packed } = step(statement(1).call(0).argument(0).binding);
    have packed.count == 0;
    have packed.count < 2147483647;
    step_until(function.exit);
}
