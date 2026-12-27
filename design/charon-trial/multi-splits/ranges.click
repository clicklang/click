import click::rust::vec;
verifying "ranges.rs";

resource payload<T>(x: T) { owns T(x); }

fn ranges::select<T>(a: &Vec<T>, b: &Vec<T>, i: usize, j: usize) -> (&[T], &[T]) {
    requires i <= a.len();
    requires j <= b.len();
    ensures vec::read_elements<T>(result.0) == *a;
    ensures vec::read_elements<T>(result.1) == *b;
    ensures vec::offset<T>(result.0) == i;
    ensures vec::width<T>(result.0) == a.len() - i;
    ensures vec::offset<T>(result.1) == 0u64;
    ensures vec::width<T>(result.1) == j;
}

fn ranges::select_mut<T>(a: &mut Vec<T>, b: &mut Vec<T>, i: usize, j: usize) -> (&mut [T], &mut [T]) {
    requires i <= a.len();
    requires j <= b.len();
    ensures *a == old(*a);
    ensures *b == old(*b);
    ensures vec::offset_mut<T>(result.0) == i;
    ensures vec::width_mut<T>(result.0) == old(a.len()) - i;
    ensures vec::offset_mut<T>(result.1) == 0u64;
    ensures vec::width_mut<T>(result.1) == j;
}

fn ranges::inspect<T>(a: &Vec<Option<Box<T>>>, b: &Vec<Option<Box<T>>>, i: usize, j: usize) -> bool {
    requires i < a.len();
    requires 0u64 < j;
    requires j <= b.len();
    ensures a[i] == Option<Box<T>>::None implies result == false;
    ensures b[0u64] == Option<Box<T>>::None implies result == false;
    ensures a[i] != Option<Box<T>>::None and b[0u64] != Option<Box<T>>::None implies result == true;
} by {
    step_until(statement(1).call(0).entry);
    let { result: slot_a } = step();
    have *slot_a == a[i];
    step_until(statement(2).call(0).entry);
    let { result: slot_b } = step();
    have *slot_b == b[0u64];
}

fn ranges::exchange<T>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<Option<Box<T>>>, i: usize, j: usize) {
    requires i < a.len();
    requires 0u64 < j;
    requires j <= b.len();
    ensures *a == vec::set(old(*a), i, old(b[0u64]));
    ensures *b == vec::set(old(*b), 0u64, old(a[i]));
    ensures a.len() == old(a.len());
    ensures b.len() == old(b.len());
} by {
    step_until(statement(1).call(0).entry);
    let { result: lhs } = step();
    step_until(statement(1).call(1).entry);
    let { result: rhs } = step();
    step_until(statement(1).call(2).entry);
    have separate(memory(*b), memory(*lhs));
    have separate(memory(*rhs), memory(*lhs));
    have *lhs == at(statement(1).call(1).entry, *lhs);
    have *lhs == at(statement(1).call(0).effect, *lhs);
    step();
    have *rhs == at(statement(1).call(0).effect, *lhs);
    have *lhs == at(statement(1).call(1).effect, *rhs);
    fold(payload<Option<Box<T>>>(*rhs));
    unfold(payload<Option<Box<T>>>(*rhs));
    step_until(statement(1).call(3).entry);
    step();
    have *lhs == at(statement(1).call(3).entry, *lhs);
    fold(payload<Option<Box<T>>>(*lhs));
    unfold(payload<Option<Box<T>>>(*lhs));
    step_until(function.exit);
}

fn ranges::at_same_cut<T>(a: &mut Vec<T>, b: &mut Vec<T>, i: usize) -> (&mut [T], &mut [T]) {
    requires i <= a.len();
    requires i <= b.len();
    ensures *a == old(*a);
    ensures *b == old(*b);
    ensures vec::offset_mut<T>(result.0) == 0u64;
    ensures vec::width_mut<T>(result.0) == i;
    ensures vec::offset_mut<T>(result.1) == i;
    ensures vec::width_mut<T>(result.1) == old(b.len()) - i;
}

fn ranges::take_second<T>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i <= a.len();
    requires i < b.len();
    ensures *a == old(*a);
    ensures result == old(b[i]);
    ensures *b == vec::set(old(*b), i, Option<Box<T>>::None);
}
