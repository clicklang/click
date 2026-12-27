import click::rust::vec;
verifying "ranges.rs";

resource payload<T>(x: T) { owns T(x); }

fn ranges::halves<T>(v: &Vec<T>, mid: usize) -> (&[T], &[T]) {
    requires mid <= v.len();
    ensures vec::read_elements<T>(result.0) == *v;
    ensures vec::read_elements<T>(result.1) == *v;
    ensures vec::offset<T>(result.0) == 0u64;
    ensures vec::width<T>(result.0) == mid;
    ensures vec::offset<T>(result.1) == mid;
    ensures vec::width<T>(result.1) == v.len() - mid;
}

fn ranges::halves_mut<T>(v: &mut Vec<T>, mid: usize) -> (&mut [T], &mut [T]) {
    requires mid <= v.len();
    ensures *v == old(*v);
    ensures vec::offset_mut<T>(result.0) == 0u64;
    ensures vec::width_mut<T>(result.0) == mid;
    ensures vec::offset_mut<T>(result.1) == mid;
    ensures vec::width_mut<T>(result.1) == old(v.len()) - mid;
}

fn ranges::prefix<T>(v: &Vec<T>, mid: usize) -> &[T] {
    requires mid <= v.len();
    ensures vec::read_elements<T>(result) == *v;
    ensures vec::offset<T>(result) == 0u64;
    ensures vec::width<T>(result) == mid;
}

fn ranges::suffix_mut<T>(v: &mut Vec<T>, mid: usize) -> &mut [T] {
    requires mid <= v.len();
    ensures *v == old(*v);
    ensures vec::offset_mut<T>(result) == mid;
    ensures vec::width_mut<T>(result) == old(v.len()) - mid;
}

fn ranges::exchange<T>(v: &mut Vec<Option<Box<T>>>, mid: usize, cut: usize) {
    requires mid <= v.len();
    requires 0u64 < cut;
    requires cut < v.len() - mid;
    ensures *v == vec::set(vec::set(old(*v), mid + cut, old(v[mid])), mid, vec::get(old(*v), mid + cut));
    ensures v.len() == old(v.len());
} by {
    step_until(statement(2).call(0).entry);
    let { result: a } = step();
    step_until(statement(2).call(1).entry);
    let { result: b } = step();
    step_until(statement(2).call(2).entry);
    have separate(memory(*v), memory(*a));
    have separate(memory(*b), memory(*a));
    have *a == at(statement(2).call(1).entry, *a);
    have *a == at(statement(2).call(0).effect, *a);
    step();
    have *b == at(statement(2).call(0).effect, *a);
    have *a == at(statement(2).call(1).effect, *b);
    fold(payload<Option<Box<T>>>(*b));
    unfold(payload<Option<Box<T>>>(*b));
    step_until(statement(2).call(3).entry);
    step();
    have *a == at(statement(2).call(3).entry, *a);
    fold(payload<Option<Box<T>>>(*a));
    unfold(payload<Option<Box<T>>>(*a));
    step_until(function.exit);
}

fn ranges::inspect<T>(v: &Vec<Option<Box<T>>>, mid: usize, cut: usize) -> bool {
    requires mid <= v.len();
    requires 0u64 < cut;
    requires cut < v.len() - mid;
    ensures v[mid] == Option<Box<T>>::None implies result == false;
    ensures v[mid + cut] == Option<Box<T>>::None implies result == false;
    ensures v[mid] != Option<Box<T>>::None and v[mid + cut] != Option<Box<T>>::None implies result == true;
} by {
    step_until(statement(2).call(0).entry);
    let { result: first } = step();
    have *first == v[mid];
    step_until(statement(3).call(0).entry);
    let { result: second } = step();
    have *second == v[mid + cut];
}

fn ranges::first_present<T>(v: &Vec<Option<Box<T>>>, mid: usize) -> bool {
    requires 0u64 < mid;
    requires mid <= v.len();
    ensures v[0u64] == Option<Box<T>>::None implies result == false;
    ensures v[0u64] != Option<Box<T>>::None implies result == true;
}

fn ranges::take<T>(v: &mut Vec<Option<Box<T>>>, mid: usize) -> Option<Box<T>> {
    requires mid < v.len();
    ensures result == old(v[mid]);
    ensures *v == vec::set(old(*v), mid, Option<Box<T>>::None);
}
