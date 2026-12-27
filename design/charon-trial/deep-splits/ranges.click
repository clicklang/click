import click::rust::vec;
verifying "ranges.rs";

fn ranges::window<T>(v: &Vec<T>, start: usize, width: usize, skip: usize) -> &[T] {
    requires start <= v.len();
    requires width <= v.len() - start;
    requires skip <= width;
    ensures vec::read_elements<T>(result) == *v;
    ensures vec::offset<T>(result) == start + skip;
    ensures vec::width<T>(result) == width - skip;
}

fn ranges::window_mut<T>(v: &mut Vec<T>, start: usize, width: usize, skip: usize) -> &mut [T] {
    requires start <= v.len();
    requires width <= v.len() - start;
    requires skip <= width;
    ensures *v == old(*v);
    ensures vec::offset_mut<T>(result) == start + skip;
    ensures vec::width_mut<T>(result) == width - skip;
}

fn ranges::pair<T>(v: &Vec<T>, start: usize, cut: usize) -> (&[T], &[T]) {
    requires start <= v.len();
    requires cut <= v.len() - start;
    ensures vec::read_elements<T>(result.0) == *v;
    ensures vec::read_elements<T>(result.1) == *v;
    ensures vec::offset<T>(result.0) == start;
    ensures vec::width<T>(result.0) == cut;
    ensures vec::offset<T>(result.1) == start + cut;
    ensures vec::width<T>(result.1) == v.len() - start - cut;
}

fn ranges::pair_mut<T>(v: &mut Vec<T>, start: usize, cut: usize) -> (&mut [T], &mut [T]) {
    requires start <= v.len();
    requires cut <= v.len() - start;
    ensures *v == old(*v);
    ensures vec::offset_mut<T>(result.0) == start;
    ensures vec::width_mut<T>(result.0) == cut;
    ensures vec::offset_mut<T>(result.1) == start + cut;
    ensures vec::width_mut<T>(result.1) == old(v.len()) - start - cut;
}

fn ranges::present<T>(v: &Vec<Option<Box<T>>>, start: usize, width: usize, skip: usize) -> bool {
    requires start <= v.len();
    requires width <= v.len() - start;
    requires skip < width;
    ensures v[start + skip] == Option<Box<T>>::None implies result == false;
    ensures v[start + skip] != Option<Box<T>>::None implies result == true;
} by {
    step_until(statement(1).call(0).entry);
    let { result: item } = step();
    have *item == v[start + skip];
}

fn ranges::take<T>(v: &mut Vec<Option<Box<T>>>, start: usize, width: usize, skip: usize) -> Option<Box<T>> {
    requires start <= v.len();
    requires width <= v.len() - start;
    requires skip < width;
    ensures result == old(v[start + skip]);
    ensures *v == vec::set(old(*v), start + skip, Option<Box<T>>::None);
    ensures v.len() == old(v.len());
}
