import click::rust::vec;
import click::integer;
verifying "ranges.rs";

theorem middle_fits(n: uint64) {
    requires 0u64 < n;
    ensures ((n / 2u64) as uint64) < n by {
        apply(integer::quotient_remainder(n, 2u64));
    }
}

fn ranges::middle<T>(v: &Vec<T>) -> &T {
    requires 0u64 < v.len();
    ensures *result == v[v.len() / 2u64];
} by {
    apply(middle_fits(v.len()));
}

fn ranges::middle_mut<T>(v: &mut Vec<T>) -> &mut T {
    requires 0u64 < v.len();
    ensures *result == old(v[v.len() / 2u64]);
} by {
    apply(middle_fits(v.len()));
}

fn ranges::occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    requires 0u64 < v.len();
    ensures v[v.len() / 2u64] == Option<Box<T>>::None implies result == false;
    ensures v[v.len() / 2u64] != Option<Box<T>>::None implies result == true;
}

fn ranges::take_middle<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    requires 0u64 < v.len();
    ensures result == old(v[v.len() / 2u64]);
    ensures *v == vec::set(old(*v), old(v.len()) / 2u64, Option<Box<T>>::None);
    ensures v.len() == old(v.len());
} by {
    step_until(call(ranges::middle_mut<core::option::Option<Box<T>>>, 0).entry);
    let { result: slot } = step();
    have *slot == old(v[v.len() / 2u64]);
}

fn ranges::tail<T>(v: &Vec<T>) -> &[T] {
    ensures vec::read_elements<T>(result) == *v;
    ensures vec::offset<T>(result) == v.len() / 2u64;
    ensures vec::width<T>(result) == v.len() - v.len() / 2u64;
} by {
    apply(integer::quotient_remainder(v.len(), 2u64));
}

fn ranges::tail_mut<T>(v: &mut Vec<T>) -> &mut [T] {
    ensures *v == old(*v);
    ensures vec::offset_mut<T>(result) == old(v.len()) / 2u64;
    ensures vec::width_mut<T>(result) == old(v.len()) - old(v.len()) / 2u64;
} by {
    apply(integer::quotient_remainder(v.len(), 2u64));
}

fn ranges::tail_occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    requires 0u64 < v.len();
    ensures v[v.len() / 2u64] == Option<Box<T>>::None implies result == false;
    ensures v[v.len() / 2u64] != Option<Box<T>>::None implies result == true;
} by {
    apply(middle_fits(v.len()));
}

fn ranges::take_tail<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    requires 0u64 < v.len();
    ensures result == old(v[v.len() / 2u64]);
    ensures *v == vec::set(old(*v), old(v.len()) / 2u64, Option<Box<T>>::None);
    ensures v.len() == old(v.len());
} by {
    apply(middle_fits(v.len()));
}

fn ranges::at_length<T>(v: &mut Vec<T>, other: &mut Vec<u32>) -> &mut T {
    requires other.len() < v.len();
    ensures other.len() == old(other.len()) + 1u64;
    ensures *result == old(v[other.len()]);
}

fn ranges::forward<T>(key: &mut Vec<u32>, items: &mut Vec<T>) -> &mut T {
    requires key.len() < items.len();
    ensures key.len() == old(key.len()) + 1u64;
    ensures *result == old(items[key.len()]);
}

// The callee grows the selector before returning. The loan still
// refers to the slot selected by the length on entry.
fn ranges::take_saved<T>(v: &mut Vec<Option<Box<T>>>, other: &mut Vec<u32>) -> Option<Box<T>> {
    requires other.len() < v.len();
    ensures other.len() == old(other.len()) + 1u64;
    ensures result == old(v[other.len()]);
    ensures *v == vec::set(old(*v), old(other.len()), Option<Box<T>>::None);
    ensures v.len() == old(v.len());
}
