import click::rust::vec;
import click::integer;
verifying "ranges.rs";

fn ranges::next<T>(v: &Vec<T>, i: usize) -> &T {
    requires i + 1u64 < v.len();
    ensures *result == v[i + 1u64];
}

fn ranges::next_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    requires i + 1u64 < v.len();
    ensures *result == old(v[i + 1u64]);
}

fn ranges::after_mut<T>(skip: usize, v: &mut Vec<T>, start: usize) -> &mut T {
    requires start + skip + 1u64 < v.len();
    ensures *result == old(v[start + skip + 1u64]);
}

fn ranges::take_after<T>(v: &mut Vec<Option<Box<T>>>, start: usize, skip: usize) -> Option<Box<T>> {
    requires start + skip + 1u64 < v.len();
    ensures result == old(v[start + skip + 1u64]);
    ensures *v == vec::set(old(*v), start + skip + 1u64, Option<Box<T>>::None);
    ensures v.len() == old(v.len());
}

fn ranges::snapshot(v: &mut Vec<u32>, i: usize, j: usize, x: u32) -> u32 {
    requires i + 1u64 < v.len();
    requires j + 1u64 < v.len();
    requires i + 1u64 != j + 1u64;
    ensures v[old(i) + 1u64] == x;
    ensures result == old(v[j + 1u64]);
} by {
    step_until(statement(3).entry);
    have i == j;
    have v[old(i) + 1u64] == x;
    have v.len() == old(v.len());
    have j + 1u64 < v.len();
    have j + 1u64 != old(i) + 1u64;
    have j < 18446744073709551615u64;
    have old(i) < 18446744073709551615u64;
    have to_integer(j + 1u64) == to_integer(j) + 1;
    have to_integer(old(i) + 1u64) == to_integer(old(i)) + 1;
    have ((j + 1u64) as uint64) < v.len();
    have ((j + 1u64) as uint64) != ((old(i) + 1u64) as uint64);
    instantiate(forall (k: usize) { k < v.len() and k != ((old(i) + 1u64) as uint64) implies v[k] == old(v[k]) }, (j + 1u64) as uint64);
    have v[j + 1u64] == old(v[j + 1u64]);
    step_until(function.exit);
    have result == v[j + 1u64];
}

fn ranges::shifted<T>(v: &Vec<T>, n: usize) -> &[T] {
    requires n < v.len();
    ensures vec::read_elements<T>(result) == *v;
    ensures vec::offset<T>(result) == n + 1u64;
    ensures vec::width<T>(result) == v.len() - (n + 1u64);
}

fn ranges::occupied<T>(v: &Vec<Option<Box<T>>>, n: usize) -> bool {
    requires n + 1u64 < v.len();
    ensures v[n + 1u64] == Option<Box<T>>::None implies result == false;
    ensures v[n + 1u64] != Option<Box<T>>::None implies result == true;
} by {
    step_until(statement(0).call(1).entry);
    let { result: item } = step();
    have *item == v[n + 1u64];
}

theorem midpoint_fits(lo: uint64, hi: uint64) {
    requires lo <= hi;
    ensures lo <= ((18446744073709551615u64 - (hi - lo) / 2u64) as uint64) and
        ((lo + (hi - lo) / 2u64) as uint64) <= hi and
        to_integer(lo + (hi - lo) / 2u64) == to_integer(lo) + to_integer((hi - lo) / 2u64) by {
        have to_integer(hi - lo) == to_integer(hi) - to_integer(lo);
        have (((hi - lo) / 2u64) as uint64) <= ((hi - lo) as uint64) by {
            apply(integer::quotient_remainder(hi - lo, 2u64));
        }
        have to_integer(lo) + to_integer((hi - lo) / 2u64) <= to_integer(hi);
        have to_integer(lo) + to_integer((hi - lo) / 2u64) <= 18446744073709551615;
        have to_integer(18446744073709551615u64 - (hi - lo) / 2u64) == 18446744073709551615 - to_integer((hi - lo) / 2u64);
        have to_integer(lo + (hi - lo) / 2u64) == to_integer(lo) + to_integer((hi - lo) / 2u64);
        close();
    }
}

fn ranges::middle_mut<T>(v: &mut Vec<T>, lo: usize, hi: usize) -> &mut [T] {
    requires lo <= hi;
    requires hi <= v.len();
    ensures *v == old(*v);
    ensures vec::offset_mut<T>(result) == lo + (hi - lo) / 2u64;
    ensures vec::width_mut<T>(result) == old(v.len()) - (lo + (hi - lo) / 2u64);
} by {
    apply(midpoint_fits(lo, hi));
}

fn ranges::take_middle<T>(v: &mut Vec<Option<Box<T>>>, lo: usize, hi: usize) -> Option<Box<T>> {
    requires lo <= hi;
    requires hi < v.len();
    ensures result == old(v[lo + (hi - lo) / 2u64]);
    ensures *v == vec::set(old(*v), lo + (hi - lo) / 2u64, Option<Box<T>>::None);
    ensures v.len() == old(v.len());
} by {
    apply(midpoint_fits(lo, hi));
}

fn ranges::mixed<T>(a: &mut Vec<T>, b: &mut Vec<T>, n: usize) -> (&mut [T], &mut [T]) {
    requires n <= a.len();
    requires n < b.len();
    ensures *a == old(*a);
    ensures *b == old(*b);
    ensures vec::offset_mut<T>(result.0) == 0u64;
    ensures vec::width_mut<T>(result.0) == n;
    ensures vec::offset_mut<T>(result.1) == n + 1u64;
    ensures vec::width_mut<T>(result.1) == old(b.len()) - (n + 1u64);
} by {
    have to_integer(n + 1u64) == to_integer(n) + 1;
}

fn ranges::take_second<T>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<Option<Box<T>>>, n: usize) -> Option<Box<T>> {
    requires n <= a.len();
    requires n + 1u64 < b.len();
    ensures *a == old(*a);
    ensures result == old(b[n + 1u64]);
    ensures *b == vec::set(old(*b), n + 1u64, Option<Box<T>>::None);
}

fn ranges::lookup_next<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    requires i < 18446744073709551615u64;
    ensures *v == old(*v);
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= i + 1u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        i + 1u64 < vec::len(old(*v));
    ensures (match result {
        Option::None => vec::get(old(*v), i + 1u64),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), i + 1u64);
} by { step_until(function.exit); }

fn ranges::take_if_present<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i < 18446744073709551615u64;
    ensures old(v.len()) <= i + 1u64 implies result == Option<Box<T>>::None;
    ensures old(v.len()) <= i + 1u64 implies *v == old(*v);
    ensures i + 1u64 < old(v.len()) implies result == old(v[i + 1u64]);
    ensures i + 1u64 < old(v.len()) implies *v == vec::set(old(*v), i + 1u64, Option<Box<T>>::None);
} by {
    step_until(statement(0).call(0).entry);
    step();
    match statement(0).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(x) => {
            unfold(write_item<Option<Box<T>>>(statement(0).call(0).result));
            unfold(write_slot<Option<Box<T>>>(x));
            have *x == old(v[i + 1u64]);
            step_until(statement(0).statement(0).call(0).entry);
            step();
            have *x == Option<Box<T>>::None;
            fold(Option<Box<T>>(Option<Box<T>>::None));
            fold(write_slot<Option<Box<T>>>(x));
            fold(write_item<Option<Box<T>>>(statement(0).call(0).result));
            step_until(function.exit);
        },
    }
}

fn ranges::stride_mut<T>(v: &mut Vec<T>, i: usize, width: usize) -> &mut T {
    requires i <= 9223372036854775807u64;
    requires 0u64 < width;
    requires width <= v.len();
    ensures *result == old(v[(i * 2u64) % width]);
} by {
    have (((i * 2u64) % width) as uint64) < width by {
        apply(integer::quotient_remainder(i * 2u64, width));
    }
}

fn ranges::take_stride<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i <= 9223372036854775807u64;
    requires 0u64 < v.len();
    ensures result == old(v[(i * 2u64) % v.len()]);
    ensures *v == vec::set(old(*v), (i * 2u64) % old(v.len()), Option<Box<T>>::None);
    ensures v.len() == old(v.len());
}
