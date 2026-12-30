verifying "swap.rs";

fn swaps::swap<T>(left: &mut T, right: &mut T) {
    owns *left;
    owns *right;
    ensures *left == old(*right);
    ensures *right == old(*left);
}

fn swaps::options<T>(left: &mut Option<Box<T>>, right: &mut Option<Box<T>>) {
    ensures *left == old(*right);
    ensures *right == old(*left);
}

fn swaps::twice<T>(left: &mut T, right: &mut T) {
    owns *left;
    owns *right;
    ensures *left == old(*left);
    ensures *right == old(*right);
}

fn swaps::word(left: &mut u32, right: &mut u32) {
    ensures *left == old(*right);
    ensures *right == old(*left);
}

// The empty slot receives the only owner. Dropping the old slot must
// leave the returned option and any box it holds intact.
fn swaps::transfer<T>(value: Option<Box<T>>) -> Option<Box<T>> {
    ensures result == value;
}

// The second box is returned. Rust drops the first one through right,
// where its payload must still be available after the swap.
fn swaps::boxes<T>(a: Box<T>, b: Box<T>) -> Box<T> {
    consumes Box<T>(a);
    requires Destruct::ready<T>(*a);
    consumes Box<T>(b);
    produces Box<T>(result);
    ensures result == b;
} by {
    step_until(call(mem::drop<T>, 0).entry);
    unfold(Box<T>(right));
    have *right == old(*a);
    step_until(function.exit);
}

fn swaps::vectors<T>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<Option<Box<T>>>) {
    ensures *a == old(*b);
    ensures *b == old(*a);
}
