verifying "loans.rs";

fn generic_option_loans::shrink<T>(o: &mut Option<T>) {
    owns *o;
    ensures *o == Option<T>::None;
}

fn generic_option_loans::peek<T>(o: &Option<T>) -> bool {
    views *o;
    ensures result == result;
}

fn generic_option_loans::plain<T>(x: T) -> bool {
    ensures result == result;
}

fn generic_option_loans::constructed<T>(x: T) -> bool {
    ensures result == result;
}

fn generic_option_loans::repeated<T>(x: T, n: u32) -> bool {
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases i;
    }
    step_until(function.exit);
}

fn generic_option_loans::refill<T>(p: &mut generic_option_loans::Pair<T>, v: T) {
    owns p.first;
}

fn generic_option_loans::settle<T>(p: &mut generic_option_loans::Pair<T>) {
    owns *p;
}

fn generic_option_loans::paired<T>(p: &mut generic_option_loans::Pair<T>, v: T, n: u32) {
    owns *p;
} by {
    step_until(loop(0).entry);
    loop {
        owns p.first;
        decreases i;
    }
    step_until(function.exit);
}

fn generic_option_loans::at_u32(x: u32) -> bool {
    ensures result == result;
}
