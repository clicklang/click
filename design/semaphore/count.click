target "x86_64-unknown-linux-gnu";
verifying "count.c";

abstract resource permit(p: void*);

resource counter(p: void*) {
    owns c: atomic_cell(p);
    owns (c.value) of permit(p);
    fact c.value >= 0;
}

void count_init(atomic_int* p, int32 n) {
    requires n >= 0;
    requires n < 2147483647;
    consumes c: atomic_cell(p);
    consumes (n + 1) of permit(p);
    produces s: counter(p);
    ensures s.c.value == n + 1;
} by {
    step(atomic_exchange, { c: c });
    let s = fold(counter(p), { c: c });
    step();
    close();
}

int32 take_count(atomic_int* p) {
    shares counter(p) as s;
    produces result of permit(p);
    ensures result >= 0;
} by {
    with(s) {
        let { result: r } = step(atomic_exchange, { c: s.c });
        have r >= 0;
    }
    step();
    close();
}

void put_count(atomic_int* p, int32 encoded) {
    requires encoded > 0;
    shares counter(p) as s;
    consumes encoded of permit(p);
} by {
    with(s) {
        step(atomic_exchange, { c: s.c });
    }
    step();
    close();
}

int32 count_try_wait(atomic_int* p) {
    shares counter(p) as s;
    produces result of permit(p);
    ensures result >= 0;
    ensures result == 0 or result == 1;
} by {
    step();
    let { result: v0 } = step(take_count, { s: s });
    step();
    if v0 == 0 {
        step();
        step();
        close();
    } else {
        step();
        step();
        if v0 == 1 {
            step();
            step(put_count, { s: s });
            step();
            close();
        } else {
            step();
            step();
            have v0 >= 2;
            step(put_count, { s: s });
            step();
            close();
        }
    }
}

void count_wait(atomic_int* p) diverges {
    shares counter(p) as s;
    produces permit(p);
} by {
    loop diverges {
        shares counter(p) as s;
        initialize by close();
        maintain by {
            step(count_try_wait, { s: s });
        }
    }
    step();
    close();
}

int32 count_try_post(atomic_int* p) {
    shares counter(p) as s;
    consumes permit(p);
    produces (1 - result) of permit(p);
    ensures result <= 1;
    ensures result >= 0;
    ensures result == 0 or result == 1;
} by {
    step();
    let { result: v0 } = step(take_count, { s: s });
    step();
    if v0 == 0 {
        step();
        step();
        close();
    } else {
        step();
        step();
        if v0 == 2147483647 {
            step();
            step(put_count, { s: s });
            step();
            close();
        } else {
            step();
            step();
            have v0 > 0;
            have v0 < 2147483647;
            step(put_count, { s: s });
            step();
            close();
        }
    }
}

void count_post(atomic_int* p) diverges {
    shares counter(p) as s;
    consumes permit(p);
} by {
    loop diverges {
        shares counter(p) as s;
        owns permit(p);
        initialize by close();
        maintain by {
            step(count_try_post, { s: s });
        }
    }
    step();
    close();
}

void count_round_trip_two(atomic_int* p) diverges {
    shares counter(p) as s;
} by {
    step(count_wait, { s: s });
    step(count_wait, { s: s });
    step(count_post, { s: s });
    step(count_post, { s: s });
    step();
    close();
}
