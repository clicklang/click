target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_held_parity.c";

theorem bounded_one(r: int32) {
    requires 1 <= r;
    requires r <= 1;
    ensures r == 1 by { close() using { 1 <= r; r <= 1; }; }
}

theorem nonzero_nonnegative(r: int32) {
    requires 0 <= r;
    requires r != 0;
    ensures 1 <= r by { close() using { 0 <= r; r != 0; }; }
}
theorem even_successor(i: int32) {
    requires 0 <= i;
    requires i < 2147483647;
    requires i % 2 == 0;
    ensures (i + 1) % 2 == 1 by {
        have 0 <= i % 2 by { close() using { i % 2 == 0; }; }
        have i % 2 <= 0 by { close() using { i % 2 == 0; }; }
        close() using { 0 <= i; i < 2147483647; 0 <= i % 2; i % 2 <= 0; };
    }
}
theorem odd_successor(i: int32) {
    requires 0 <= i;
    requires i < 2147483647;
    requires i % 2 != 0;
    ensures (i + 1) % 2 == 0 by {
        have 0 <= i % 2 by { close() using { 0 <= i; }; }
        have i % 2 < 2 by { close() using { 0 <= i; }; }
        have 1 <= i % 2 by { apply(nonzero_nonnegative(i % 2)); }
        have i % 2 <= 1 by { close() using { 0 <= i; i % 2 < 2; }; }
        close() using { 0 <= i; i < 2147483647; 1 <= i % 2; i % 2 <= 1; };
    }
}

int32 alternate_mutex(struct parity_mutex *object, int32 n) {
    owns object->mutex;
    requires aligned(&object->mutex, 8);
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    step();
    if n < 0 {
        loop {
            decreases n - i;
            invariant i == 0;
            invariant n < 0;
        }
        step_until(function.exit);
        close();
    } else {
        have n >= 0 by close();
        loop {
            if i % 2 == 1 {
                owns mutex_guard(&object->mutex);
            }
            owns mutex_live(&object->mutex);
            decreases n - i;
            invariant 0 <= i and i <= n;
            initialize by close();
            maintain by {
                have i < 2147483647 by { close() using { i < n; }; }
                if i % 2 == 0 {
                    have (i + 1) % 2 == 1 by { apply(even_successor(i)); }
                    have i % 2 != 1 by close();
                    step();
                    step();
                    step();
                    have i % 2 == 1 by close();
                } else {
                    have (i + 1) % 2 == 0 by { apply(odd_successor(i)); }
                    have 0 <= i % 2 by { close() using { 0 <= i; }; }
                    have 1 <= i % 2 by { apply(nonzero_nonnegative(i % 2)); }
                    have i % 2 <= 1 by { close() using { 0 <= i; }; }
                    have i % 2 == 1 by { apply(bounded_one(i % 2)); }
                    step();
                    step();
                    step();
                    have i % 2 != 1 by close();
                }
            }
        }
        if i % 2 == 0 {
            have i % 2 != 1 by close();
            step_until(function.exit);
            close();
        } else {
            have 0 <= i % 2 by { close() using { 0 <= i; }; }
            have 1 <= i % 2 by { apply(nonzero_nonnegative(i % 2)); }
            have i % 2 <= 1 by { close() using { 0 <= i; }; }
            have i % 2 == 1 by { apply(bounded_one(i % 2)); }
            step_until(function.exit);
            close();
        }
    }
}
