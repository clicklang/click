# A pointer difference lowers under a contradiction

The int64 difference of two widened int32 pointer coordinates cannot
overflow, so its overflow condition is the constant `false`. The decider
still asked the facts whether that condition held. Inside `intro` of a false
antecedent the context is contradictory, so the facts proved it held. Lowering
then kept only the undefined-behavior path, and `have to_integer(e - p) >= 0`
failed with "every evaluation path ended in undefined behavior: signed
overflow". A constant condition now decides itself.

```c filename=a_pointer_difference_lowers_under_a_contradiction.c
long f(long x, const unsigned char *p, const unsigned char *e) { return x; }
```

```click
verifying "a_pointer_difference_lowers_under_a_contradiction.c";

int64 f(int64 x, const uint8 * p, const uint8 * e) {
    requires 0i64 <= x and x < 100i64;
    requires p != 0 and e != 0 and same_allocation(p, e);
    requires 12i64 <= e - p;
    ensures result == x;
} by {
    have x < 0i64 implies false by {
        intro() {
            have to_integer(e - p) >= 0 by { close(); }
            close();
        }
    }
}
```

```expect
pass
```
