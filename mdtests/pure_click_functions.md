# pure Click functions can be used in predicates and postconditions

This checks the first pure-function slice: `.click` can define expression-bodied
value functions with `->`, call them from propositions and predicates, and use
`old(function(...))` to evaluate the same definition against entry memory.

```c filename=pure_click_functions.c
int32 increment_value(int32 x) {
    return x + 1;
}
```

```c filename=read_first_with_function.c
int32 read_first_with_function(int32 p[1]) {
    return p[0];
}
```

```c filename=branch_indicator.c
int32 branch_indicator(int32 x, int32 y) {
    if (x == y) {
        return 1;
    } else {
        return 0;
    }
}
```

```c filename=count_three_matches.c
int32 count_three_matches(int32 p[3], int32 x) {
    int32 count;
    count = 0;
    if (p[0] == x) {
        count = count + 1;
    }
    if (p[1] == x) {
        count = count + 1;
    }
    if (p[2] == x) {
        count = count + 1;
    }
    return count;
}
```

```c filename=range_helpers.c
int32 range_helpers() {
    return 0;
}
```

```c filename=identity_permutation.c
int32 identity_permutation(int32 p[3]) {
    return 0;
}
```

```click
import click::permutation;

verifying "pure_click_functions.c";
verifying "read_first_with_function.c";
verifying "branch_indicator.c";
verifying "count_three_matches.c";
verifying "range_helpers.c";
verifying "identity_permutation.c";

function inc(x: int32) -> int32 {
    x + 1
}

function head(p: int32[]) -> int32 {
    p[0]
}

function eq_as_int(x: int32, y: int32) -> int32 {
    if x == y { 1 } else { 0 }
}

function count3(p: int32[], x: int32) -> int32 {
    let initial = (0 : int32);
    (0..3).fold(initial, |acc, k| {
        acc + if p[k] == x { 1 } else { 0 }
    })
}

predicate one_more(x: int32, y: int32) {
    inc(x) == y
}

int32 increment_value(int32 x) {
    requires x < 2147483647;
    ensures result_value: result == inc(x);
    ensures predicate_value: one_more(x, result) by {
        step_until(function.exit);
        reveal(one_more(x, result));
        close();
    }
}

int32 read_first_with_function(int32 p[1]) {
    views p[0..1];
    ensures current_value: result == head(p);
    ensures old_value: result == old(head(p));
}

int32 branch_indicator(int32 x, int32 y) {
    ensures result_value: result == eq_as_int(x, y);
}

int32 count_three_matches(int32 p[3], int32 x) {
    views p[0..3];
    ensures result_value: result == count3(p, x);
    ensures stdlib_count_value: result == permutation::count(p, 0, 3, x);
} by {
    step();
    step();
    if at(region(2).entry, p[0]) == at(region(2).entry, x) {
        step();
        step();
        if at(region(5).entry, p[1]) == at(region(5).entry, x) {
            step();
            step();
            if at(region(8).entry, p[2]) == at(region(8).entry, x) {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 1 by close();
                have (if p[1] == x { 1 } else { 0 }) == 1 by close();
                have (if p[2] == x { 1 } else { 0 }) == 1 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                close();
            } else {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 1 by close();
                have (if p[1] == x { 1 } else { 0 }) == 1 by close();
                have (if p[2] == x { 1 } else { 0 }) == 0 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                close();
            }
        } else {
            step();
            step();
            if at(region(8).entry, p[2]) == at(region(8).entry, x) {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 1 by close();
                have (if p[1] == x { 1 } else { 0 }) == 0 by close();
                have (if p[2] == x { 1 } else { 0 }) == 1 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                close();
            } else {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 1 by close();
                have (if p[1] == x { 1 } else { 0 }) == 0 by close();
                have (if p[2] == x { 1 } else { 0 }) == 0 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 1);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                close();
            }
        }
    } else {
        step();
        step();
        if at(region(5).entry, p[1]) == at(region(5).entry, x) {
            step();
            step();
            if at(region(8).entry, p[2]) == at(region(8).entry, x) {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 0 by close();
                have (if p[1] == x { 1 } else { 0 }) == 1 by close();
                have (if p[2] == x { 1 } else { 0 }) == 1 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                close();
            } else {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 0 by close();
                have (if p[1] == x { 1 } else { 0 }) == 1 by close();
                have (if p[2] == x { 1 } else { 0 }) == 0 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 1);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                close();
            }
        } else {
            step();
            step();
            if at(region(8).entry, p[2]) == at(region(8).entry, x) {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 0 by close();
                have (if p[1] == x { 1 } else { 0 }) == 0 by close();
                have (if p[2] == x { 1 } else { 0 }) == 1 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 1);
                    close();
                }
                close();
            } else {
                step();
                step();
                step();
                have (if p[0] == x { 1 } else { 0 }) == 0 by close();
                have (if p[1] == x { 1 } else { 0 }) == 0 by close();
                have (if p[2] == x { 1 } else { 0 }) == 0 by close();
                have result == count3(p, x) by {
                    reveal(count3(p, x));
                    rewrite(count3(p, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                have result == permutation::count(p, 0, 3, x) by {
                    reveal(permutation::count(p, 0, 3, x));
                    rewrite(permutation::count(p, 0, 3, x), (0..3).fold(0, |acc, k| { acc + if p[k] == x { 1 } else { 0 } }));
                    rewrite(if p[0] == x { 1 } else { 0 }, 0);
                    rewrite(if p[1] == x { 1 } else { 0 }, 0);
                    rewrite(if p[2] == x { 1 } else { 0 }, 0);
                    close();
                }
                close();
            }
        }
    }
}

int32 range_helpers() {
    ensures all_reflexive: (0..3).all(|k| { k == k });
    ensures any_has_one: (0..3).any(|k| { k == 1 }) by {
        step_until(function.exit);
        witness(1);
        close();
    }
}

int32 identity_permutation(int32 p[3]) {
    requires viewable(p[0..3]);
    ensures same_multiset: permutation::permutation(p, p, 0, 3) by {
        step_until(function.exit);
        reveal(permutation::permutation(p, p, 0, 3));
        close();
    }
}
```

```expect
pass
```
