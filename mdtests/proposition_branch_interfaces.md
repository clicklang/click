# Proposition branches can declare a join interface

The branches prove the written interface and also carry forward the fact
each arm proved. The enclosing goal is checked after the join.

```click
theorem via_if(n: int32) {
    requires n == 0 or n == 1;
    ensures n <= 1 by {
        if n == 0 ensuring { fact n >= 0; } then {
            have n <= 1;
            have n >= 0;
        } else {
            have n <= 1;
            have n >= 0;
        }
        close() using { n <= 1; };
    }
}

theorem via_cases(n: int32) {
    requires n == 0 or n == 1;
    ensures n <= 1 by {
        cases ensuring { fact n >= 0; } {
            n == 0 => { have n <= 1; have n >= 0; },
            n == 1 => { have n <= 1; have n >= 0; },
        }
        close() using { n <= 1; };
    }
}

spec enum Choice { A, B }
function value(choice: Choice) -> int32 {
    match choice { Choice::A => 0, Choice::B => 0 }
}
theorem via_match(choice: Choice) {
    ensures value(choice) == 0 by {
        match choice ensuring { } {
            Choice::A => {
                have value(choice) == 0 by {
                    rewrite(choice, Choice::A);
                    unfold(value(Choice::A));
                }
            },
            Choice::B => {
                have value(choice) == 0 by {
                    rewrite(choice, Choice::B);
                    unfold(value(Choice::B));
                }
            },
        }
        close() using { value(choice) == 0; };
    }
}
```
```expect
pass
```
