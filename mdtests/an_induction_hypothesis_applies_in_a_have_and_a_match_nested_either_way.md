# An induction hypothesis applies in a have and a match nested either way

`ih` resolves in a `match` inside a `have` proof and in a `have` inside a
`match` arm.

```c filename=an_induction_hypothesis_applies_in_a_have_and_a_match_nested_either_way.c
void unused(void) {}
```

```click
verifying "an_induction_hypothesis_applies_in_a_have_and_a_match_nested_either_way.c";

spec enum Choice { A, B }

function cd(n: int32) -> int32
    decreases n
{
    if n <= 0 { 0 } else { cd(n - 1) }
}

theorem match_in_have(n: int32, c: Choice) {
    requires n >= 0;
    ensures cd(n) == 0 by {
        let ih = induct(n);
        if n <= 0 {
            reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32));
            deduce(n <= 0);
        } else {
            have 0 <= to_integer(n - 1);
            have to_integer(n - 1) < to_integer(n);
            have cd(n - 1) == 0 by {
                match c {
                    Choice::A => { apply(ih(n - 1)); close(); },
                    Choice::B => { apply(ih(n - 1)); close(); },
                }
            }
            reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32));
            rewrite(cd(n - 1), 0);
            close();
        }
    }
}

theorem have_in_match(n: int32, c: Choice) {
    requires n >= 0;
    ensures cd(n) == 0 by {
        let ih = induct(n);
        if n <= 0 {
            reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32));
            deduce(n <= 0);
        } else {
            have 0 <= to_integer(n - 1);
            have to_integer(n - 1) < to_integer(n);
            match c {
                Choice::A => { have cd(n - 1) == 0 by apply(ih(n - 1)); reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32)); rewrite(cd(n - 1), 0); close(); },
                Choice::B => { have cd(n - 1) == 0 by apply(ih(n - 1)); reveal(cd(n)); rewrite(cd(n), ((if n <= 0 { 0 } else { cd((n - 1)) }) as int32)); rewrite(cd(n - 1), 0); close(); },
            }
        }
    }
}
```

```expect
pass
```
