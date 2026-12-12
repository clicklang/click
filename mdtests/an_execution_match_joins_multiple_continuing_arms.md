# A function match checks a single continuation for several constructors

One constructor finishes the contract. The other two prove the interface
and carry it to the shared continuation. The finishing constructor is
written between the two continuing constructors.

```c filename=join_match.c
int get_zero(int *p) { return 0; }
int get_zero_bare(int *p) { return 0; }
```
```click
verifying "join_match.c";

spec enum Choice { First, Stop, Last(int32) }
resource cell(p: int32*) {
    field model: Choice;
    owns p[0..1];
}
predicate can_continue(choice: Choice) {
    match choice {
        Choice::First => true,
        Choice::Stop => false,
        Choice::Last(value) => true,
    }
}

int32 get_zero(int32* p) {
    owns c: cell(p);
    ensures result == 0;
} by {
    match c.model ensuring { owns c: cell(p); fact can_continue(c.model); } {
        Choice::First => {
            have can_continue(c.model) by {
                rewrite(c.model, Choice::First);
                reveal(can_continue(Choice::First));
                close();
            }
        },
        Choice::Stop => { finish(); step(); close(); },
        Choice::Last(value) => {
            have can_continue(c.model) by {
                rewrite(c.model, Choice::Last(value));
                reveal(can_continue(Choice::Last(value)));
                close();
            }
        },
    }
    have can_continue(c.model) by close();
    step();
    close();
}

int32 get_zero_bare(int32* p) {
    owns c: cell(p);
    ensures result == 0;
} by {
    match c.model {
        Choice::First => {
            have can_continue(c.model) by {
                rewrite(c.model, Choice::First);
                reveal(can_continue(Choice::First));
                close();
            }
        },
        Choice::Stop => { finish(); step(); close(); },
        Choice::Last(value) => {
            have can_continue(c.model) by {
                rewrite(c.model, Choice::Last(value));
                reveal(can_continue(Choice::Last(value)));
                close();
            }
        },
    }
    have can_continue(c.model) by close();
    step();
    close();
}
```
```expect
pass
```
