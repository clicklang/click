# A finishing constructor arm leaves the join

The `Stop` arm proves the enclosing contract. The `KeepGoing` arm proves
the interface and can use it in the continuation.

```c filename=finish_match.c
int get_zero(int *p) { return 0; }
```
```click
verifying "finish_match.c";

spec enum Choice { Stop, KeepGoing(int32) }
resource cell(p: int32*) {
    field model: Choice;
    owns p[0..1];
}
predicate can_continue(choice: Choice) {
    match choice { Choice::Stop => false, Choice::KeepGoing(value) => true }
}

int32 get_zero(int32* p) {
    owns c: cell(p);
    ensures result == 0;
} by {
    match c.model ensuring { fact can_continue(c.model); } {
        Choice::Stop => { finish(); step(); close(); },
        Choice::KeepGoing(value) => {
            have can_continue(c.model) by {
                rewrite(c.model, Choice::KeepGoing(value));
                reveal(can_continue(Choice::KeepGoing(value)));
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
