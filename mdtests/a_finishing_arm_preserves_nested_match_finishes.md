# A finishing arm can finish a nested execution match

```c filename=finish_match.c
int get_zero(int *p, int flag) { return 0; }
```
```click
verifying "finish_match.c";

spec enum Choice { Stop, KeepGoing(int32) }
resource cell(p: int32*) {
    field model: Choice;
    owns p[0..1];
}
int32 get_zero(int32* p, int32 flag) {
    owns c: cell(p);
    ensures result == 0;
} by {
    if flag == 0 {
        finish();
        match c.model {
            Choice::Stop => { finish(); step(); close(); },
            Choice::KeepGoing(value) => { finish(); step(); close(); },
        }
    } else {
        finish();
    }
}
```
```expect
pass
```
