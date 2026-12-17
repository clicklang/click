# Nested cases and match inherit the C branch's continuation

Each finishing path executes the assignment and the shared return privately.
Only the false C arm must establish the join interface.

```c filename=nested_dispatch.c
int pick(int flag, int x) {
    int value;
    if (flag) { value = 1; } else { value = 0; }
    return value;
}
```

```click
verifying "nested_dispatch.c";

spec enum Model { Left, Right }
resource choice() { field model: Model; }

int32 pick(int32 flag, int32 x) {
    owns c: choice();
    requires x == 0 or x == 1 or x > 1;
    ensures result == 0 or result == 1;
} by {
    step();
    branch ensuring { fact value == 0; } {
        true => {
            if flag > 0 {
                cases {
                    x == 0 => { finish(); step(); step(); close(); }
                    x == 1 => { finish(); step(); step(); close(); }
                    x > 1 => { finish(); step(); step(); close(); }
                }
            } else {
                cases {
                    x == 0 => { finish(); step(); step(); close(); }
                    x == 1 or x > 1 => {
                        match c.model {
                            Model::Left => { finish(); step(); step(); close(); },
                            Model::Right => { step(); finish(); step(); close(); },
                        }
                    }
                }
            }
        }
        false => { step(); }
    }
    have flag == 0;
    have value == 0;
    step();
    close();
}
```

```expect
pass
```
