# Bare proposition branches join before the next tactic

The arms can rewrite their local goal and establish common facts. The
continuation has the enclosing goal and the checked facts they share.

```click
function identity(n: int32) -> int32 { n }

theorem shared_if(n: int32) {
    ensures identity(n) == n by {
        if n == 0 {
            unfold(identity(n));
            have identity(n) == n by { unfold(identity(n)); close(); }
        } else {
            unfold(identity(n));
            have identity(n) == n by { unfold(identity(n)); close(); }
        }
        close() using { identity(n) == n; };
    }
}

theorem shared_cases(n: int32) {
    requires n == 0 or n == 1 or n == 2;
    ensures identity(n) == n by {
        cases {
            n == 0 => { finish(); unfold(identity(n)); close(); },
            n == 1 => {
                unfold(identity(n));
                have identity(n) == n by { unfold(identity(n)); close(); }
            },
            n == 2 => {
                unfold(identity(n));
                have identity(n) == n by { unfold(identity(n)); close(); }
            },
        }
        close() using { identity(n) == n; };
    }
}
```
```expect
pass
```
