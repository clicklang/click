# solve is written the same way anywhere

A block may contain a single `close();` or `deduce(P);` step, including
the proof of an intermediate `have`.

```click
theorem bare_solve_steps(x: int32) {
    requires 0 <= x;
    ensures 0 <= x by {
        close();
    }
    ensures 0 <= x by {
        have 0 <= x by { deduce(0 <= x); }
        close();
    }
}
```

```expect
pass
```
