# An undecided `break` leaves an unannotated loop

The omitted proofs run these loops pass by pass. Each split on `p` puts a `break`
or `continue` in an arm, and the frame of the loop or `switch` around the arm
takes it. This was refused as "loop control has no enclosing loop".
`mdtests/an_undecided_break_skips_the_rest_of_the_pass.md` is the negative.

```c filename=an_undecided_break_leaves_an_unannotated_loop.c
int32 for_break(int32 p) {
    int32 s = 0;
    for (int32 i = 0; i < 2; i++) {
        if (p != 0) break;
        s = s + 1;
    }
    return s;
}

int32 do_continue(int32 p) {
    int32 s = 0;
    int32 i = 0;
    do {
        i = i + 1;
        if (p != 0) continue;
        s = s + 1;
    } while (i < 2);
    return s;
}

int32 three_deep(int32 p) {
    int32 s = 0;
    int32 i = 0;
    while (i < 2) {
        int32 j = 0;
        while (j < 2) {
            int32 k = 0;
            while (k < 2) {
                k = k + 1;
                if (p != 5) {
                    if (p != 0) break;
                }
                s = s + 1;
            }
            j = j + 1;
            s = s + 10;
        }
        i = i + 1;
        s = s + 100;
    }
    return s;
}

int32 switch_in_a_loop(int32 p) {
    int32 s = 0;
    int32 i = 0;
    while (i < 2) {
        i = i + 1;
        switch (i) {
        case 1:
            if (p != 0) break;
            s = s + 10;
            break;
        default:
            if (p != 0) continue;
            s = s + 1;
        }
        s = s + 100;
    }
    return s;
}
```

```click
verifying "an_undecided_break_leaves_an_unannotated_loop.c";

int32 for_break(int32 p) {
    ensures p != 0 implies result == 0;
    ensures p == 0 implies result == 2;
}

int32 do_continue(int32 p) {
    ensures p != 0 implies result == 0;
    ensures p == 0 implies result == 2;
}

int32 three_deep(int32 p) {
    ensures p == 0 implies result == 248;
    ensures p != 0 and p != 5 implies result == 240;
}

int32 switch_in_a_loop(int32 p) {
    ensures p != 0 implies result == 100;
    ensures p == 0 implies result == 211;
}
```

```expect
pass
```
