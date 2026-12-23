verifying "t.c";
int32 f(int32 c) { ensures c == 5 implies result == 2; ensures c != 5 implies result == 1; }
by {
    step_until(loop(0).entry);
    if c == 5 {
        loop { invariant i == 0; decreases 10 - i; }
        step_until(function.exit); close();
    } else {
        loop { invariant i >= 0 and i <= 10; decreases 10 - i; }
        step_until(function.exit); close();
    }
}
