verifying "t.c";
int32 f() { ensures 0 == 1; } by {
    step_until(loop(0).entry);
    loop { decreases x; invariant x == 1u32 or x == 2147483649u32; }
    step_until(function.exit);
    have false by { close(); } close();
}
