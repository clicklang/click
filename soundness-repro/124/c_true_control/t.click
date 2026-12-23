verifying "t.c";
int32 f() { ensures result == 0; } by {
    step_until(loop(0).entry);
    loop { decreases x; invariant x <= 5u32; }
    step_until(function.exit);
    close();
}
