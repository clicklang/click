verifying "z.c";
theorem th(q: int32*) { ensures q[0] == *q by { close(); } }
void w(int32* p) { owns p[0..1]; requires p[0] == 7; ensures 0 == 1; } by {
    step_until(function.exit);
    apply(th(old(p)));
    close();
}
