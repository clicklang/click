verifying "n.c";
int32 f(int32 *p) {
 owns p[0..1];
 ensures result == 3;
} by {
 have viewable(p[0..1]) by { close(); } step(); have viewable(p[0..1]) by { close(); } step_until(function.exit); close();
}
