verifying "m.c";
resource pair(p: struct box *) {
    owns p->a;
    owns p->b;
}
int32 f(struct box *p) {
 owns pair(p);
 ensures result == 3;
} by {
 unfold(pair(p));
 step(); have viewable(p->a) by { close(); }
 fold(pair(p));
 step_until(function.exit); close();
}
