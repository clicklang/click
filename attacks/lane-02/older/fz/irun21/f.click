verifying "f.c";
extern void touch(int *a) { owns *a; }
int f(int *o1, struct u *a2, struct u *b3) {
    owns *o1;
    owns a2->tag;
    owns a2->w.i;
    owns b3->tag;
    owns b3->w.i;
    requires *o1 == 7;
    requires a2->tag == 3;
    requires b3->w.i == 5;
    requires b3->tag == 5;
    ensures result == old(b3->tag);
}
