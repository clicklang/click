verifying "f.c";
extern int *anyk3() { produces *result; ensures *result == 3; }
extern void drop(int *a) { consumes *a; }
int f(int *o2, struct u *a3, struct u *b4) {
    owns *o2;
    owns a3->tag;
    owns a3->w.i;
    owns b4->tag;
    owns b4->w.i;
    requires *o2 == 7;
    requires a3->tag == 2;
    requires b4->w.i == 2;
    ensures result == old(b4->tag);
}
