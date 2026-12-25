verifying "f.c";
extern void take2(int *a) { consumes *a; ensures *a == 2; }
extern void give7(int *a) { produces *a; ensures *a == 7; }
extern void touch(int *a) { owns *a; }
int f(int *o1) {
    owns *o1;
    ensures result == old(*o1);
}
