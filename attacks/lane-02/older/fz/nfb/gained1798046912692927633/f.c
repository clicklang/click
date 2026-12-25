struct S3 { unsigned short a; signed char b; unsigned char c[2]; };
long f(int p1, unsigned short p2, unsigned short p3, int *q4) {
    struct S3 s5; s5.a = 3; s5.b = 1; s5.c[0] = 2; s5.c[1] = 3;
    struct S3 s6; s6.a = 3; s6.b = 0; s6.c[0] = 1; s6.c[1] = 4;
    s6.b = (15 & q4[2]);
    for (int i7 = 0; i7 != 3; i7 += 1) {
        if (!(q4[2])) break;
        s6.c[1] = s5.a;
    }
    signed char x8 = ((15 % 2) & (p2 | s5.a));
    s5.c[1] = p3;
    p2 = ((3 < q4[0] ? x8 : p1) >> 1);
    return (s6.a);
}
