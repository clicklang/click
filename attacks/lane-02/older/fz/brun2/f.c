static int h17_0(unsigned char a0, unsigned char a1) {
    switch ((a1 ^ a0)) {
    case 4:
        a0 = (a1 & a1);
        a1 = a1;
    case 2:
        a0 = a0;
    }
    return (a0 > a1);
}
long f(unsigned long p1, int p2, int p3, unsigned short *q4) {
    p1 = (~255);
    int x5 = (int)p1;
    x5 = (p1 % 2);
    return q4[(x5 & 1)];
}
