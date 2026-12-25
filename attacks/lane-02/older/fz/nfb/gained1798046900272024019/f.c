long f(unsigned short p1) {
    p1 = ((p1 % 3) - ((p1 * 2) - (p1 >> 7)));
    return (short)p1;
}
