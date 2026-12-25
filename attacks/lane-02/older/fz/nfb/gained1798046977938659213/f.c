long f(int p1, long p2, signed char *q3) {
    q3[0] = ((~15) != p1);
    for (int i4 = 0; i4 != 1; i4 += 1) {
        p1 = (((i4) % 16) >> 2);
        p1 = (p2 >> 4);
        if ((i4 & q3[2]) >= p1) break;
    }
    q3[1] = q3[2];
    {
        long p2 = 256;
        p2 = (p1 != q3[1] ? q3[1] : p1);
    }
    q3[(p1 & 3)] ^= p2;
    return (~-1);
}
