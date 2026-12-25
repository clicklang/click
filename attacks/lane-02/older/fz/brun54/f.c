long f(int p1, int p2, short *q3) {
    p1 = p1;
    for (int i4 = 0; i4 != 3; i4 += 1) {
        if (p2 < i4 || p1) continue;
        unsigned x5 = 1;
        for (int i6 = 0; i6 < 2; i6++) {
            x5 |= (q3[i6] != i4);
        }
    }
    return p2;
}
