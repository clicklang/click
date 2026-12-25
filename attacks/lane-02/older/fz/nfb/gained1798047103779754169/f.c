long f(int p1, unsigned p2, int *q3) {
    int b4[4] = {3, 7, 5, 2};
    int *v5 = &p1;
    b4[(p1 & 3)] |= (b4[0] >> 1);
    p2 += 1;
    b4[(p1 & 3)] = p2;
    for (int i6 = 0; i6 < 2; i6++) {
        for (int i7 = 0; i7 != 3; i7 += 1) {
            if (100 <= q3[(p2 & 3)]) break;
            q3[0] = ((p2 >> 4) / 16);
            p2 = i7;
        }
    }
    b4[0] = (p2 >> 4);
    return (p1 >> 1);
}
