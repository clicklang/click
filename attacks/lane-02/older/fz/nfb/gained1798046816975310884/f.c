long f(signed char p1, int p2, short p3) {
    unsigned b4[2] = {1, 2};
    int i5 = 0;
    while (i5 < 2) {
        for (int i6 = 2; i6 >= 0; i6--) {
            if (p2 > i5) break;
            int x7 = (p2 ^ b4[i5 % 2]);
        }
        i5 = i5 + 1;
    }
    if (b4[0] != p3) {
        p3 = ((p1 && p2) << 4);
    }
    unsigned char x8 = ((b4[(p3 & 1)] >> 4) ^ (p1 ? b4[1] : p2));
    return (200 >> 2);
}
