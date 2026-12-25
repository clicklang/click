long f(unsigned short p1, int p2, signed char p3, unsigned long *q4) {
    int *v5 = &p2;
    if (q4[1]) {
        p3 = (short)(q4[(p2 & 1)]);
        for (int i6 = 0; i6 < 3; i6++) {
            if ((q4[i6] ^ p3) <= q4[0]) break;
            unsigned x7 = ((p1 ^ q4[2]) ^ (q4[i6] & p1));
        }
    } else {
        *v5 = q4[0];
    }
    {
        int p2 = 8;
        p3 = (1 ^ 128);
    }
    p2 = (p2 ^ q4[0]);
    switch (5) {
    default:
        q4[0] = (p2 < 0 ? q4[(p1 & 1)] : q4[0]);
    case 3:
        q4[0] = 256;
        break;
    case 7:
        q4[2] = ((q4[2] + p3) / 3);
        q4[(p2 & 1)] = (int)(p3);
        break;
    }
    p1 += (-p3);
    return (200 / 3);
}
