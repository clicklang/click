static short h14_0(short a0) {
    if (a0 <= a0) {
        a0 = a0;
    } else {
        switch ((-a0)) {
        case 5:
            a0 = a0;
        case 1:
            a0 = a0;
            break;
        case 0:
            a0 = (a0 >> 2);
            if (a0 == a0) {
                a0 = (int)(a0);
                unsigned x1 = (short)a0;
            }
            break;
        default:
            a0 = ((a0 + a0) ^ 100);
            break;
        }
        {
            short a0 = 16;
            a0 = a0;
        }
    }
    return a0;
}
long f(unsigned p1, unsigned *q2) {
    for (int i3 = 0; i3 != 2; i3 += 1) {
        q2[(p1 & 1)] = i3;
        for (int i4 = 0; i4 < 2; i4++) {
            if ((p1 % 16) > q2[2]) break;
            p1 = (((-i4) >> 7) * 5);
            if (q2[i4]) {
                p1 = ((q2[i3] ^ p1) << 7);
            } else {
                unsigned char x5 = ((!q2[i3]) / 7);
                q2[i3] = (~2);
            }
        }
    }
    p1 ^= (65535 | q2[2]);
    unsigned char x6 = (p1 == p1);
    int x7 = (q2[(p1 & 1)] ^ p1);
    q2[0] = x6;
    return q2[(x7 & 1)];
}
