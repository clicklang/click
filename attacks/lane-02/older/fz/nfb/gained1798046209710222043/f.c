static int h16_0(int a0) {
    switch (a0) {
    case 200:
        a0 = ((signed char)1000 + (a0 * 5));
    case 255:
        switch (a0) {
        case 200:
            int x1 = (a0 << 1);
            if ((x1 ^ x1) == -1) {
                int x2 = ((x1 ^ 100) % 16);
            } else {
                x1 = (a0 ^ 7);
            }
            break;
        case 7:
            if (a0) {
                a0 = -1;
                a0 = ((a0 ^ 100) % 7);
            }
            break;
        }
        a0 = (a0 && a0 < a0);
    }
    unsigned short x3 = ((100 ^ a0) >= a0);
    return a0;
}
static unsigned char h16_1(unsigned char a0, unsigned a1) {
    return (long)(a1);
}
long f(int p1, long p2, int p3) {
    if (((p3 == 1) <= 7) || ((p2 > p3 ? p3 : p1) <= p1)) {
        for (int i4 = 0; i4 < 3; i4++) {
            if (p2 > p1) continue;
            p2 = i4;
            for (int i5 = 0; i5 < 3; i5++) {
                p3 = (255 & i5);
                p3 = ((int)(i4) / 16);
                if ((i4 << 2) != p1) continue;
            }
        }
    } else {
        p2 = ((255 + 2147483647) * 3);
    }
    p1 = ((p2 / 7) - (p3 >> 2));
    p3 = (p3 - p2);
    return p1;
}
