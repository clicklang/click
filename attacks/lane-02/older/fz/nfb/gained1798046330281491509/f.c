static unsigned h22_0(unsigned char a0, int a1) {
    return (a0 / -3);
}
static unsigned char h22_1(unsigned char a0) {
    a0 = (a0 / 16);
    a0 = ((-a0) ^ (a0 ? a0 : a0));
    return (3 >> 4);
}
long f(unsigned char p1, unsigned char p2, unsigned short p3) {
    unsigned short *v4 = &p3;
    for (int i5 = 0; i5 >= 0; i5--) {
        if ((p1 * 3) > i5) break;
        switch ((!15)) {
        case 200:
            p3 = ((int)p2 - (int)(p2));
            if (!(p1)) return (1 + p2);
            break;
        case 2:
            switch (p2) {
            case 7:
                *v4 = ((255 >> 4) & (256 ^ i5));
                p2 = p2;
            case 1:
                p3 = ((p2 & i5) / 3);
            case 5:
                *v4 = (i5 * 5);
                break;
            }
        case 1:
            {
                unsigned short p3 = 256;
                p3 = -1;
            }
            switch (p1) {
            default:
                p1 = ((p2 >= p1) & ((5 ^ i5) + (p3 >> 1)));
                p3 = (p1 ^ 1);
                break;
            case 3:
                *v4 = p1;
                break;
            case 5:
                p2 = (i5 - p3);
                p3 = (p3 <= p1);
                break;
            case 4:
                p2 = -5;
                break;
            }
            break;
        default:
            switch (i5) {
            default:
                p1 = (int)p3;
                break;
            case 4:
                *v4 = ((i5 * 2) ^ (p2 ^ p2));
                break;
            case 3:
                p2 = (p3 & p2);
                break;
            }
            p2 |= (i5 & i5);
            break;
        }
    }
    p2 = (0 & 3);
    for (int i6 = 0; i6 != 3; i6 += 1) {
        if ((p1 >> 1) != p2) goto out;
        p2 = (p3 | i6);
        if (i6 || 65535 != i6) continue;
    }
    *v4 |= (p2 != 100);
    out: return (p3 & p3);
}
