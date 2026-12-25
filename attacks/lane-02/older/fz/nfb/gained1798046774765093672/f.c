static unsigned h7_0(unsigned a0, short a1) {
    return a1;
}
static int h7_1(unsigned short a0, unsigned char a1) {
    return 65535;
}
long f(int p1, int p2, int p3, signed char *q4) {
    int *v5 = &p2;
    int i6 = 0;
    do {
        for (int i7 = 0; i7 != 3; i7 += 1) {
            if ((q4[i7] / 7) != i6) continue;
            if ((p3 == i7 && i7 <= 1) && ((q4[3] >= q4[i6]) && (p2 >= i7))) {
                p1 = h7_1(q4[1], p1);
            } else {
                p3 = 255;
                q4[i6] = (3 ^ (i7 << 7));
            }
            *v5 = 2147483647;
        }
        if ((-5 >= p2 ? 2147483647 : p3) >= 2) {
            q4[i6] *= (p3 / 7);
        } else {
            switch (3) {
            default:
                p3 = (i6 >> 4);
            case 4:
                p3 = (((p2 * -1) / 16) | ((q4[2] % 2) & (-i6)));
                q4[2] = (!1000);
                break;
            case 2:
                p3 = ((short)(p2) - (p3 % 3));
                p3 = p1;
            case 7:
                q4[i6] = q4[i6];
                break;
            }
        }
        i6++;
    } while (i6 < 2);
    switch (100) {
    case 1:
        *v5 = p1;
        break;
    case 3:
        {
            int p2 = 1;
            q4[0] = (unsigned)p2;
        }
        p1 = ((!p2) | (65535 % 3));
        break;
    case 2:
        p3 = (int)p2;
        p1 = (- -1);
        break;
    }
    return (p3 & p3);
}
