verifying "f.c";

int32 f(int16 x, uint8 y) {
    requires -1 <= x;
    requires x <= 16;
    requires 5 <= y;
    requires y <= 6;
    ensures result == 1;
}

