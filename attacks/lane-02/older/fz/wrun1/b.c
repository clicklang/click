#include <stdio.h>
#include <unistd.h>
#include <sys/wait.h>
enum es { EA = -1, EB = 200 };
enum eu { UA = 0, UB = 4000000000u };
struct bits0 { unsigned int a : 5; signed int b : 4; signed int c : 1; };
short f0(long p0) { struct bits0 s; s.a = ((short)p0); s.b = (2 >> p0); s.c = (EA + p0); --s.a; s.c *= s.c; return p0; }
unsigned long f1(unsigned short p0) { _Bool x1 = (p0 || p0 ? p0 : p0); int x2 = (-(x1 * EB)); p0++; int x3 = p0++; x3 += (63 ^ x3); return (x1 | p0); }
unsigned short f2(long p0) { p0 /= (-p0); if ((65536 + p0)) { p0 = (32767ul % 256); } return ((long)(-15l)); }
unsigned long f3(long p0) { long x1 = ((7 >> (p0 & 7)) / (p0 | 1)); unsigned long x2 = ((16 + p0) | ((signed char)x1)); unsigned char x3 = (((unsigned)p0) - (p0 >> x1)); return x3; }
unsigned long f4(unsigned short p0) { p0--; short x1 = ((p0 ^ 63) - ((int)p0)); return (p0 / 256); }
long f5(unsigned long p0, unsigned short p1) { enum eu x1 = EB; if ((p1 | p1)) { p1 = (x1 > x1); } p0 |= (x1 < x1); long x2 = ((unsigned short)(16u - p0)); unsigned char x3 = ((1 >> 0) % 8u); return x3; }
int f6(long p0, long p1) { enum es x1 = EA; signed char x2 = ((~p1) % 256); x2 >>= 7; p1--; if ((p1 / 256)) { p1 = (p1 - 2); } return x2; }
unsigned f7(short p0) { p0 >>= (p0 >> (-128ul)); p0 *= (p0 - p0); return p0; }
short f8(unsigned short p0) { p0 >>= 15; p0 <<= 3; return (-(-9223372036854775807l - 1)); }
unsigned f9(unsigned short p0, unsigned char p1) { _Bool x1 = (p0 >> (p0 & 31)); ++p0; signed char x2 = ((unsigned)p0); x1 -= (-p1); return ((_Bool)p0); }
unsigned long f10(int p0) { p0 &= (0 & p0); if (15) { p0 = (p0 | p0); } int x1 = ((1000 << p0) * (p0 > p0)); return ((-2147483647 - 1) | p0); }
unsigned f11(short p0, unsigned char p1) { _Bool x1 = (128 * p1); unsigned long x2 = x1; int x3 = ((x2 - UA) >> 0); return 3l; }
struct bits12 { unsigned int a : 3; unsigned b : 1; signed int c : 16; };
int f12(unsigned short p0) { struct bits12 s; s.a = (p0 ^ p0); s.b = ((unsigned long)p0); s.c = (p0 > (-0)); s.b *= (s.a >> 31); short x1 = (s.c << 7); if ((s.c & s.b)) { s.a = (x1 - s.c); } int x2 = ((short)(4294967295u * p0)); return x2; }
long f13(unsigned p0) { if ((p0 | EA)) { p0 = (-p0); } --p0; return (63 ^ p0); }
signed char f14(unsigned p0, unsigned char p1) { p0 -= UB; p0 += (1ul / (EB | 1)); return ((-128) + p0); }
unsigned f15(signed char p0) { unsigned long x1 = (((unsigned)128) ^ (p0 << (p0 & 63))); return x1; }
signed char f16(unsigned short p0, short p1) { p0 /= (8 + p0); if ((!0)) { p0 = (p1 * p1); } return (p1 % -1); }
short f17(int p0) { p0 /= (EA || p0 ? p0 : p0); return p0; }
struct bits18 { signed int a : 7; unsigned b : 9; unsigned c : 31; };
int f18(int p0) { struct bits18 s; s.a = ((-9223372036854775807l - 1) + 128); s.b = (p0 * 1000u); s.c = (p0 <= p0); s.b %= (~EB); if (EB) { s.c = (4294967295u + s.b); } s.a += s.b; return p0; }
long f19(signed char p0, int p1) { int x1 = (~(p0 << 7)); p0 <<= ((-9223372036854775807l - 1) | 0); return x1; }
unsigned f20(int p0) { signed char x1 = p0; return (-1); }
short f21(long p0) { p0 &= ((-127) >> (8 & 15)); if ((2 + p0)) { p0 = (7 * p0); } signed char x1 = ((p0 ^ p0) - p0); return x1; }
unsigned f22(int p0, int p1) { enum eu x1 = EA; x1 += ((_Bool)x1); p1 |= 128ul; unsigned long x2 = p1--; return (5u << 32); }
unsigned long f23(unsigned short p0, short p1) { unsigned x1 = ++p0; x1 *= p0; return x1; }
unsigned f24(signed char p0, long p1) { if ((5ul * p1)) { p1 = (-127ul); } unsigned short x1 = --p1; return x1; }
int f25(unsigned long p0) { --p0; int x1 = ((4294967295u ^ p0) / (-7)); signed char x2 = --p0; return x2; }
unsigned long f26(unsigned p0) { p0 /= (~EA); return p0; }
signed char f27(unsigned long p0, signed char p1) { unsigned long x1 = ((unsigned short)(32u * 256u)); p0 &= (~x1); int x2 = ((int)(4294967295u - 1)); return (p0 > p0); }
unsigned f28(unsigned long p0, signed char p1) { short x1 = --p1; unsigned x2 = ((-127) % x1); unsigned x3 = ((p1 + p0) >> 7); x2--; return x3; }
struct bits29 { int a : 3; signed int b : 4; int c : 3; };
unsigned f29(unsigned short p0) { struct bits29 s; s.a = (8 >> 15); s.b = 1; s.c = p0; _Bool x1 = (65536 & s.c); unsigned char x2 = ++p0; return x2; }
unsigned f30(unsigned p0) { if (((long)p0)) { p0 = (p0 % -1); } return p0; }
int f31(long p0) { p0++; --p0; return p0; }
long f32(unsigned long p0) { signed char x1 = p0; p0--; p0 &= ((-3) - x1); return (p0 - x1); }
struct bits33 { unsigned a : 1; unsigned b : 9; unsigned int c : 16; };
unsigned f33(long p0) { struct bits33 s; s.a = p0; s.b = (p0 & p0); s.c = ((short)p0); s.b *= (-1ul); --s.a; return p0; }
signed char f34(long p0, short p1) { --p1; signed char x1 = p1; unsigned long x2 = p1--; return (p1 && 1 ? x2 : (-0l)); }
unsigned long f35(unsigned p0) { unsigned x1 = ((p0 * p0) <= p0); return (p0 >> (127 & 63)); }
struct bits36 { unsigned a : 3; unsigned b : 8; int c : 16; };
unsigned f36(long p0) { struct bits36 s; s.a = (p0 >> p0); s.b = (~p0); s.c = (p0 - p0); unsigned long x1 = ((s.b * s.a) >> 0); return x1; }
int f37(unsigned char p0) { _Bool x1 = (p0 | p0); int x2 = ((x1 - EB) + 5); if (((unsigned)p0)) { p0 = (p0 == 8ul ? x2 : x2); } p0 |= (p0 * 1000); if ((p0 + p0)) { x1 = 1; } return (x2 >> (p0 & 15)); }
short f38(int p0) { unsigned short x1 = ((~p0) & ((-3ul) & p0)); return (x1 >> (p0 & 63)); }
long f39(unsigned short p0) { int x1 = p0; unsigned short x2 = (-2147483647 - 1); return x1; }
int f40(long p0) { _Bool x1 = p0; long x2 = ((x1 ^ x1) | (p0 * p0)); return x2; }
unsigned f41(unsigned char p0, unsigned short p1) { p0 %= 0ul; p1 %= (p1 + p0); return (p0 & p1); }
struct bits42 { int a : 5; unsigned b : 4; int c : 1; };
signed char f42(unsigned short p0, unsigned p1) { struct bits42 s; s.a = (p1 / 256); s.b = (2 >> p1); s.c = (p1 != p0); if (((signed char)s.a)) { s.a = (p1 << (p1 & 7)); } return p1; }
int f43(int p0) { short x1 = (!(p0 % 3)); x1 &= (65536u & EB); return x1; }
struct bits44 { unsigned int a : 3; unsigned b : 4; unsigned c : 31; };
unsigned long f44(unsigned short p0) { struct bits44 s; s.a = (-8); s.b = p0; s.c = (p0 + p0); _Bool x1 = (s.b - s.b); --s.b; return ((unsigned short)x1); }
signed char f45(unsigned long p0, long p1) { p1--; ++p1; p1 &= (p1 >> (p1 & 15)); unsigned long x1 = ((short)(127 >> (p1 & 63))); return x1; }
signed char f46(unsigned char p0) { unsigned long x1 = (-(p0 - p0)); ++x1; long x2 = x1; return (x2 - x2); }
unsigned f47(signed char p0, short p1) { long x1 = p0; x1++; unsigned char x2 = p0; return x2; }
unsigned short f48(unsigned long p0, unsigned char p1) { p0 ^= ((-65535u) & p1); if ((p1 % (p1 | 1))) { p0 = ((long)p0); } return p1; }
struct bits49 { signed int a : 5; int b : 4; int c : 31; };
long f49(int p0) { struct bits49 s; s.a = ((-1ul) | p0); s.b = ((long)p0); s.c = (65536 & 65535); --s.c; return p0; }
signed char f50(int p0) { unsigned char x1 = (((short)4294967295u) - (p0 % p0)); ++p0; short x2 = x1--; return x2; }
struct bits51 { unsigned int a : 1; unsigned int b : 9; unsigned int c : 3; };
unsigned char f51(int p0) { struct bits51 s; s.a = (63 > EB); s.b = (!p0); s.c = (p0 & (-31l)); s.a++; s.c <<= (s.a ^ s.c); s.a -= (s.b + s.a); return p0; }
unsigned long f52(long p0) { long x1 = ((UA / 256) % (p0 | 1)); unsigned long x2 = (~(p0 - p0)); x2 /= x1; return ((-65535l) * 2147483647l); }
long f53(int p0, int p1) { _Bool x1 = (p0 % (-7)); long x2 = ((p1 + p0) % x1); unsigned char x3 = (((signed char)p0) + (x1 / x2)); long x4 = (((short)x1) - (-p0)); unsigned long x5 = p1; return x2; }
unsigned short f54(int p0, unsigned p1) { enum es x1 = EA; x1 |= (256 >> x1); --p1; return x1; }
short f55(int p0, unsigned long p1) { enum eu x1 = EB; int x2 = ((x1 >> EB) % 5ul); return p0; }
unsigned long f56(int p0) { unsigned char x1 = ++p0; p0++; return ((unsigned)x1); }
unsigned short f57(unsigned char p0) { int x1 = (1l & p0); unsigned short x2 = ((x1 * p0) / -1); return ((unsigned char)(-63)); }
struct bits58 { unsigned a : 1; unsigned b : 12; int c : 3; };
unsigned f58(signed char p0, unsigned p1) { struct bits58 s; s.a = (p1 || p0 ? p1 : EB); s.b = (1 | p1); s.c = ((unsigned char)31); unsigned short x1 = ((long)p1); long x2 = ((p1 % -1) + (s.c == p0)); if ((p1 < p0 ? x1 : 255)) { s.a = ((signed char)s.b); } s.c -= p1; return x2; }
struct bits59 { unsigned int a : 1; unsigned b : 4; int c : 1; };
signed char f59(int p0) { struct bits59 s; s.a = ((long)(-5)); s.b = (p0 - p0); s.c = (p0 == p0 ? p0 : (-1)); unsigned short x1 = s.b++; s.c++; unsigned char x2 = ((x1 - s.b) ^ (7ul / 256)); unsigned x3 = ((p0 - x2) >> s.c); return x3; }
#define R(e) do{ fflush(stdout); int s; if(!fork()){ e; fflush(stdout); _exit(0);} wait(&s); if(s) { printf("U\n"); fflush(stdout);} }while(0)
int main(void){
R(printf("%ld\n",(long)f0((long)(4611686018427387904l))));
R(printf("%ld\n",(long)f0((long)(4611686018427387905l))));
R(printf("%lu\n",(unsigned long)f1((unsigned short)(200l))));
R(printf("%lu\n",(unsigned long)f2((long)(-9223372036854775807l-1))));
R(printf("%lu\n",(unsigned long)f3((long)(32l))));
R(printf("%lu\n",(unsigned long)f4((unsigned short)(0l))));
R(printf("%lu\n",(unsigned long)f4((unsigned short)(1l))));
R(printf("%ld\n",(long)f5((unsigned long)(31l),(unsigned short)(32767l))));
R(printf("%ld\n",(long)f6((long)(200l),(long)(2l))));
R(printf("%ld\n",(long)f6((long)(200l),(long)(3l))));
R(printf("%ld\n",(long)f6((long)(200l),(long)(4l))));
R(printf("%lu\n",(unsigned long)f7((short)(127l))));
R(printf("%lu\n",(unsigned long)f7((short)(128l))));
R(printf("%ld\n",(long)f8((unsigned short)(0l))));
R(printf("%lu\n",(unsigned long)f9((unsigned short)(65534l),(unsigned char)(7l))));
R(printf("%lu\n",(unsigned long)f10((int)(127l))));
R(printf("%lu\n",(unsigned long)f10((int)(128l))));
R(printf("%lu\n",(unsigned long)f11((short)(32766l),(unsigned char)(127l))));
R(printf("%lu\n",(unsigned long)f11((short)(32766l),(unsigned char)(128l))));
R(printf("%lu\n",(unsigned long)f11((short)(32766l),(unsigned char)(129l))));
R(printf("%ld\n",(long)f12((unsigned short)(63l))));
R(printf("%ld\n",(long)f13((unsigned)(63l))));
R(printf("%ld\n",(long)f13((unsigned)(64l))));
R(printf("%ld\n",(long)f13((unsigned)(65l))));
R(printf("%ld\n",(long)f14((unsigned)(2147483648l),(unsigned char)(200l))));
R(printf("%ld\n",(long)f14((unsigned)(2147483648l),(unsigned char)(201l))));
R(printf("%ld\n",(long)f14((unsigned)(2147483648l),(unsigned char)(202l))));
R(printf("%lu\n",(unsigned long)f15((signed char)(3l))));
R(printf("%lu\n",(unsigned long)f15((signed char)(4l))));
R(printf("%ld\n",(long)f16((unsigned short)(31l),(short)(32l))));
R(printf("%ld\n",(long)f17((int)(127l))));
R(printf("%ld\n",(long)f17((int)(128l))));
R(printf("%ld\n",(long)f18((int)(-2l))));
R(printf("%ld\n",(long)f18((int)(-1l))));
R(printf("%ld\n",(long)f18((int)(0l))));
R(printf("%ld\n",(long)f19((signed char)(126l),(int)(1073741823l))));
R(printf("%ld\n",(long)f19((signed char)(127l),(int)(1073741823l))));
R(printf("%lu\n",(unsigned long)f20((int)(255l))));
R(printf("%lu\n",(unsigned long)f20((int)(256l))));
R(printf("%ld\n",(long)f21((long)(63l))));
R(printf("%lu\n",(unsigned long)f22((int)(255l),(int)(-2147483647l))));
R(printf("%lu\n",(unsigned long)f23((unsigned short)(31l),(short)(32767l))));
R(printf("%lu\n",(unsigned long)f24((signed char)(1l),(long)(-1l))));
R(printf("%lu\n",(unsigned long)f24((signed char)(1l),(long)(0l))));
R(printf("%lu\n",(unsigned long)f24((signed char)(2l),(long)(-1l))));
R(printf("%lu\n",(unsigned long)f24((signed char)(2l),(long)(0l))));
R(printf("%ld\n",(long)f25((unsigned long)(18446744073709551615ul))));
R(printf("%lu\n",(unsigned long)f26((unsigned)(128l))));
R(printf("%ld\n",(long)f27((unsigned long)(128l),(signed char)(31l))));
R(printf("%ld\n",(long)f27((unsigned long)(128l),(signed char)(32l))));
R(printf("%ld\n",(long)f27((unsigned long)(128l),(signed char)(33l))));
R(printf("%lu\n",(unsigned long)f28((unsigned long)(32l),(signed char)(63l))));
R(printf("%lu\n",(unsigned long)f29((unsigned short)(255l))));
R(printf("%lu\n",(unsigned long)f29((unsigned short)(256l))));
R(printf("%lu\n",(unsigned long)f30((unsigned)(4294967295l))));
R(printf("%ld\n",(long)f31((long)(128l))));
R(printf("%ld\n",(long)f32((unsigned long)(200l))));
R(printf("%lu\n",(unsigned long)f33((long)(63l))));
R(printf("%ld\n",(long)f34((long)(1l),(short)(32l))));
R(printf("%ld\n",(long)f34((long)(1l),(short)(33l))));
R(printf("%ld\n",(long)f34((long)(1l),(short)(34l))));
R(printf("%lu\n",(unsigned long)f35((unsigned)(3l))));
R(printf("%lu\n",(unsigned long)f36((long)(0l))));
R(printf("%lu\n",(unsigned long)f36((long)(1l))));
R(printf("%lu\n",(unsigned long)f36((long)(2l))));
R(printf("%ld\n",(long)f37((unsigned char)(255l))));
R(printf("%ld\n",(long)f38((int)(3l))));
R(printf("%ld\n",(long)f39((unsigned short)(128l))));
R(printf("%ld\n",(long)f39((unsigned short)(129l))));
R(printf("%ld\n",(long)f40((long)(255l))));
R(printf("%lu\n",(unsigned long)f41((unsigned char)(128l),(unsigned short)(65534l))));
R(printf("%lu\n",(unsigned long)f41((unsigned char)(128l),(unsigned short)(65535l))));
R(printf("%ld\n",(long)f42((unsigned short)(2l),(unsigned)(7l))));
R(printf("%ld\n",(long)f42((unsigned short)(3l),(unsigned)(7l))));
R(printf("%ld\n",(long)f42((unsigned short)(4l),(unsigned)(7l))));
R(printf("%ld\n",(long)f43((int)(65535l))));
R(printf("%lu\n",(unsigned long)f44((unsigned short)(65535l))));
R(printf("%ld\n",(long)f45((unsigned long)(63l),(long)(2l))));
R(printf("%ld\n",(long)f45((unsigned long)(63l),(long)(3l))));
R(printf("%ld\n",(long)f45((unsigned long)(64l),(long)(2l))));
R(printf("%ld\n",(long)f45((unsigned long)(64l),(long)(3l))));
R(printf("%ld\n",(long)f46((unsigned char)(0l))));
R(printf("%ld\n",(long)f46((unsigned char)(1l))));
R(printf("%ld\n",(long)f46((unsigned char)(2l))));
R(printf("%lu\n",(unsigned long)f47((signed char)(127l),(short)(127l))));
R(printf("%lu\n",(unsigned long)f48((unsigned long)(31l),(unsigned char)(2l))));
R(printf("%lu\n",(unsigned long)f48((unsigned long)(32l),(unsigned char)(2l))));
R(printf("%lu\n",(unsigned long)f48((unsigned long)(33l),(unsigned char)(2l))));
R(printf("%ld\n",(long)f49((int)(255l))));
R(printf("%ld\n",(long)f49((int)(256l))));
R(printf("%ld\n",(long)f49((int)(257l))));
R(printf("%ld\n",(long)f50((int)(31l))));
R(printf("%lu\n",(unsigned long)f51((int)(3l))));
R(printf("%lu\n",(unsigned long)f52((long)(255l))));
R(printf("%ld\n",(long)f53((int)(32l),(int)(1073741823l))));
R(printf("%ld\n",(long)f53((int)(33l),(int)(1073741823l))));
R(printf("%lu\n",(unsigned long)f54((int)(127l),(unsigned)(1l))));
R(printf("%lu\n",(unsigned long)f54((int)(127l),(unsigned)(2l))));
R(printf("%ld\n",(long)f55((int)(63l),(unsigned long)(63l))));
R(printf("%ld\n",(long)f55((int)(63l),(unsigned long)(64l))));
R(printf("%lu\n",(unsigned long)f56((int)(200l))));
R(printf("%lu\n",(unsigned long)f57((unsigned char)(127l))));
R(printf("%lu\n",(unsigned long)f58((signed char)(-128l),(unsigned)(255l))));
R(printf("%ld\n",(long)f59((int)(0l))));
}
