#include <stdio.h>
#include <unistd.h>
#include <sys/wait.h>
enum es { EA = -1, EB = 200 };
enum eu { UA = 0, UB = 4000000000u };
struct bits0 { unsigned int a : 7; unsigned int b : 12; unsigned c : 31; };
int f0(unsigned char p0) { struct bits0 s; s.a = p0; s.b = (p0 + 65535l); s.c = (UB == 128); _Bool x1 = ((65536 + s.c) << s.c); s.b -= (!p0); return x1; }
short f1(unsigned p0) { _Bool x1 = p0; short x2 = ((signed char)((unsigned short)p0)); x2 += x2; signed char x3 = (!!(16l / 256)); return (-x3); }
unsigned short f2(unsigned char p0, unsigned long p1) { if ((p0 + (-63l))) { p1 = p0; } p1 /= (p0 / -1); p0--; return p1; }
unsigned f3(short p0, long p1) { p0 &= (EA * 32l); unsigned x1 = ((p0 - p0) - (p1 ^ 2)); return x1; }
struct bits4 { signed int a : 1; unsigned int b : 8; unsigned c : 3; };
int f4(unsigned long p0) { struct bits4 s; s.a = (-p0); s.b = ((-8u) - p0); s.c = (-p0); enum eu x1 = EA; s.b %= (!s.c); signed char x2 = ((unsigned)s.c); s.b += (p0 >> 0); signed char x3 = ((x2 | x2) >> 63); return (s.a * EA); }
struct bits5 { signed int a : 5; unsigned int b : 8; unsigned int c : 3; };
unsigned long f5(unsigned long p0) { struct bits5 s; s.a = (p0 == 18446744073709551615ul); s.b = (p0 >> (p0 & 63)); s.c = (p0 * p0); unsigned x1 = ((short)(s.b >> 128ul)); unsigned long x2 = --p0; x1--; return ((unsigned short)x1); }
struct bits6 { int a : 1; signed int b : 8; signed int c : 16; };
int f6(int p0) { struct bits6 s; s.a = ((unsigned)p0); s.b = p0; s.c = (p0 >> (p0 & 63)); signed char x1 = ((s.a << s.a) & ((unsigned long)s.b)); int x2 = ((unsigned short)(63 % (-7))); return x2; }
unsigned short f7(int p0) { ++p0; int x1 = p0; short x2 = EA; x1 ^= (x1 | x1); return (2l / (-7)); }
struct bits8 { unsigned a : 1; signed int b : 8; unsigned int c : 16; };
unsigned long f8(short p0, int p1) { struct bits8 s; s.a = (-p0); s.b = (p1 * p0); s.c = p1; p0 ^= 15; return ((short)32767); }
struct bits9 { int a : 1; unsigned int b : 8; signed int c : 16; };
long f9(unsigned long p0) { struct bits9 s; s.a = (65536u - p0); s.b = (p0 >> (p0 & 7)); s.c = (p0 % (-7)); s.b &= (1l * (-9223372036854775807l - 1)); s.a--; unsigned x1 = EB; return x1; }
unsigned long f10(int p0) { int x1 = ((0 + p0) & (p0 ^ 15l)); int x2 = ((p0 - 31ul) ^ (p0 - 2147483647)); return (x2 > x1); }
int f11(int p0) { _Bool x1 = ((-8) - p0); if ((x1 - x1)) { x1 = (x1 ^ p0); } return x1; }
unsigned long f12(int p0) { short x1 = p0; unsigned short x2 = ((x1 - p0) ^ 1); unsigned char x3 = ((p0 <= x1) >> x1); return (x1 ^ x3); }
unsigned short f13(unsigned char p0, int p1) { if (((int)p1)) { p1 = (-(-63l)); } p1 <<= (p0 ^ p1); p0 ^= (p0 + 3); return p1; }
int f14(int p0) { p0 <<= (18446744073709551615ul & p0); return (p0 - p0); }
unsigned f15(int p0, unsigned long p1) { short x1 = ((p0 << ((-2147483647) & 7)) - (0 % 256)); unsigned char x2 = ((p1 | x1) << 8); --p0; return x2; }
unsigned char f16(int p0, unsigned long p1) { signed char x1 = (p1 - (255 >> (p1 & 63))); unsigned short x2 = x1++; x2 |= (65536 / (-7)); ++p1; return x2; }
unsigned long f17(unsigned short p0, unsigned short p1) { int x1 = ((p0 >> p0) >> 15); if ((p1 - p1)) { x1 = (p0 * p0); } return x1; }
unsigned f18(unsigned long p0, int p1) { long x1 = ((p0 >> (15ul & 7)) & (p1 - p0)); unsigned char x2 = ((p0 / 3) >> p1); return x2; }
int f19(int p0, unsigned char p1) { --p1; int x1 = ((p1 * 255l) - (p1 / -1)); unsigned char x2 = (p0 >> ((7 - p1) & 31)); return x2; }
long f20(long p0) { long x1 = ((p0 / 256) | (p0 + p0)); x1++; signed char x2 = (x1 >> ((p0 >> p0) & 63)); return (p0 + 2ul); }
unsigned short f21(int p0, int p1) { p1 <<= (p0 | (-8)); p0 &= (p0 + p0); unsigned x1 = --p0; return (p0 & p0); }
struct bits22 { unsigned a : 2; unsigned int b : 8; unsigned c : 1; };
int f22(short p0) { struct bits22 s; s.a = (p0 < p0); s.b = (p0 >> 8); s.c = (p0 - p0); int x1 = --p0; unsigned x2 = ((1000 >> 0) + (s.a >> s.a)); s.c |= (!!65536l); return x2; }
short f23(unsigned long p0) { if ((p0 + p0)) { p0 = (p0 > p0); } return (p0 | 65536ul); }
int f24(unsigned long p0) { p0 >>= (65535 << p0); p0--; long x1 = p0; return x1; }
signed char f25(long p0) { p0--; if ((p0 ^ p0)) { p0 = (7ul - p0); } if ((p0 % 256)) { p0 = (p0 + 4294967296l); } p0 <<= 1; return p0; }
unsigned char f26(unsigned short p0, unsigned short p1) { _Bool x1 = (-63u); return x1; }
struct bits27 { unsigned a : 5; unsigned int b : 4; signed int c : 16; };
unsigned short f27(unsigned p0) { struct bits27 s; s.a = (p0 >> p0); s.b = (p0 % (p0 | 1)); s.c = (~p0); s.b += (p0 & p0); --s.b; return (s.b << 0); }
signed char f28(signed char p0) { unsigned short x1 = p0--; p0 &= ((unsigned)63u); p0--; return x1; }
long f29(unsigned char p0) { enum eu x1 = EA; x1 += (p0 << (128ul & 15)); unsigned x2 = --p0; short x3 = (((long)(-5)) & (x2 + x2)); --x1; return x3; }
int f30(unsigned short p0) { p0 += (p0 < p0 ? p0 : p0); return p0; }
struct bits31 { int a : 2; unsigned b : 4; unsigned c : 31; };
unsigned f31(int p0, unsigned short p1) { struct bits31 s; s.a = (p1 / (-7)); s.b = (p1 ^ p1); s.c = (!p0); int x1 = (!(s.b / (-7))); int x2 = ((s.c - 128) / (-65536ul)); s.a /= (s.c - p0); return (s.c + 32767); }
struct bits32 { unsigned a : 2; int b : 9; unsigned int c : 31; };
signed char f32(int p0, unsigned p1) { struct bits32 s; s.a = (p1 - p0); s.b = (~p0); s.c = p1; s.c -= (s.c - p0); unsigned long x1 = ((s.b * 31) * (s.c & p1)); signed char x2 = ((s.a >> 15) > (63ul ^ s.b)); return (!s.c); }
unsigned char f33(int p0) { unsigned short x1 = (-(p0 << 15)); int x2 = ((p0 << (p0 & 31)) * (x1 / (-7))); --x2; signed char x3 = p0--; return x3; }
struct bits34 { unsigned a : 2; int b : 9; int c : 31; };
unsigned long f34(short p0) { struct bits34 s; s.a = p0; s.b = p0; s.c = (p0 + p0); s.b &= (p0 < 65535u); s.c++; unsigned x1 = p0++; int x2 = ((31 ^ p0) >> 3); return (!!s.b); }
struct bits35 { int a : 2; unsigned int b : 1; unsigned int c : 16; };
short f35(unsigned long p0, unsigned long p1) { struct bits35 s; s.a = (!!32l); s.b = ((unsigned)p0); s.c = (p0 / (p0 | 1)); unsigned short x1 = s.c; unsigned short x2 = (UB ^ EA); unsigned short x3 = ((p0 | 7) >> 1); unsigned x4 = (-(p0 ^ s.a)); return (s.b | x2); }
struct bits36 { unsigned a : 5; int b : 12; signed int c : 16; };
int f36(unsigned char p0) { struct bits36 s; s.a = (-p0); s.b = (p0 | p0); s.c = (p0 >> p0); unsigned char x1 = p0; s.a &= (p0 < s.b); p0 += (s.a / 3); int x2 = (s.c - (x1 + x1)); return x2; }
struct bits37 { unsigned int a : 5; unsigned b : 9; signed int c : 3; };
long f37(long p0, unsigned long p1) { struct bits37 s; s.a = (EA * p0); s.b = p1; s.c = p1; signed char x1 = ((s.b * 65536ul) / -1); short x2 = ((unsigned char)s.c); s.c |= (s.b >> 15); return (p0 ^ x2); }
unsigned long f38(long p0) { p0 *= (-p0); signed char x1 = ((p0 % -1) << 32); p0 /= ((long)p0); return ((unsigned short)x1); }
unsigned short f39(unsigned char p0) { p0--; unsigned x1 = (((unsigned)p0) + p0); int x2 = --p0; long x3 = ((4294967296l | 2) + x1); return (x3 ^ 255); }
signed char f40(unsigned p0, short p1) { signed char x1 = ((p0 - 4294967296l) % 3); p0 /= (x1 > p0); long x2 = (!!(x1 || p0 ? x1 : x1)); unsigned x3 = ++x1; return (18446744073709551615ul / (-7)); }
unsigned short f41(signed char p0) { if (p0) { p0 = (32u + (-8)); } p0 |= (p0 ^ p0); return ((short)1000); }
signed char f42(unsigned char p0) { unsigned x1 = (~(p0 ^ p0)); return x1; }
signed char f43(unsigned long p0, signed char p1) { signed char x1 = ((unsigned short)(1u + p0)); if ((x1 + x1)) { p0 = ((-9223372036854775807l - 1) % (16l | 1)); } p1 ^= (x1 << (p0 & 15)); unsigned short x2 = (-(x1 >> (UA & 31))); return x2; }
unsigned long f44(unsigned p0) { _Bool x1 = 2u; x1 >>= 3; unsigned x2 = ++p0; unsigned x3 = --p0; unsigned x4 = ((127 >> x2) - 7); return x4; }
struct bits45 { unsigned a : 3; int b : 12; int c : 1; };
unsigned f45(int p0) { struct bits45 s; s.a = (-UA); s.b = (p0 + p0); s.c = (p0 / 3); s.b -= (s.a << 63); unsigned x1 = (EA * (p0 % (-1l))); return x1; }
short f46(int p0) { signed char x1 = (!(~p0)); signed char x2 = ++p0; --x2; unsigned char x3 = ((p0 - x1) * (p0 ^ x2)); return x3; }
short f47(unsigned p0) { _Bool x1 = (p0 == p0); unsigned char x2 = p0--; if (((signed char)x2)) { x1 = (p0 + x1); } x1 += (UB * 256); return x2; }
int f48(short p0, unsigned char p1) { ++p1; unsigned short x1 = ((p0 < p1 ? p1 : p0) <= (-32l)); return x1; }
unsigned long f49(unsigned p0, signed char p1) { p1 >>= (1000ul << 3); unsigned long x1 = EA; signed char x2 = ((p0 && x1 ? p1 : x1) | (p1 % -1)); unsigned long x3 = ((p0 + p1) >> x1); return (p1 >> (x3 & 63)); }
short f50(unsigned short p0, unsigned p1) { unsigned x1 = ((p0 + p0) ^ 65536l); signed char x2 = (!!(2l << 32)); p1--; return x2; }
signed char f51(signed char p0, unsigned char p1) { p0 += (1 | p0); p0 <<= 7; return (3l + p1); }
unsigned char f52(unsigned char p0) { _Bool x1 = (-1ul); signed char x2 = x1++; long x3 = (!!(5 | x1)); return x3; }
short f53(unsigned short p0) { if (((unsigned short)p0)) { p0 = p0; } return p0; }
struct bits54 { signed int a : 1; unsigned b : 8; unsigned int c : 3; };
unsigned f54(unsigned long p0, unsigned short p1) { struct bits54 s; s.a = (p1 != p1); s.b = (p1 % 3); s.c = (p1 >> 1u); if ((s.a - 16)) { s.a = (15 / (-7)); } if ((s.a | s.c)) { s.c = (s.b == s.c ? s.c : s.c); } return (15l | 31); }
unsigned char f55(unsigned char p0) { p0 %= (p0 ^ p0); p0 <<= 32767u; p0 *= 1; return p0; }
struct bits56 { unsigned a : 5; unsigned b : 9; int c : 16; };
unsigned long f56(int p0) { struct bits56 s; s.a = (p0 == p0 ? 255 : p0); s.b = (p0 < p0); s.c = (p0 + 1000ul); _Bool x1 = (s.b ^ s.b); s.a += (0 & s.a); ++x1; return (2147483647 | s.b); }
unsigned short f57(int p0) { p0 += (p0 ^ p0); unsigned x1 = ++p0; return x1; }
unsigned f58(unsigned long p0) { p0 %= (p0 == 1 ? p0 : 4294967296l); unsigned x1 = (((-65535l) ^ p0) ^ ((unsigned long)1u)); x1--; signed char x2 = (!(~p0)); return (-x2); }
int f59(unsigned p0) { int x1 = p0; int x2 = ((~x1) * (256 && x1 ? p0 : x1)); return x2; }
#define R(e) do{ fflush(stdout); int s; if(!fork()){ e; fflush(stdout); _exit(0);} wait(&s); if(s) { printf("U\n"); fflush(stdout);} }while(0)
int main(void){
R(printf("%ld\n",(long)f0((unsigned char)(255l))));
R(printf("%ld\n",(long)f1((unsigned)(256l))));
R(printf("%lu\n",(unsigned long)f2((unsigned char)(128l),(unsigned long)(255l))));
R(printf("%lu\n",(unsigned long)f3((short)(32767l),(long)(9223372036854775806l))));
R(printf("%ld\n",(long)f4((unsigned long)(65535l))));
R(printf("%lu\n",(unsigned long)f5((unsigned long)(63l))));
R(printf("%ld\n",(long)f6((int)(63l))));
R(printf("%ld\n",(long)f6((int)(64l))));
R(printf("%lu\n",(unsigned long)f7((int)(1073741824l))));
R(printf("%lu\n",(unsigned long)f8((short)(127l),(int)(32l))));
R(printf("%lu\n",(unsigned long)f8((short)(127l),(int)(33l))));
R(printf("%lu\n",(unsigned long)f8((short)(127l),(int)(34l))));
R(printf("%lu\n",(unsigned long)f8((short)(128l),(int)(32l))));
R(printf("%lu\n",(unsigned long)f8((short)(128l),(int)(33l))));
R(printf("%lu\n",(unsigned long)f8((short)(128l),(int)(34l))));
R(printf("%lu\n",(unsigned long)f8((short)(129l),(int)(32l))));
R(printf("%lu\n",(unsigned long)f8((short)(129l),(int)(33l))));
R(printf("%lu\n",(unsigned long)f8((short)(129l),(int)(34l))));
R(printf("%ld\n",(long)f9((unsigned long)(256l))));
R(printf("%ld\n",(long)f9((unsigned long)(257l))));
R(printf("%ld\n",(long)f9((unsigned long)(258l))));
R(printf("%lu\n",(unsigned long)f10((int)(-2147483647l))));
R(printf("%ld\n",(long)f11((int)(1l))));
R(printf("%ld\n",(long)f11((int)(2l))));
R(printf("%ld\n",(long)f11((int)(3l))));
R(printf("%lu\n",(unsigned long)f12((int)(2147483646l))));
R(printf("%lu\n",(unsigned long)f12((int)(2147483647l))));
R(printf("%lu\n",(unsigned long)f13((unsigned char)(127l),(int)(32l))));
R(printf("%ld\n",(long)f14((int)(2147483646l))));
R(printf("%lu\n",(unsigned long)f15((int)(200l),(unsigned long)(7l))));
R(printf("%lu\n",(unsigned long)f15((int)(200l),(unsigned long)(8l))));
R(printf("%lu\n",(unsigned long)f15((int)(200l),(unsigned long)(9l))));
R(printf("%lu\n",(unsigned long)f15((int)(201l),(unsigned long)(7l))));
R(printf("%lu\n",(unsigned long)f15((int)(201l),(unsigned long)(8l))));
R(printf("%lu\n",(unsigned long)f15((int)(201l),(unsigned long)(9l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483648l),(unsigned long)(127l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483648l),(unsigned long)(128l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483648l),(unsigned long)(129l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483647l),(unsigned long)(127l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483647l),(unsigned long)(128l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483647l),(unsigned long)(129l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483646l),(unsigned long)(127l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483646l),(unsigned long)(128l))));
R(printf("%lu\n",(unsigned long)f16((int)(-2147483646l),(unsigned long)(129l))));
R(printf("%lu\n",(unsigned long)f17((unsigned short)(65535l),(unsigned short)(32768l))));
R(printf("%lu\n",(unsigned long)f18((unsigned long)(200l),(int)(2147483647l))));
R(printf("%lu\n",(unsigned long)f18((unsigned long)(201l),(int)(2147483647l))));
R(printf("%lu\n",(unsigned long)f18((unsigned long)(202l),(int)(2147483647l))));
R(printf("%ld\n",(long)f19((int)(256l),(unsigned char)(255l))));
R(printf("%ld\n",(long)f19((int)(257l),(unsigned char)(255l))));
R(printf("%ld\n",(long)f20((long)(-9223372036854775807l))));
R(printf("%ld\n",(long)f20((long)(-9223372036854775806l))));
R(printf("%lu\n",(unsigned long)f21((int)(0l),(int)(127l))));
R(printf("%lu\n",(unsigned long)f21((int)(0l),(int)(128l))));
R(printf("%ld\n",(long)f22((short)(256l))));
R(printf("%ld\n",(long)f22((short)(257l))));
R(printf("%ld\n",(long)f23((unsigned long)(200l))));
R(printf("%ld\n",(long)f23((unsigned long)(201l))));
R(printf("%ld\n",(long)f23((unsigned long)(202l))));
R(printf("%ld\n",(long)f24((unsigned long)(9223372036854775808ul))));
R(printf("%ld\n",(long)f25((long)(127l))));
R(printf("%ld\n",(long)f25((long)(128l))));
R(printf("%lu\n",(unsigned long)f26((unsigned short)(1l),(unsigned short)(0l))));
R(printf("%lu\n",(unsigned long)f27((unsigned)(1l))));
R(printf("%ld\n",(long)f28((signed char)(-1l))));
R(printf("%ld\n",(long)f28((signed char)(0l))));
R(printf("%ld\n",(long)f28((signed char)(1l))));
R(printf("%ld\n",(long)f29((unsigned char)(255l))));
R(printf("%ld\n",(long)f30((unsigned short)(3l))));
R(printf("%lu\n",(unsigned long)f31((int)(256l),(unsigned short)(256l))));
R(printf("%ld\n",(long)f32((int)(3l),(unsigned)(200l))));
R(printf("%ld\n",(long)f32((int)(3l),(unsigned)(201l))));
R(printf("%lu\n",(unsigned long)f33((int)(1l))));
R(printf("%lu\n",(unsigned long)f33((int)(2l))));
R(printf("%lu\n",(unsigned long)f33((int)(3l))));
R(printf("%lu\n",(unsigned long)f34((short)(7l))));
R(printf("%ld\n",(long)f35((unsigned long)(18446744073709551615ul),(unsigned long)(127l))));
R(printf("%ld\n",(long)f35((unsigned long)(18446744073709551615ul),(unsigned long)(128l))));
R(printf("%ld\n",(long)f36((unsigned char)(1l))));
R(printf("%ld\n",(long)f36((unsigned char)(2l))));
R(printf("%ld\n",(long)f36((unsigned char)(3l))));
R(printf("%ld\n",(long)f37((long)(-9223372036854775807l-1),(unsigned long)(63l))));
R(printf("%lu\n",(unsigned long)f38((long)(256l))));
R(printf("%lu\n",(unsigned long)f39((unsigned char)(1l))));
R(printf("%ld\n",(long)f40((unsigned)(65535l),(short)(256l))));
R(printf("%ld\n",(long)f40((unsigned)(65535l),(short)(257l))));
R(printf("%lu\n",(unsigned long)f41((signed char)(63l))));
R(printf("%lu\n",(unsigned long)f41((signed char)(64l))));
R(printf("%lu\n",(unsigned long)f41((signed char)(65l))));
R(printf("%ld\n",(long)f42((unsigned char)(254l))));
R(printf("%ld\n",(long)f42((unsigned char)(255l))));
R(printf("%ld\n",(long)f43((unsigned long)(1l),(signed char)(2l))));
R(printf("%lu\n",(unsigned long)f44((unsigned)(128l))));
R(printf("%lu\n",(unsigned long)f45((int)(1l))));
R(printf("%ld\n",(long)f46((int)(256l))));
R(printf("%ld\n",(long)f46((int)(257l))));
R(printf("%ld\n",(long)f47((unsigned)(1l))));
R(printf("%ld\n",(long)f47((unsigned)(2l))));
R(printf("%ld\n",(long)f48((short)(128l),(unsigned char)(255l))));
R(printf("%lu\n",(unsigned long)f49((unsigned)(1l),(signed char)(-127l))));
R(printf("%ld\n",(long)f50((unsigned short)(255l),(unsigned)(2147483647l))));
R(printf("%ld\n",(long)f50((unsigned short)(255l),(unsigned)(2147483648l))));
R(printf("%ld\n",(long)f50((unsigned short)(255l),(unsigned)(2147483649l))));
R(printf("%ld\n",(long)f51((signed char)(127l),(unsigned char)(7l))));
R(printf("%ld\n",(long)f51((signed char)(127l),(unsigned char)(8l))));
R(printf("%lu\n",(unsigned long)f52((unsigned char)(7l))));
R(printf("%ld\n",(long)f53((unsigned short)(256l))));
R(printf("%ld\n",(long)f53((unsigned short)(257l))));
R(printf("%ld\n",(long)f53((unsigned short)(258l))));
R(printf("%lu\n",(unsigned long)f54((unsigned long)(200l),(unsigned short)(3l))));
R(printf("%lu\n",(unsigned long)f55((unsigned char)(1l))));
R(printf("%lu\n",(unsigned long)f55((unsigned char)(2l))));
R(printf("%lu\n",(unsigned long)f56((int)(-1l))));
R(printf("%lu\n",(unsigned long)f57((int)(0l))));
R(printf("%lu\n",(unsigned long)f58((unsigned long)(2l))));
R(printf("%ld\n",(long)f59((unsigned)(4294967294l))));
}
