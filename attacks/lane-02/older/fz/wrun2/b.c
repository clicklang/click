#include <stdio.h>
#include <unistd.h>
#include <sys/wait.h>
enum es { EA = -1, EB = 200 };
enum eu { UA = 0, UB = 4000000000u };
signed char f0(long p0, int p1) { ++p0; return (2l >> ((-7) & 31)); }
unsigned short f1(unsigned p0) { signed char x1 = ((p0 % 256) + p0); return x1; }
unsigned long f2(unsigned p0) { unsigned x1 = ((p0 == (-15)) / -1); x1 <<= p0; return x1; }
struct bits3 { signed int a : 3; unsigned int b : 12; signed int c : 3; };
short f3(unsigned p0) { struct bits3 s; s.a = ((int)EA); s.b = (!!p0); s.c = (p0 / (-7)); s.a--; return p0; }
unsigned short f4(unsigned p0) { unsigned char x1 = p0++; return ((signed char)p0); }
unsigned char f5(unsigned short p0, unsigned char p1) { unsigned long x1 = 256l; unsigned char x2 = 3l; p0 += (p1 + x1); return ((unsigned short)p0); }
struct bits6 { unsigned a : 5; signed int b : 9; signed int c : 31; };
unsigned long f6(long p0, long p1) { struct bits6 s; s.a = (p1 < p0 ? p1 : p0); s.b = (p0 + p0); s.c = (p0 == p1 ? p0 : p1); s.b += (s.c & 1000); s.b += (s.c + (-0)); int x1 = ((-128l) | (!!(-7))); return x1; }
signed char f7(long p0) { unsigned x1 = (p0 + (!!p0)); unsigned char x2 = ((p0 ^ EA) | (x1 >> (x1 & 31))); p0 |= ((unsigned long)x1); return x2; }
int f8(unsigned short p0, signed char p1) { int x1 = ((long)(!!3l)); return x1; }
unsigned short f9(signed char p0) { p0 |= (p0 > p0); return (p0 >> 3); }
struct bits10 { signed int a : 5; signed int b : 8; unsigned c : 31; };
unsigned f10(unsigned char p0) { struct bits10 s; s.a = p0; s.b = (p0 % 3); s.c = (p0 ^ p0); s.c++; return p0; }
struct bits11 { unsigned int a : 1; int b : 1; unsigned int c : 1; };
int f11(signed char p0, int p1) { struct bits11 s; s.a = (~p1); s.b = ((short)1000); s.c = ((-16) % -1); s.c %= (!!4294967295u); int x1 = ((p1 < p1) << s.a); x1--; unsigned char x2 = ((unsigned short)((short)p0)); return x2; }
signed char f12(unsigned p0) { long x1 = p0++; ++p0; if (((unsigned long)p0)) { p0 = (p0 + 31); } x1--; return x1; }
unsigned char f13(signed char p0, int p1) { enum es x1 = EA; unsigned x2 = ((unsigned)31u); signed char x3 = (((signed char)p1) % (-7)); unsigned x4 = ((x3 << 7) * (32767u * x3)); unsigned short x5 = x2--; return (x2 < x4); }
struct bits14 { signed int a : 5; unsigned int b : 1; unsigned c : 31; };
long f14(unsigned char p0) { struct bits14 s; s.a = ((unsigned char)p0); s.b = p0; s.c = (p0 & 8u); unsigned char x1 = ((unsigned char)((long)s.a)); long x2 = ((65536 / -1) + ((unsigned char)s.b)); unsigned char x3 = ((s.b <= s.c) % 256); return ((signed char)2147483647); }
signed char f15(unsigned short p0, signed char p1) { short x1 = ((p1 >= p0) | (p1 - EA)); p0 ^= (31ul & p0); short x2 = (-((-65535ul) % -1)); return x2; }
long f16(short p0) { unsigned long x1 = (((unsigned long)p0) + (256 - p0)); ++p0; return x1; }
struct bits17 { signed int a : 1; signed int b : 4; signed int c : 1; };
unsigned long f17(unsigned long p0) { struct bits17 s; s.a = (p0 / 3); s.b = p0; s.c = (15 ^ p0); s.c ^= (p0 + p0); unsigned long x1 = (((unsigned short)s.b) < ((short)(-31)) ? (s.b >> (s.a & 63)) : (p0 / -1)); long x2 = ((s.c - x1) % 3); signed char x3 = ((s.c & s.b) == (!x2)); return s.c; }
long f18(int p0) { _Bool x1 = (p0 >> p0); x1 &= (18446744073709551615ul * (-9223372036854775807l - 1)); if ((x1 * p0)) { p0 = (!!x1); } return x1; }
short f19(short p0) { if (p0) { p0 = (-5); } unsigned x1 = p0--; return x1; }
unsigned long f20(unsigned p0, signed char p1) { int x1 = ((p1 / 256) - (p0 ^ p0)); unsigned long x2 = --x1; x2 += p1; x1 >>= (x1 ^ x2); return x2; }
signed char f21(unsigned short p0, long p1) { p1 *= (-9223372036854775807l - 1); p0 <<= 3; p0 += ((unsigned long)p0); long x1 = (!(p1 + 5l)); return x1; }
int f22(signed char p0, long p1) { p0 ^= (p1 != p0); unsigned long x1 = p0++; unsigned long x2 = ++p0; x1 |= (-63); return (x2 * 1); }
int f23(unsigned short p0) { _Bool x1 = (p0 ^ p0); unsigned char x2 = p0++; signed char x3 = ((x1 * x1) - (x1 & x2)); x2--; unsigned long x4 = (p0 + (x3 == x2 ? 4294967296l : x1)); return x4; }
struct bits24 { unsigned a : 3; unsigned int b : 9; int c : 16; };
unsigned char f24(signed char p0, unsigned p1) { struct bits24 s; s.a = (p1 - p0); s.b = (p0 - EB); s.c = (p0 / 3); p0 &= ((long)s.c); p0 ^= (p0 >= s.c); s.a++; unsigned x1 = ++p0; return (p0 * s.a); }
int f25(short p0) { ++p0; long x1 = (p0 ^ (p0 - 3u)); int x2 = ((signed char)(p0 >> 8)); return (UB == x1 ? x2 : x2); }
struct bits26 { int a : 1; int b : 1; signed int c : 31; };
unsigned f26(unsigned char p0) { struct bits26 s; s.a = ((-256) / (-7)); s.b = (p0 >> p0); s.c = (p0 | p0); s.b--; return p0; }
long f27(unsigned char p0) { p0 += (p0 - 65535); _Bool x1 = ((~p0) * (~p0)); unsigned char x2 = 7; if (x2) { x1 = (x1 % 2); } return x2; }
unsigned short f28(int p0, int p1) { if ((p1 || p1 ? 1000 : 31l)) { p0 = ((int)p0); } p1++; unsigned x1 = (-9223372036854775807l - 1); return (p0 >> 1); }
int f29(int p0, int p1) { p1 += (!p1); return p1; }
signed char f30(signed char p0, long p1) { p0 %= p0; return p1; }
unsigned f31(short p0, unsigned p1) { ++p1; unsigned char x1 = ((p0 / ((-31) | 1)) << p1); ++x1; int x2 = (-(p1 ^ 32)); return ((long)p1); }
unsigned char f32(int p0, long p1) { long x1 = ((int)(65536 || p1 ? p0 : p1)); unsigned char x2 = ((unsigned short)(p0 ^ p0)); return x2; }
struct bits33 { unsigned a : 7; unsigned b : 9; signed int c : 3; };
unsigned long f33(unsigned char p0) { struct bits33 s; s.a = (!p0); s.b = (p0 * p0); s.c = (p0 >> p0); unsigned short x1 = 18446744073709551615ul; return x1; }
signed char f34(unsigned short p0) { enum es x1 = EB; unsigned x2 = ((p0 >> 65535) - x1); signed char x3 = ++p0; unsigned short x4 = ((2ul ^ 255) * (x1 - x3)); signed char x5 = ((x1 >> (UB & 7)) >= (18446744073709551615ul - x1)); return x5; }
signed char f35(unsigned char p0) { ++p0; unsigned short x1 = ((unsigned)(p0 / p0)); return (x1 != x1); }
unsigned long f36(long p0) { _Bool x1 = (127ul > p0); p0 >>= 8; if ((~x1)) { p0 = (x1 | 4294967295u); } if ((x1 * p0)) { p0 = ((unsigned short)p0); } return ((unsigned short)x1); }
unsigned long f37(unsigned long p0) { _Bool x1 = ((p0 | p0) * (!!UA)); return x1; }
unsigned short f38(int p0, long p1) { p0 >>= (p1 < p0 ? (-255) : p0); int x1 = ((unsigned long)(p0 ^ p1)); x1 <<= (x1 % (4294967295u | 1)); unsigned char x2 = ((1000l << p1) | p0); return ((short)32l); }
signed char f39(long p0) { int x1 = ((!p0) & (p0 << (p0 & 31))); if ((65535 + x1)) { x1 = ((-256ul) + x1); } unsigned x2 = ((int)(x1 >> (65535ul & 7))); return x2; }
struct bits40 { unsigned a : 2; signed int b : 9; unsigned c : 3; };
short f40(signed char p0) { struct bits40 s; s.a = (p0 << (p0 & 15)); s.b = (4294967296l > UB); s.c = (p0 & p0); s.a++; ++p0; return (0 + (-2147483647l)); }
signed char f41(unsigned char p0) { _Bool x1 = (15 >> p0); x1 ^= ((-65536ul) - x1); p0 |= (~x1); p0 %= (p0 == x1); --p0; return (p0 - p0); }
unsigned long f42(int p0) { unsigned long x1 = --p0; return ((-31) + p0); }
struct bits43 { int a : 5; int b : 1; signed int c : 31; };
unsigned short f43(unsigned p0) { struct bits43 s; s.a = ((long)(-7l)); s.b = (18446744073709551615ul - p0); s.c = 8; enum es x1 = EB; p0 >>= s.b; return (s.b & UB); }
struct bits44 { int a : 2; unsigned b : 8; signed int c : 31; };
int f44(unsigned char p0, signed char p1) { struct bits44 s; s.a = (p0 & p0); s.b = (p0 - p0); s.c = p1; _Bool x1 = s.a; s.b %= (p0 << p1); unsigned long x2 = ((unsigned char)(s.c & s.b)); return x2; }
long f45(signed char p0) { unsigned long x1 = ((p0 || p0 ? p0 : EB) >> p0); int x2 = ((x1 * x1) | ((long)x1)); ++x2; if ((UA << (x2 & 15))) { p0 = (x1 * x2); } return x2; }
struct bits46 { unsigned a : 2; int b : 4; unsigned int c : 31; };
unsigned short f46(int p0, unsigned short p1) { struct bits46 s; s.a = ((unsigned short)p1); s.b = (-127); s.c = (-(-1000)); _Bool x1 = (s.a - s.a); s.c |= (!3); return x1; }
unsigned long f47(unsigned p0) { if ((p0 <= p0)) { p0 = (4294967296l + p0); } p0 /= ((int)p0); return p0; }
signed char f48(signed char p0, int p1) { p1++; p1 /= (-p0); ++p1; return p1; }
unsigned f49(int p0) { int x1 = ++p0; return (p0 & x1); }
struct bits50 { unsigned a : 1; unsigned int b : 12; unsigned c : 31; };
unsigned char f50(int p0) { struct bits50 s; s.a = (p0 | p0); s.b = ((short)p0); s.c = p0; _Bool x1 = (s.c / (-7)); x1 += (!x1); signed char x2 = (!!(-(-256ul))); if ((128 || EA ? p0 : s.b)) { p0 = (~s.b); } return (~(-63)); }
struct bits51 { unsigned a : 7; signed int b : 9; int c : 1; };
long f51(int p0) { struct bits51 s; s.a = (!p0); s.b = (p0 * p0); s.c = (p0 + 63); _Bool x1 = ((-2147483647 - 1) + p0); s.a++; return x1; }
short f52(unsigned long p0) { unsigned x1 = ++p0; int x2 = ((-x1) ^ (p0 & p0)); return x2; }
int f53(signed char p0, unsigned short p1) { unsigned char x1 = (((int)31) % 3); return x1; }
long f54(unsigned long p0, signed char p1) { signed char x1 = ++p0; return (p0 + p1); }
long f55(long p0) { p0 /= (p0 + 1000l); ++p0; unsigned short x1 = (-p0); unsigned x2 = ++p0; return (x1 == x1 ? p0 : (-5ul)); }
struct bits56 { unsigned a : 7; int b : 9; unsigned c : 31; };
int f56(long p0) { struct bits56 s; s.a = p0; s.b = (p0 + p0); s.c = (p0 >> (p0 & 31)); signed char x1 = (!(!p0)); unsigned short x2 = 2u; --s.a; return (s.c & s.c); }
long f57(unsigned long p0, int p1) { p0 += (p0 && p0 ? p1 : p0); p1 <<= 7; long x1 = (~(p0 - p0)); p0 ^= (p0 + p0); return (~p1); }
int f58(int p0) { p0 -= (p0 << 32); unsigned x1 = p0; signed char x2 = ((!!p0) - (p0 / (-7))); return (5l << 0); }
signed char f59(unsigned long p0) { p0 <<= (!p0); long x1 = ((unsigned long)(p0 - 63)); return (x1 - p0); }
#define R(e) do{ fflush(stdout); int s; if(!fork()){ e; fflush(stdout); _exit(0);} wait(&s); if(s) { printf("U\n"); fflush(stdout);} }while(0)
int main(void){
R(printf("%ld\n",(long)f0((long)(9223372036854775806l),(int)(65535l))));
R(printf("%lu\n",(unsigned long)f1((unsigned)(0l))));
R(printf("%lu\n",(unsigned long)f2((unsigned)(4294967294l))));
R(printf("%lu\n",(unsigned long)f2((unsigned)(4294967295l))));
R(printf("%ld\n",(long)f3((unsigned)(128l))));
R(printf("%lu\n",(unsigned long)f4((unsigned)(1l))));
R(printf("%lu\n",(unsigned long)f5((unsigned short)(7l),(unsigned char)(127l))));
R(printf("%lu\n",(unsigned long)f6((long)(256l),(long)(-1l))));
R(printf("%ld\n",(long)f7((long)(-9223372036854775807l))));
R(printf("%ld\n",(long)f8((unsigned short)(2l),(signed char)(31l))));
R(printf("%ld\n",(long)f8((unsigned short)(2l),(signed char)(32l))));
R(printf("%lu\n",(unsigned long)f9((signed char)(-128l))));
R(printf("%lu\n",(unsigned long)f10((unsigned char)(31l))));
R(printf("%ld\n",(long)f11((signed char)(127l),(int)(3l))));
R(printf("%ld\n",(long)f12((unsigned)(200l))));
R(printf("%lu\n",(unsigned long)f13((signed char)(7l),(int)(2147483646l))));
R(printf("%lu\n",(unsigned long)f13((signed char)(8l),(int)(2147483646l))));
R(printf("%lu\n",(unsigned long)f13((signed char)(9l),(int)(2147483646l))));
R(printf("%ld\n",(long)f14((unsigned char)(254l))));
R(printf("%ld\n",(long)f15((unsigned short)(1l),(signed char)(2l))));
R(printf("%ld\n",(long)f15((unsigned short)(2l),(signed char)(2l))));
R(printf("%ld\n",(long)f15((unsigned short)(3l),(signed char)(2l))));
R(printf("%ld\n",(long)f16((short)(-32767l))));
R(printf("%lu\n",(unsigned long)f17((unsigned long)(2l))));
R(printf("%lu\n",(unsigned long)f17((unsigned long)(3l))));
R(printf("%lu\n",(unsigned long)f17((unsigned long)(4l))));
R(printf("%ld\n",(long)f18((int)(1l))));
R(printf("%ld\n",(long)f18((int)(2l))));
R(printf("%ld\n",(long)f19((short)(32l))));
R(printf("%ld\n",(long)f19((short)(33l))));
R(printf("%lu\n",(unsigned long)f20((unsigned)(255l),(signed char)(127l))));
R(printf("%ld\n",(long)f21((unsigned short)(1l),(long)(9223372036854775807l))));
R(printf("%ld\n",(long)f22((signed char)(32l),(long)(256l))));
R(printf("%ld\n",(long)f23((unsigned short)(128l))));
R(printf("%lu\n",(unsigned long)f24((signed char)(63l),(unsigned)(31l))));
R(printf("%ld\n",(long)f25((short)(200l))));
R(printf("%ld\n",(long)f25((short)(201l))));
R(printf("%lu\n",(unsigned long)f26((unsigned char)(1l))));
R(printf("%lu\n",(unsigned long)f26((unsigned char)(2l))));
R(printf("%ld\n",(long)f27((unsigned char)(128l))));
R(printf("%ld\n",(long)f27((unsigned char)(129l))));
R(printf("%lu\n",(unsigned long)f28((int)(127l),(int)(256l))));
R(printf("%lu\n",(unsigned long)f28((int)(127l),(int)(257l))));
R(printf("%ld\n",(long)f29((int)(-2147483647l),(int)(31l))));
R(printf("%ld\n",(long)f30((signed char)(64l),(long)(7l))));
R(printf("%ld\n",(long)f30((signed char)(64l),(long)(8l))));
R(printf("%lu\n",(unsigned long)f31((short)(-2l),(unsigned)(255l))));
R(printf("%lu\n",(unsigned long)f31((short)(-2l),(unsigned)(256l))));
R(printf("%lu\n",(unsigned long)f31((short)(-2l),(unsigned)(257l))));
R(printf("%lu\n",(unsigned long)f32((int)(1073741823l),(long)(-9223372036854775807l-1))));
R(printf("%lu\n",(unsigned long)f32((int)(1073741823l),(long)(-9223372036854775807l))));
R(printf("%lu\n",(unsigned long)f32((int)(1073741823l),(long)(-9223372036854775806l))));
R(printf("%lu\n",(unsigned long)f33((unsigned char)(255l))));
R(printf("%ld\n",(long)f34((unsigned short)(127l))));
R(printf("%ld\n",(long)f35((unsigned char)(0l))));
R(printf("%ld\n",(long)f35((unsigned char)(1l))));
R(printf("%ld\n",(long)f35((unsigned char)(2l))));
R(printf("%lu\n",(unsigned long)f36((long)(31l))));
R(printf("%lu\n",(unsigned long)f36((long)(32l))));
R(printf("%lu\n",(unsigned long)f36((long)(33l))));
R(printf("%lu\n",(unsigned long)f37((unsigned long)(9223372036854775807l))));
R(printf("%lu\n",(unsigned long)f38((int)(1073741824l),(long)(3l))));
R(printf("%ld\n",(long)f39((long)(-9223372036854775807l))));
R(printf("%ld\n",(long)f40((signed char)(127l))));
R(printf("%ld\n",(long)f41((unsigned char)(1l))));
R(printf("%lu\n",(unsigned long)f42((int)(32l))));
R(printf("%lu\n",(unsigned long)f42((int)(33l))));
R(printf("%lu\n",(unsigned long)f42((int)(34l))));
R(printf("%lu\n",(unsigned long)f43((unsigned)(3l))));
R(printf("%lu\n",(unsigned long)f43((unsigned)(4l))));
R(printf("%ld\n",(long)f44((unsigned char)(200l),(signed char)(0l))));
R(printf("%ld\n",(long)f45((signed char)(63l))));
R(printf("%lu\n",(unsigned long)f46((int)(2l),(unsigned short)(32767l))));
R(printf("%lu\n",(unsigned long)f46((int)(2l),(unsigned short)(32768l))));
R(printf("%lu\n",(unsigned long)f46((int)(2l),(unsigned short)(32769l))));
R(printf("%lu\n",(unsigned long)f47((unsigned)(1l))));
R(printf("%lu\n",(unsigned long)f47((unsigned)(2l))));
R(printf("%lu\n",(unsigned long)f47((unsigned)(3l))));
R(printf("%ld\n",(long)f48((signed char)(127l),(int)(32l))));
R(printf("%ld\n",(long)f48((signed char)(127l),(int)(33l))));
R(printf("%lu\n",(unsigned long)f49((int)(63l))));
R(printf("%lu\n",(unsigned long)f49((int)(64l))));
R(printf("%lu\n",(unsigned long)f49((int)(65l))));
R(printf("%lu\n",(unsigned long)f50((int)(2147483646l))));
R(printf("%ld\n",(long)f51((int)(65535l))));
R(printf("%ld\n",(long)f51((int)(65536l))));
R(printf("%ld\n",(long)f52((unsigned long)(63l))));
R(printf("%ld\n",(long)f53((signed char)(7l),(unsigned short)(256l))));
R(printf("%ld\n",(long)f53((signed char)(8l),(unsigned short)(256l))));
R(printf("%ld\n",(long)f54((unsigned long)(0l),(signed char)(-128l))));
R(printf("%ld\n",(long)f54((unsigned long)(1l),(signed char)(-128l))));
R(printf("%ld\n",(long)f55((long)(7l))));
R(printf("%ld\n",(long)f56((long)(3l))));
R(printf("%ld\n",(long)f57((unsigned long)(9223372036854775808ul),(int)(-2147483647l))));
R(printf("%ld\n",(long)f57((unsigned long)(9223372036854775808ul),(int)(-2147483646l))));
R(printf("%ld\n",(long)f58((int)(-1l))));
R(printf("%ld\n",(long)f59((unsigned long)(200l))));
}
