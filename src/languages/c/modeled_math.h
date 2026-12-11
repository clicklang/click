/* Binary32 and binary64 subset of the hosted C math interface. */
#ifndef _MATH_H
#define _MATH_H 1
#define HUGE_VAL (__builtin_huge_val())
#define HUGE_VALF (__builtin_huge_valf())
#define INFINITY (__builtin_inff())
#define NAN (__builtin_nanf(""))
#define isfinite(x) __builtin_isfinite(x)
#define isinf(x) __builtin_isinf_sign(x)
#define isnan(x) __builtin_isnan(x)
int __builtin_isinf_sign(double x);
double fabs(double x);
float fabsf(float x);
#endif
