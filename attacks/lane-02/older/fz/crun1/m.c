#define main click_main__
typedef signed char int8;typedef unsigned char uint8;typedef short int16;typedef unsigned short uint16;typedef int int32;typedef unsigned uint32;typedef long int64;typedef unsigned long uint64;typedef long long ll;
int32 probe(int32 n) {
    return 0;
}

#undef main
#include <stdio.h>
#include <signal.h>
#include <setjmp.h>
#include <unistd.h>
static sigjmp_buf J; static void h(int s){siglongjmp(J,1);}
#define T(...) if(!sigsetjmp(J,1)){ printf("%lld\n",(long long)probe(__VA_ARGS__)); } else puts("UB");
int main(void){signal(SIGILL,h);signal(SIGFPE,h);signal(SIGTRAP,h);signal(SIGSEGV,h);alarm(2);
T((int)2L)
T((int)3L)
T((int)2147483647L)
T((int)2147483646L)
T((int)0L)
T((int)1L)
return 0;}
