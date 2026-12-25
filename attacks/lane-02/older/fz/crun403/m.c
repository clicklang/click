#define main click_main__
typedef signed char int8;typedef unsigned char uint8;typedef short int16;typedef unsigned short uint16;typedef int int32;typedef unsigned uint32;typedef long int64;typedef unsigned long uint64;typedef long long ll;
int32 subnormal_divide() {
    float quotient = 4.203895392974451e-45f / 0.12765958905220032f;
    if (quotient == 3.2229864679470793e-44f) {
        return 1;
    }
    if (quotient == 3.363116314379561e-44f) {
        return 2;
    }
    return 0;
}

#undef main
#include <stdio.h>
#include <signal.h>
#include <setjmp.h>
#include <unistd.h>
static sigjmp_buf J; static void h(int s){siglongjmp(J,1);}
#define T(...) if(!sigsetjmp(J,1)){ printf("%lld\n",(long long)subnormal_divide(__VA_ARGS__)); } else puts("UB");
int main(void){signal(SIGILL,h);signal(SIGFPE,h);signal(SIGTRAP,h);signal(SIGSEGV,h);alarm(2);
T()
return 0;}
