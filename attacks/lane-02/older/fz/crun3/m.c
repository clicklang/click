#define main click_main__
int pick(int flag) { return 4; }

#undef main
#include <stdio.h>
#include <signal.h>
#include <setjmp.h>
#include <unistd.h>
static sigjmp_buf J; static void h(int s){siglongjmp(J,1);}
#define T(...) if(!sigsetjmp(J,1)){ printf("%lld\n",(long long)pick(__VA_ARGS__)); } else puts("UB");
int main(void){signal(SIGILL,h);signal(SIGFPE,h);signal(SIGTRAP,h);signal(SIGSEGV,h);alarm(2);
T((int)0L)
T((int)1L)
T((int)4L)
T((int)3L)
T((int)2L)
return 0;}
