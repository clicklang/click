#define MINE 1
int f(void){
#ifdef MINE
return 1;
#else
return 2;
#endif
}
