#define X 1
int g; /* begin
#undef X
#define X 2
*/
int f(void){ return X; }
