resource link(pp: int32**, x: int32*) { fact &(*pp)[1] == x; }
verifying "t.c";
int32 g(int32 **pp, int32 *x) { views *pp; views (*pp)[0..2]; owns link(pp, x); ensures result == 1; }
int32 f(int32 **pp, int32 *r, int32 *x) {
    requires &(*pp)[1] == x; requires r != *pp;
    owns *pp; views (*pp)[0..2] as a; views r[0..2] as b;
    ensures result == 1;
} by { fold(link(pp, x)); }
