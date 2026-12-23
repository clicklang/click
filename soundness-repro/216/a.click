verifying "a.c";
int32 bump() { owns x; ensures x == 5; ensures result == 1; }
int32 back() { owns x; ensures x == 1; ensures result == 1; }
int32 f() { owns x; ensures result == 2; }
