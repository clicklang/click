# A callee views constant storage up to its end

A call can view every byte of a string literal, its terminating zero included, and
every element of a file-scope constant. The view starts inside the object, ends at a
variable bound the facts place inside it, or reaches an `extern` function.

```c filename=a_callee_views_constant_storage_up_to_its_end.c
struct pair { int a; int b; };
const int five = 5;
const int table[3] = {1, 2, 3};
const struct pair both = {1, 2};
int last(const unsigned char *p, int n) { return p[n - 1]; }
int at(const int *p, int i) { return p[i]; }
int second(const struct pair *p) { return p->b; }
int peek(const unsigned char *p);
int ends(void) { return last((const unsigned char *)"ab", 3); }
int tail(void) { return last((const unsigned char *)"ab" + 1, 1); }
int bounded(int n) { return last((const unsigned char *)"ab", n); }
int scalar(void) { return at(&five, 0); }
int element(void) { return at(table, 2); }
int member(void) { return second(&both); }
int outside(void) { return peek((const unsigned char *)"ab"); }
```

```click
verifying "a_callee_views_constant_storage_up_to_its_end.c";

int32 last(const uint8* p, int32 n) {
    requires 1 <= n and n <= 100;
    views p[0..n];
    ensures result == p[n - 1];
}
int32 at(const int32* p, int32 i) {
    requires 0 <= i and i < 100;
    views p[0..i + 1];
    ensures result == p[i];
}
int32 second(const struct pair* p) { views *p; ensures result == p->b; }
extern int32 peek(const uint8* p) { views p[0..3]; ensures result == p[0]; }
int32 ends() { ensures result == 0; }
int32 tail() { ensures result == 98; }
int32 bounded(int32 n) { requires 1 <= n and n <= 3; ensures n == 3 implies result == 0; }
int32 scalar() { ensures result == 5; }
int32 element() { ensures result == 3; }
int32 member() { ensures result == 2; }
int32 outside() { ensures result == 97; }
```

```expect
pass
```
