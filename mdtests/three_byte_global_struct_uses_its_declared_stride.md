# A whole global object uses its declared size

The three character fields occupy three bytes. The range for `state`
has exactly that stride, just like the range for a pointer to this type.

```c filename=small.c
struct small { char first; char second; char third; };
static struct small state;
void keep() {}
```
```click
verifying "small.c";
void keep() { owns state; }
```
```expect
pass
```
