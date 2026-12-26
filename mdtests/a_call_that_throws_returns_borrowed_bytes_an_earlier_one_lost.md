# A call that throws returns what an earlier call lost

`take` hands `*p` back unwritten and `may` can throw before `f` writes it again.
A caller that catches the exception still reads what it wrote there.

```c filename=t.c
void take(int32* p);
void may(int32 x);
void f(int32* p) {
    *p = 1;
    take(p);
    may(3);
    *p = 2;
}
```

```click
verifying "t.c";
extern void take(int32* p) {
    consumes p[0..1];
    produces uninitialized(p[0..1]);
}
extern void may(int32 x) throws int32 {
    ensures true;
    exceptional ensures true;
}
void f(int32* p) throws int32 {
    owns uninitialized(p[0..1]);
}
```

```expect
fail: the function borrows `uninitialized(p[0])`, and a call it made returned bytes of it unwritten that the function's caller may have written; write them again before returning
```
