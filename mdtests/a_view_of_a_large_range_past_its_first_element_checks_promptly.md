# A view of a large range past its first element checks promptly

A contract range that does not start at element 0, such as `p[1..n]`, names the
same cells from another base spelling than the run the entry state already
holds. Checking it used to compare the two ranges one element at a time, so
this file took minutes. The two ranges below are two parts of one array, and
each keeps its own cells: the one that starts at element 1 ends exactly where
the array does and does not include element 0.

```c filename=a_view_of_a_large_range_past_its_first_element_checks_promptly.c
int32 first_after_writing_second(int32 *p) {
    p[0] = 1;
    p[1] = 2;
    p[99999999] = 3;
    return p[0];
}

int32 read_all(int32 *p, int32 n) {
    return 0;
}

int32 pass_both_halves(int32 *p) {
    return read_all(p, 100000000);
}
```

```click
verifying "a_view_of_a_large_range_past_its_first_element_checks_promptly.c";

int32 first_after_writing_second(int32 *p) {
    owns p[0..1];
    owns p[1..100000000];
    ensures result == 1;
    ensures p[1] == 2;
    ensures p[2] == old(p[2]);
    ensures p[99999999] == 3;
}

int32 read_all(int32 *p, int32 n) {
    views p[0..n];
    ensures result == 0;
}

int32 pass_both_halves(int32 *p) {
    views p[0..50000000];
    views p[50000000..100000000];
    ensures result == 0;
}
```

```expect
pass
```
