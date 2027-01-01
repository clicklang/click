# A condition subtracts two pointers read from fields

The element size of `a->end - a->begin` comes from the declared type of the two
fields. A branch on the difference, and a proof that writes it, both use it. The
contract states `defined(a->end - a->begin)`, which the subtraction owes
(C11 6.5.6p9). The sizes here are four bytes, one, and eight.

```c filename=a_condition_subtracts_two_pointers_read_from_fields.c
struct Span {
    int *begin;
    int *end;
    unsigned char *first;
    unsigned char *last;
    int **low;
    int **high;
    int n;
};

int ints(struct Span *a) {
    if (a->end - a->begin > 2) {
        return 1;
    }
    return 2;
}

int bytes(struct Span *a) {
    if (a->n > 0 && a->last - a->first > 2) {
        return 1;
    }
    return 2;
}

int pointers(struct Span *a) {
    if (!(a->high - a->low == 0)) {
        return 1;
    }
    return 2;
}
```

```click
verifying "a_condition_subtracts_two_pointers_read_from_fields.c";

int32 ints(struct Span* a) {
    owns *a;
    requires defined(a->end - a->begin);
    ensures old(a->end - a->begin) > 2 implies result == 1;
    ensures old(a->end - a->begin) <= 2 implies result == 2;
} by {
    have a->end - a->begin == a->end - a->begin by { close(); }
}

int32 bytes(struct Span* a) {
    owns *a;
    requires defined(a->last - a->first);
    ensures old(a->last - a->first) <= 2 implies result == 2;
}

int32 pointers(struct Span* a) {
    owns *a;
    requires defined(a->high - a->low);
    ensures old(a->high - a->low) == 0 implies result == 2;
}
```

```expect
pass
```
