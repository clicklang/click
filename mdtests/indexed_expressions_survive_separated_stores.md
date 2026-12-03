# Indexed expressions survive separated stores

The global store leaves `a[0]` unchanged, including in a bitwise expression
or an upper bound. The symbolic store leaves `p[j]` unchanged in an `if`
condition written with the indexed read on either side. The stated separation
covers the containing range. Expansion restricts that separation to the
indexed cell and uses `preserve` to justify the read across the store.

```c filename=indexed_expressions_survive_separated_stores.c
int32 g[4];

void keep_low_bit(int32 a[], int32 n) {
    g[0] = 1;
}

void keep_positive_flag(int32 p[], int32 i, int32 j, int32 n) {
    p[i] = 9;
}

void keep_bitwise_or(int32 a[], int32 n) {
    g[0] = 1;
}

void keep_read_bound(int32 a[], int32 n) {
    g[0] = 1;
}

void keep_reversed_condition(int32 p[], int32 i, int32 j, int32 n) {
    p[i] = 9;
}
```

```click
verifying "indexed_expressions_survive_separated_stores.c";
import click::separation;

void keep_low_bit(int32 a[], int32 n) {
    requires 0 < n;
    requires viewable(a[0..n]);
    requires (a[0] & 1) == 1;
    requires separate(memory(a[0..n]), memory(g[0..1]));
    owns g[0..1];
    ensures (a[0] & 1) == 1;
    ensures g[0] == 1;
} by {
    step();
    have (a[0] & 1) == 1 by close();
}

void keep_positive_flag(int32 p[], int32 i, int32 j, int32 n) {
    requires n >= 0;
    requires n <= 2147483647;
    requires i >= 0;
    requires i < n;
    requires j >= 0;
    requires j < n;
    consumes p[i..i + 1];
    views p[j..j + 1];
    requires separate(memory(p[i..i + 1]), memory(p[j..j + 1]));
    requires (if p[j] > 0 { 1 } else { 0 }) == 1;
    ensures (if p[j] > 0 { 1 } else { 0 }) == 1;
} by {
    have contains(memory(p[i..i + 1]), memory((p + i)[0..1])) by {
        have 0 <= to_integer(i) by { close(); }
        have i <= ((i + 1) as int32) by { deduce(0 <= i, i < n); }
        have contains(memory(p[i..i + 1]), memory((p + i)[0..(i + 1) - i])) by {
            apply(separation::contains_rebase(p, i, i + 1));
        }
        have 1 <= ((i + 1) - i) by { deduce(0 <= i, i < n); }
        have contains(memory((p + i)[0..(i + 1) - i]), memory((p + i)[0..1])) by {
            apply(separation::contains_subrange(p + i, 0, (i + 1) - i, 0, 1));
        }
        apply(separation::contains_trans(memory(p[i..i + 1]),
            memory((p + i)[0..(i + 1) - i]), memory((p + i)[0..1])));
    }
    have contains(memory(p[j..j + 1]), memory(p[j..j + 1])) by {
        apply(separation::contains_refl(memory(p[j..j + 1])));
    }
    have separate(memory((p + i)[0..1]), memory(p[j..j + 1])) by {
        apply(separation::separate_restrict(memory(p[i..i + 1]), memory(p[j..j + 1]), memory((p + i)[0..1]), memory(p[j..j + 1])));
    }
    step() by { close(); }
    have separate(statement(0).footprint, memory(p[j..j + 1])) by {
        deduce(at(statement(0).entry, separate(memory((p + i)[0..1]), memory(p[j..j + 1]))));
    }
    have contains(memory(p[j..j + 1]), memory(p[j])) by {
        apply(separation::contains_element(p, j, j + 1, j));
    }
    have contains(statement(0).footprint, statement(0).footprint) by {
        apply(separation::contains_refl(statement(0).footprint));
    }
    have separate(statement(0).footprint, memory(p[j])) by {
        apply(separation::separate_restrict(statement(0).footprint, memory(p[j..j + 1]),
            statement(0).footprint, memory(p[j])));
    }
    have p[j] == old(p[j]) by {
        preserve(memory(p[j]), statement(0));
    }
    have (if p[j] > 0 { 1 } else { 0 }) == 1 by close();
}

void keep_bitwise_or(int32 a[], int32 n) {
    requires 0 < n;
    requires viewable(a[0..n]);
    requires (a[0] | 1) == 3;
    requires separate(memory(a[0..n]), memory(g[0..1]));
    owns g[0..1];
    ensures (a[0] | 1) == 3;
    ensures g[0] == 1;
} by {
    step();
    have (a[0] | 1) == 3 by close();
}

void keep_read_bound(int32 a[], int32 n) {
    requires 0 < n;
    requires viewable(a[0..n]);
    requires a[0] <= 7;
    requires separate(memory(a[0..n]), memory(g[0..1]));
    owns g[0..1];
    ensures a[0] <= 7;
    ensures g[0] == 1;
} by {
    step();
    have a[0] <= 7 by close();
}

void keep_reversed_condition(int32 p[], int32 i, int32 j, int32 n) {
    requires n >= 0;
    requires n <= 2147483647;
    requires i >= 0;
    requires i < n;
    requires j >= 0;
    requires j < n;
    consumes p[i..i + 1];
    views p[j..j + 1];
    requires separate(memory(p[i..i + 1]), memory(p[j..j + 1]));
    requires (if 0 < p[j] { 1 } else { 0 }) == 1;
    ensures (if 0 < p[j] { 1 } else { 0 }) == 1;
} by {
    have contains(memory(p[i..i + 1]), memory((p + i)[0..1])) by {
        have 0 <= to_integer(i) by { close(); }
        have i <= ((i + 1) as int32) by { deduce(0 <= i, i < n); }
        have contains(memory(p[i..i + 1]), memory((p + i)[0..(i + 1) - i])) by {
            apply(separation::contains_rebase(p, i, i + 1));
        }
        have 1 <= ((i + 1) - i) by { deduce(0 <= i, i < n); }
        have contains(memory((p + i)[0..(i + 1) - i]), memory((p + i)[0..1])) by {
            apply(separation::contains_subrange(p + i, 0, (i + 1) - i, 0, 1));
        }
        apply(separation::contains_trans(memory(p[i..i + 1]),
            memory((p + i)[0..(i + 1) - i]), memory((p + i)[0..1])));
    }
    have contains(memory(p[j..j + 1]), memory(p[j..j + 1])) by {
        apply(separation::contains_refl(memory(p[j..j + 1])));
    }
    have separate(memory((p + i)[0..1]), memory(p[j..j + 1])) by {
        apply(separation::separate_restrict(memory(p[i..i + 1]), memory(p[j..j + 1]), memory((p + i)[0..1]), memory(p[j..j + 1])));
    }
    step() by { close(); }
    have separate(statement(0).footprint, memory(p[j..j + 1])) by {
        deduce(at(statement(0).entry, separate(memory((p + i)[0..1]), memory(p[j..j + 1]))));
    }
    have contains(memory(p[j..j + 1]), memory(p[j])) by {
        apply(separation::contains_element(p, j, j + 1, j));
    }
    have contains(statement(0).footprint, statement(0).footprint) by {
        apply(separation::contains_refl(statement(0).footprint));
    }
    have separate(statement(0).footprint, memory(p[j])) by {
        apply(separation::separate_restrict(statement(0).footprint, memory(p[j..j + 1]),
            statement(0).footprint, memory(p[j])));
    }
    have p[j] == old(p[j]) by {
        preserve(memory(p[j]), statement(0));
    }
    have (if 0 < p[j] { 1 } else { 0 }) == 1 by close();
}
```

```expect
pass
```
