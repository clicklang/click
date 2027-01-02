// Resource descriptors name logical regions; these parameters carry no ownership.
theorem separate_restrict(A: Resource, B: Resource, a: Resource, b: Resource) {
    requires separate(A, B);
    requires contains(A, a);
    requires contains(B, b);
    ensures separate(a, b);
}

// Two overlapping parts cannot both occur inside separate regions.
// Introduce the guards on the two containments before applying this law.
theorem separate_exclude(A: Resource, B: Resource, X: Resource, Y: Resource) {
    requires separate(A, B);
    requires not separate(X, Y);
    ensures (contains(A, X) and contains(B, Y)) implies false by {
        intro() {
            apply(separation::separate_restrict(A, B, X, Y));
            close();
        }
    }
}

// Unequal indices describe disjoint complete elements, including padding.
// Addresses repeat after 2^64 bytes, so both elements must lie within that
// span. It holds for every int32 index and for the elements of any owned or
// viewed range.
theorem separate_elements<T, I>(p: T*, i: I, j: I) {
    requires i != j;
    requires (to_integer(i) - to_integer(j) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    requires (to_integer(j) - to_integer(i) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    ensures separate(memory(p[i]), memory(p[j]));
}

// Unequal indices give unequal element addresses, within the same span.
theorem distinct_elements<T, I>(p: T*, i: I, j: I) {
    requires i != j;
    requires (to_integer(i) - to_integer(j) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    requires (to_integer(j) - to_integer(i) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    ensures &p[i] != &p[j];
}

// Bounds are in elements of T, not bytes. Descriptors grant no ownership.
theorem contains_subrange<T, I>(p: T*, lo: I, hi: I, inner_lo: I, inner_hi: I) {
    requires lo <= inner_lo;
    requires inner_lo <= inner_hi;
    requires inner_hi <= hi;
    ensures contains(memory(p[lo..hi]), memory(p[inner_lo..inner_hi]));
}

// One index within an interval describes a contained complete element.
theorem contains_element<T, I>(p: T*, lo: I, hi: I, i: I) {
    requires lo <= i;
    requires i < hi;
    ensures contains(memory(p[lo..hi]), memory(p[i]));
}

// Descriptor laws grant no ownership. Star retains both requirements.
theorem contains_refl(A: Resource) { ensures contains(A, A); }
theorem contains_trans(A: Resource, B: Resource, C: Resource) {
    requires contains(A, B);
    requires contains(B, C);
    ensures contains(A, C);
}
theorem contains_left(A: Resource, B: Resource) { ensures contains(A * B, A); }
theorem contains_right(A: Resource, B: Resource) { ensures contains(A * B, B); }
theorem separate_symm(A: Resource, B: Resource) {
    requires separate(A, B);
    ensures separate(B, A);
}
theorem separate_star(A: Resource, B: Resource, C: Resource) {
    requires separate(A, C);
    requires separate(B, C);
    ensures separate(A * B, C);
}
theorem separate_emp(A: Resource) { ensures separate(separation::emp, A); }

// A pure viewability fact restricts along explicitly proved containment.
theorem viewable_restrict(A: Resource, B: Resource) {
    requires viewable(A);
    requires contains(A, B);
    ensures viewable(B);
}

// Two pure viewability facts at one point give viewability of their
// conjunction. The star only names both regions; it asserts no disjointness.
theorem viewable_star(A: Resource, B: Resource) {
    requires viewable(A);
    requires viewable(B);
    ensures viewable(A * B);
}

// No pointer to an object is null (C11 6.3.2.3p3). A nonempty viewable range
// lies in a live object, and so does every address from its start through one
// past its end (C11 6.5.6p8, 6.5.9p6).
axiom viewable_offset_nonnull<T>(p: T*, lo: uint64, hi: uint64, k: uint64) {
    requires viewable(memory(p[lo..hi]));
    requires lo < hi;
    requires lo <= k;
    requires k <= hi;
    ensures &p[k] != 0;
}

// Rebase one nonnegative element interval without inspecting its contents.
theorem contains_rebase<T, I>(p: T*, lo: I, hi: I) {
    requires 0 <= to_integer(lo);
    requires lo <= hi;
    ensures contains(memory(p[lo..hi]), memory((p + lo)[0..hi-lo]));
}

// Adjacent half-open intervals share no elements, including at empty endpoints,
// when together they span at most the 2^64 bytes after which addresses repeat.
theorem separate_adjacent_ranges<T, I>(p: T*, lo: I, mid: I, hi: I) {
    requires lo <= mid;
    requires mid <= hi;
    requires (to_integer(hi) - to_integer(lo)) * to_integer(sizeof(T)) <= 18446744073709551616;
    ensures separate(memory(p[lo..mid]), memory(p[mid..hi]));
}


// Two adjacent intervals on one carrier cover their whole interval.
theorem contains_joined_ranges<T, I>(p: T*, lo: I, mid: I, hi: I) {
    requires lo <= mid;
    requires mid <= hi;
    ensures contains(memory(p[lo..mid]) * memory(p[mid..hi]), memory(p[lo..hi]));
}
