struct Entry {
    int key;
    int payload;
};

int compare_keys(int a, int b, unsigned *calls) {
    *calls += 1;
    if (a < b) return -1;
    if (a > b) return 1;
    return 0;
}

int compare_pivot(int (*compare)(int, int, unsigned *),
                  const struct Entry *earlier, const struct Entry *pivot,
                  int target, unsigned *calls) {
    return compare(pivot->key, target, calls);
}

int counted_search_step(const struct Entry *earlier, const struct Entry *pivot,
                        int target, unsigned *calls) {
    return compare_pivot(&compare_keys, earlier, pivot, target, calls);
}
