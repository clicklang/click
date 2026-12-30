import click::bytes;

// The bytes of `p` that a comparison of at most `max` bytes may read. They end
// at `max`, or at a terminator before it.
resource bounded_at(p: const uint8*, max: uint64, len: uint64) {
    owns p[0u64..len];
    fact len <= max;
    fact len == max or 0u64 < len;
    fact forall (k: uint64) {
        k < len and to_integer(k) + 1 == to_integer(len) and len < max implies p[k] == '\0'
    };
}

// Which other letters compare equal depends on the locale, which this contract
// does not model.
int32 strncasecmp(const uint8* left, const uint8* right, uint64 n) {
    let a: uint64;
    let b: uint64;
    requires left != 0;
    requires right != 0;
    views bounded_at(left, n, a);
    views bounded_at(right, n, b);
    ensures bytes::same_content(left, a, right, b) implies result == 0;
}
