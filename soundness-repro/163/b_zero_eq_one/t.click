import click::separation;
theorem contradiction(p: int32*) {
    requires p == 0;
    ensures 0 == 1 by {
        have viewable(memory(p[0u64..4611686018427387904u64])) by { close(); }
        apply(click::separation::viewable_offset_nonnull(p, 0u64, 4611686018427387904u64, 0u64));
        close();
    }
}
