import click::separation;
theorem nonnull(p: int32*) {
    ensures p != 0 by {
        have viewable(memory(p[0u64..3u64])) by { close(); }
        apply(click::separation::viewable_offset_nonnull(p, 0u64, 3u64, 0u64));
        close();
    }
}
