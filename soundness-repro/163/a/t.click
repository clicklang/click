import click::separation;
verifying "t.c";
theorem nonnull(p: int32*) {
    ensures p != 0 by {
        have viewable(memory(p[0u64..4611686018427387904u64])) by { close(); }
        apply(click::separation::viewable_offset_nonnull(p, 0u64, 4611686018427387904u64, 0u64));
        close();
    }
}
int32 is_null(int32* p) { ensures result == 0; } by { apply(nonnull(p)); step_until(function.exit); close(); }
int32 zero() { ensures result == 0; }
