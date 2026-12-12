//! Deterministic creation numbers for identity payloads.
//!
//! An identity payload, such as an exact call producer, is compared by
//! allocation. A content fingerprint that must still tell two producers apart
//! hashes the payload's creation number from this counter, never its address:
//! an address changes from run to run, and fingerprints order atoms and select
//! the work a search charges. The counter belongs to the thread and restarts
//! at each outermost [`super::VerificationSession`], so a verification numbers
//! its payloads in its own creation order, whatever other sessions or threads
//! in the process created.

use std::cell::Cell;

thread_local! {
    static NEXT: Cell<u64> = const { Cell::new(0) };
}

/// The next creation number on this thread.
pub(crate) fn next() -> u64 {
    NEXT.with(|next| {
        let value = next.get();
        next.set(value.wrapping_add(1));
        value
    })
}

/// Restart numbering for a fresh verification session.
pub(super) fn restart() {
    NEXT.with(|next| next.set(0));
}
