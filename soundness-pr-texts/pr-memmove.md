Title: Join returned pieces over a base they do not start below

A call given `o + 5` returns its byte named from `o + 5`. Click joined it with the rest of `o[0..10]` over that later base, so the owner was held as `(o + 5)[-5..5]`, although messages still printed `o[0..10]`. A later call with a `uint64` view of the owner, such as `views p[8u64..9u64]` or the view in `memmove`, was refused with "cannot supply `views o[8u64..9u64]` at this call".

Pieces are now joined over the base Click already used, or over the other one when that join would start at a negative index. The owner covers the same bytes as before.

In 2,865 random programs with split owners that are correct, 94 more verify and 3 no longer do: they mix 32-bit and 64-bit ranges, or shifted pointers, over one owner.

Not fixed here: the same views after a call that only read part of the range, and a `uint64` range taken from a shifted pointer.

Tests: `mdtests/pieces_joined_over_a_later_base_cover_the_whole_view.md`, `mdtests/an_owner_a_call_returned_a_piece_of_covers_a_uint64_view.md`, and `mdtests/an_owner_a_call_returned_a_piece_of_ends_where_it_did.md`, which checks that a view past the end is still refused. `scripts/check.sh` passes; the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
