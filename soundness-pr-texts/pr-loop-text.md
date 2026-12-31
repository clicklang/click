# Name the invariant that keeps a block's pointer usable after a loop

When a loop may have replaced the block a saved pointer is into, Click refuses to use the pointer afterwards. If no pass replaces it, the proof has to say so, but the refusal didn't say how:

```
use of a pointer into a freed allocation
```

It now adds:

```
note: the loop before this may have replaced the block in `held(b)`, which `x` was read from; if no pass does, state it in the loop: invariant hb.q == at(loop(0).entry, hb.q);
```

Only the message changes: every proof keeps its verdict.

**When the note appears.**
- The step is refused because it uses a freed pointer.
- The block counts as freed where the loop ends and not where it was entered.
- An owned resource at the loop's entry has a field that holds the pointer.

Otherwise the message is as before. A resource with no such field gets no note, since there is no invariant to write.

```text
Design check
- Part: diagnostics. No proof rule changes
- Cost: nothing on a step that is accepted. On this refusal, once, it walks the recorded program points and the resources owned at the loop's entry, and opens their bodies there. That is a scan, and it only words the message
- Fact-stable: no lowering changes
```

**Checked.** The line in the note is one Click accepts: one new mdtest expects the note, and another is the same proof with that line and verifies. Five other loop shapes, tried by hand, were each refused with the note and verified with the suggested line. Merged with an earlier `master`, `scripts/check.sh` passes (11,679 tests); it took longer than its ten-minute budget, with other programs running. Clippy and `rustfmt` pass on this head.

**Not run.** The raise-lower and fact-stability audits, since only a refusal's text changes, and the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
