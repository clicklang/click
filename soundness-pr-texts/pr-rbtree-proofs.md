# Repair the red-black tree proofs that #8046 stopped verifying

#8046 names a read after a call at its state before the call when the caller kept that cell. A second name for the same cell, known equal only through a fact, stays at the state after the call. Some searches also became too expensive for their budget. Seven proofs no longer verify on master: `__rb_erase_color` in `integrations/linux-rbtree`, its twin in `examples/rbtree/rbtree-erase`, and the flip chain with its four generated rotations in the size augmentation. The PR gate didn't catch it because it runs neither the integrations nor the nightly-only examples.

This states the missing equalities as proof steps. In the flip chain it also folds the recolored parent words under the names that later goals use. No C or verifier changes.

## Checked

On e7658390956e: 13 linux-rbtree files with a saved and a fresh capture, the example twin (48 proofs) and all 47 size-augmentation runs verify, and so do the nightly tests of the `rbtree-erase` and `rbtree-augmented` examples. The step closest to its limit uses 1,864,094 of 2,000,000 units; the same step used 1,891,172 before #8046. The full gate, the rest of the nightly suite, and expansion of the changed proofs were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
