# Linux `lib/rbtree.c` input closure

This directory pins the inputs of one real compilation: `lib/rbtree.c` from
Linux v6.8.12, `x86_64_defconfig`, GCC 13.3.0, and the compiler-import lock
for it. The lock and artifact load offline. Verified contracts against the
pinned translation unit live beside `rbtree.click`, covering all 29 projected
functions (`rbtree_link.click`, `rbtree_helpers.click`, `rbtree_postorder.click`,
`rbtree_replace.click`, `rbtree_rotate.click`, `rbtree_traversal.click`,
`rbtree_insert_helpers.click`, `rbtree_insert.click`,
`rbtree_erase_callbacks.click`, `rbtree_change_child.click`,
`rbtree_erase_augmented.click`, `rbtree_erase_color.click`, and
`rbtree_erase.click`); the PR gate pins the import frontier and nightly checks the
contracts. See the [launch scope](../../roadmap/rbtree-example.md#launch-claim)
for the required public operations and properties.

It is sized for this one translation unit. It is not a strategy for importing
a whole kernel tree.

## Contents

- [`input-closure.tar.gz`](input-closure.tar.gz): the 224 unmodified files the
  compilation reads (`lib/rbtree.c`, 216 headers from the release archive, and
  7 headers that the kernel build generates), plus the kernel's `COPYING` and
  the two license texts those files name. It is 345 KB.
- [`manifest.json`](manifest.json): the release archive URL and SHA-256,
  the tag and commit, the compiler and `cc1` hashes, the preprocessing
  argument vector and environment, the size and SHA-256 of the preprocessed
  output, and the size and SHA-256 of every closure file.
- [`rbtree.click`](rbtree.click) and [`click.project.json`](click.project.json):
  the base sidecar and the project, whose `linux` C unit is the recorded
  invocation with `inputs/` as its root. The two header entries select three
  additional inline bodies in that same translation unit. They share its
  macros, ABI, linkage and artifact.
- [`rbtree_base.click`](rbtree_base.click), [`rbtree_model.click`](rbtree_model.click),
  [`rbtree_helpers.click`](rbtree_helpers.click),
  [`rbtree_postorder.click`](rbtree_postorder.click), [`rbtree_replace.click`](rbtree_replace.click),
  [`rbtree_rotate.click`](rbtree_rotate.click), [`rbtree_traversal.click`](rbtree_traversal.click),
  [`rbtree_insert_helpers.click`](rbtree_insert_helpers.click), and
  [`rbtree_insert.click`](rbtree_insert.click):
  shared models/resources and verified Click contracts directly against the
  pinned `inputs/lib/rbtree.c` translation unit:
  - [`rbtree_link.click`](rbtree_link.click) checks `rb_link_node` on a
    supplied empty slot and produces the owned red leaf. Two verified
    tactics connect this contract to `rb_insert_color` at a caller-selected
    position. See [Insertion](#insertion).
  - `rbtree_helpers.click`: `rb_red_parent`, `rb_set_black`, `rb_set_parent`,
    `rb_set_parent_color`, `dummy_copy`, `dummy_propagate`, `dummy_rotate`,
    `__rb_change_child`, and `__rb_change_child_rcu`.
  - `rbtree_postorder.click`: `rb_left_deepest_node`, `rb_first_postorder`,
    and `rb_next_postorder`.
  - `rbtree_replace.click`: `rb_replace_node` and `rb_replace_node_rcu`.
  - `rbtree_rotate.click`: `__rb_rotate_set_parents`.
  - `rbtree_traversal.click`: `rb_first`, `rb_last`, `rb_next`, and `rb_prev`.
  - `rbtree_insert_helpers.click` and `rbtree_insert.click`: `__rb_insert`,
    `rb_insert_color`, `__rb_insert_augmented` and `rb_insert_augmented`.
  - `rbtree_erase_callbacks.click`, `rbtree_change_child.click`,
    `rbtree_erase_augmented.click`, `rbtree_erase_color.click`, and
    `rbtree_erase.click`: `__rb_erase_augmented`, `____rb_erase_color`,
    `__rb_erase_color`, `rb_erase` and `rb_erase_augmented`. Both augmented
    entry points establish structural results with non-writing callbacks.
    Writable metadata is still an open launch requirement.
- [`.click/captures/manifest.json`](.click/captures/manifest.json) and
  [`.click/captures/linux/lib/rbtree.c.i`](.click/captures/linux/lib/rbtree.c.i): the lock and
  the preprocessed artifact that `click capture` produced. The artifact is
  the recorded 637,604 bytes.
- [`make-closure.py`](make-closure.py): rebuilds the archive from a configured
  tree.

## Insertion

The caller supplies a fresh, aligned node and identifies an empty position
in a valid tree. The caller chooses the position according to its own key
ordering. The proof tracks node identities in traversal order.

1. `open_insert_slot` splits `ctx_at(0, root)` into the empty pointer and
   an `insert_frame` that retains the rest of the tree. The pointer is
   `&root->rb_node` at the top, `&parent->rb_left` on the left or
   `&parent->rb_right` on the right. The parent must match the context.
2. `rb_link_node` initializes all three node fields and writes the new
   node to that pointer. The caller retains the frame across this call.
3. `close_insert_slot` uses the same pointer, the frame and the returned
   leaf to produce `ctx_at(node, root)` with the original context model.
   Given parent consistency and red-black validity at the empty position,
   it establishes every model requirement of `rb_insert_color`.
4. `rb_insert_color` restores balance and parent consistency while preserving
   the in-order sequence of the context filled with the new leaf.

[Check the two calls together](check-insertion.sh) from the repository root
with `CLICK=target/release/click integrations/linux-rbtree/check-insertion.sh`.
The script adds a two-call client to a temporary copy of the translation
unit and verifies its contract against the imported contracts. It uses the
project compiler by default. Set `CC` to an absolute GCC path for a local
smoke test with another compiler. The separate locked checks below verify
the original function bodies.

## Writable subtree-size callbacks

Run the [augmentation checks](check-augmentation.py) from the repository root
after building Click. They need Python 3.12+, GCC and GNU patch.

```sh
python3 integrations/linux-rbtree/check-augmentation.py --click target/release/click
```

The runner extracts the kernel closure into a temporary project. It compiles the
[example size callbacks](../../examples/rbtree/rbtree-augmented/) in a separate
C unit using `/usr/bin/gcc` (override with `--cc`). It checks the callback
implementations and their callable contracts, then uses `--locked` for the
Linux proofs. The Linux translation unit retains its recorded GCC 13 capture.
The [proof patch](size-kbuild.patch) adapts the shared Click scripts to the
kernel's expanded `WRITE_ONCE`, parent decoding and packed color arithmetic.
All changes apply to temporary proof files. Both C units keep their original
function bodies.

- Insertion checks `__rb_insert`, `__rb_insert_augmented` and
  `rb_insert_augmented`. The no-rotation cases cover a root, a black parent
  and arbitrary chains of color flips ending at either boundary. Rotation
  cases retain an owned ancestor context. In each direction the
  checks cover a three-node single rotation, a single rotation with nonempty
  middle and uncle subtrees, a three-node double rotation, a double rotation
  with a nonempty first transfer and empty second transfer and uncle, and a
  double rotation with both transfers and the uncle nonempty and black.
  The last case allows arbitrary descendants under all three black nodes.
  The [combined proof](insert-flip-rotation.click.template) checks any number
  of flips followed by either a single or a double rotation in each direction
  when the uncle and all transferred subtrees have nonempty black roots.
  Each flip can take any of the four branches. The loop tracks the resulting
  focus and path separately so the rotation acts on the node reached after
  the flips. The runner reuses the corresponding proof steps from the
  standalone cases and checks the complete loop and both wrappers together.
  [ReparentBlack](rbtree_size_reparent_black.click.in) keeps the transferred
  subtree's valid size through a single rotation. In both double rotations,
  [ReparentSized](rbtree_size_reparent_named.click.in)
  derives the subtree contract from the same packed-word specification used
  for color flips. The source alias in `&insert::rb_set_parent_color` selects
  the kernel helper even when a callback unit defines its own copy.
  The double-rotation proof uses the first callback's repaired tree to prepare
  the second call. These cases establish cache and shape properties under
  their individual input conditions.
- Both `__rb_erase_augmented` and `rb_erase_augmented` cover a black root
  with [zero or one red leaf](rbtree_size_erase_small.click.in) as well as
  [two red leaves](rbtree_size_erase_pair.click.in). With zero or one child,
  the result is empty or the sole child becomes a black root. The proof checks
  the call to `propagate(NULL, NULL)` with the already valid result.
  With two children, the victim has size three. Copy writes three to the
  immediate successor before its left link changes. Propagation returns a
  valid size of two at the new black root, with the original left leaf
  reparented to it. The removed node's fields and size return separately.
- Below the root, erasure covers a [red leaf](rbtree_size_erase_leaf.click.in)
  and a [black node with one red leaf](rbtree_size_erase_only_child.click.in)
  on either side, at arbitrary depth. The replacement is empty or a black
  leaf. The root pointer stays fixed. Propagation starts at the parent and
  restores valid sizes along the path to the root. These contracts require
  the resulting size to fit in a signed 32-bit cache.
- The [internal leaf splice](rbtree_size_erase_splice_leaf.click.in) also
  covers black leaves at arbitrary depth.
  It returns the parent for repair on black and null on red. The public
  red-leaf proof uses the null case.
- [Color repair](rbtree_size_erase_repair.click.in) separately checks
  `____rb_erase_color` and `__rb_erase_color` after a black leaf is
  removed from a three-node all-black tree. On either side, the sibling
  turns red and the root stays black. The caches remain two and one.
  With a red parent and a black leaf sibling, the same repair functions
  turn the parent black and the sibling red, preserving both counts and
  the root link. Neither case needs a rotation.
- The [black-leaf wrapper](rbtree_size_erase_black.click.in) checks
  `rb_erase_augmented` through both propagation and repair for this case.
  The [intermediate tree proof](rbtree_size_erase_bridge.click.in) uses
  shape and valid counts to identify the two cached nodes after propagation.
  The wrapper returns ownership of those nodes and the removed leaf.
- The [general chain proof](rbtree_size_erase_chain.click.in) checks
  `rb_erase_augmented` for a non-root black leaf when Linux case 2 repeats
  through black parents and ends at the root or a red parent. Each sibling
  must be black with empty or black-rooted children. After propagation,
  [opening the position](rbtree_size_open_position.click.in) recovers the
  top node of the repair path and the untouched ancestors above it. A
  [route](rbtree_size_erase_route.click.in) identifies the vacant child,
  including its side when both children are null. The
  [repair loop](rbtree_size_erase_flips.click.in) turns each sibling red,
  blackens the stopping parent if it was red, then returns the reconstructed
  tree with valid cached counts.

The general structural proofs below still use non-writing callbacks.
The [launch requirements](../../roadmap/rbtree-example.md#augmented) track
the remaining cases.

## Verify the pinned proofs

From a clean checkout at the repository root, use the committed capture
offline. The source archive supplies the untracked `inputs/` directory.

```sh
cargo build --release --bin click
mkdir -p integrations/linux-rbtree/inputs
tar -xzf integrations/linux-rbtree/input-closure.tar.gz -C integrations/linux-rbtree/inputs
for name in link helpers postorder replace rotate traversal insert_helpers insert \
    erase_callbacks change_child erase_augmented erase_color erase
do
    target/release/click verify --locked "integrations/linux-rbtree/rbtree_${name}.click" || exit 1
done
```

These are the entry sidecars in `linux_rbtree_locked_contracts_verify_offline`.
Each supplies the C declarations needed by its imported model files. Checking
the directory also selects those model files on their own, where types such
as `struct rb_node` are unavailable. Selecting only `rbtree.click` loads the
source without checking the sibling proofs.
Refreshing the capture with `click capture integrations/linux-rbtree` is a
separate operation requiring the recorded compiler.

## What the gate checks

The tests in `src/languages/c/linux_rbtree_tests.rs` use local inputs.
The PR gate checks the manifest and artifact frontier. Nightly additionally
loads the locked import, checks the contracts and tests capture reproduction.

`linux_rbtree_closure_matches_its_manifest` runs everywhere. It checks the
archive hash, every member's size and hash, that no recorded file is missing
and no unrecorded file is present, and that the project's unit carries
every recorded argument except `-E` and the source operand, which the
importer supplies. The unit selects the `linux-6.8-x86_64-kbuild`
option profile, which accepts every recorded option; the classification and
reasons are in [`docs/reference/cli/capture.md`](../../docs/reference/cli/capture.md).
The options are not removed to make the import fit.

`linux_rbtree_locked_contracts_verify_offline` verifies the pinned proof
sidecars separately and asserts the selected proof count in each.

`linux_rbtree_locked_import_loads_offline` checks the import independently. It extracts the
closure into `inputs/` beside the committed project file, lock, and
artifact, loads them without the compiler, and parses the projected unit with
the optimizer-promise attributes refused. It pins the 29 functions the
dependency-closure projection defines, and checks that a changed header
cannot reuse the lock.

`linux_rbtree_locked_artifact_frontier` runs everywhere. On the committed
artifact, Click's C frontend rejects the whole unit first at
`././include/linux/compiler_types.h:176`, an anonymous struct inside a union member in the
artifact's first declaration, and the projection keeps 37 file-scope
declarations of 2,575.

`linux_rbtree_pinned_translation_unit_locks_and_reproduces_its_frontier` needs
the recorded compiler, identified by the SHA-256 of the driver and of `cc1`.
With it, `click capture` locks the project in a fresh copy; the
artifact is the recorded output and the lock agrees with the committed one in
everything but the paths of the preparing checkout. The recorded
preprocessing, run directly in the extracted closure, also yields exactly the
recorded 637,604 bytes.

The recorded compiler is Ubuntu 24.04's `gcc-13` package, which is what the
CI runners have. On a host with a different compiler that test checks
the closure, prints `linux-rbtree: NOT CHECKED` with the reason, and passes:
a different GCC is not a defect in the tree under test. Set
`CLICK_LINUX_RBTREE_REQUIRE_TOOLCHAIN=1` to make that case fail instead.

The unit omits `HOME` from the recorded environment, and the
importer does not allowlist it, because preprocessing does not read it: the
compiler driver and `cc1` do not name it, a traced run opens nothing under
it, and the output is byte-identical with it unset or set elsewhere. The
direct preprocessing step uses the recorded environment unchanged.

## Measuring the frontier

The first rejection says little about the rest of the artifact. To list
every file-scope declaration with its first rejection, run:

```sh
CLICK_LINUX_RBTREE_INVENTORY=/tmp/rbtree-inventory.tsv \
  cargo test --lib linux_rbtree_pinned
```

Each line has the original location, `accepted` or the diagnostic, and an
excerpt. A rejected declaration is blanked before the next one is tried, so
a declaration that needs it is rejected as well, and each declaration reports
only its first rejection. The measurement parses a growing prefix once per
declaration, so it is quadratic and is not part of the gate. The current
summary is in `design/kernel-preprocessing-inventory.md`.

## Rebuilding the closure

Download nothing inside the gate. To rebuild the archive, obtain the release
archive named in `manifest.json`, check its SHA-256, extract it, and build
the one object with the recorded compiler in a cleared environment:

```sh
env -i PATH=/usr/bin:/bin HOME=/tmp LC_ALL=C LANG=C make x86_64_defconfig
env -i PATH=/usr/bin:/bin HOME=/tmp LC_ALL=C LANG=C make lib/rbtree.o
python3 integrations/linux-rbtree/make-closure.py --linux-tree <tree>
```

The kernel build needs `flex`, `bison`, and the libelf development headers on
the host. The script checks every file against `manifest.json` before it
writes anything, and the archive is deterministic: sorted members, zero
timestamps and owners, fixed modes. A changed archive needs its new hash in
`manifest.json`.

One discrepancy is unresolved. The reproduced `.config` hashes to
`1d9edddb…bf1a90`, not the `75c6fd00…3797a` that the original capture
recorded. The `.config` is not read by this compilation. Every file that is
read matches its recorded hash where one was recorded, and the object file
and preprocessed output match theirs.

## License

The archive contains unmodified Linux kernel source, licensed under
GPL-2.0 with the Linux syscall note for the UAPI headers. The license texts
are in the archive.
