# Experimental Rust imports

Click accepts a safe subset of Rust 2021 and 2024, including generic code.
Its Rust importer
uses pinned, unmodified [Charon](https://github.com/AeneasVerif/charon) after rustc
type and borrow checking. Every imported body follows the native ULLBC control
flow path into Click's shared execution, memory, and certificate rules.
Verification uses the same sidecars, tactics, and bounded engine as C and C++.
[Language coverage](coverage.md) compares the Rust subset with C and C++.

On Linux x86-64 GNU and macOS arm64, `click add rust` installs the pinned
frontend and compiler runtime. Both hosts capture for
`x86_64-unknown-linux-gnu`. On macOS this selects the Linux branches of
target-dependent `cfg` declarations. The bundle includes that target's
standard library. With current captures, `click verify --locked` needs
neither Charon nor rustc.

The working example is
[`examples/basic-rust/borrow.rs`](https://github.com/clicklang/click/blob/master/examples/basic-rust/borrow.rs),
with its
[sidecar](https://github.com/clicklang/click/blob/master/examples/basic-rust/borrow.click).
It covers a scalar branch, a mutable reference helper that writes through a
local reborrow and then reuses its parent, and a caller proving a struct field's
final value while preserving its other field. A shared field borrow remains
stable while the disjoint field is mutated.

## Installed Rust frontend

Rust project units automatically use the bundle in
`CLICK_HOME/versions/VERSION/frontends/rust`. Its `frontend.json` identifies
Charon, its driver, rustc, and the sysroot. Extraction checks the Click
version, Charon revision and version, compiler commit, host, and driver layout.
The bundle supplies its own libraries and loader paths and ignores ambient
compiler flags.

- **Missing bundle.** Run `click add rust` on a supported host.
- **Incomplete or mismatched bundle.** Remove the frontend directory named in
  the diagnostic before reinstalling. Installation retains an existing bundle.
- **Development override.** [`CLICK_CHARON`](cli/environment.md#click_charon)
  selects a bundle directory or a source-built executable with its pinned
  rustup toolchain. Correct or unset the override if its identity check fails.

See [project units](cli/capture.md#project-units) for configuration and
[Rust release archive installation](../internals/testing.md#rust-release-archive-installation)
for packaging tests.

## Reproduce the example

Run `scripts/setup-environment.sh` once for Click's pinned stable toolchain.
Build pinned Charon and install its separate compiler with
`scripts/build-charon.sh --install-toolchain`, then run:

```console
cargo run --bin click -- capture examples/basic-rust/borrow.click
cargo run --bin click -- verify examples/basic-rust/borrow.click
cargo run --bin click -- profile examples/basic-rust/borrow.click
cargo run --bin click -- audit examples/basic-rust/borrow.click
cargo run --bin click -- expand --claim examples/basic-rust/borrow.click:18 --in-place examples/basic-rust/borrow.click
cargo run --bin click -- verify examples/basic-rust/borrow.click
```

Locked Rust imports also support focused proof tracing:

```console
cargo run --bin click -- verify --trace-proof update examples/basic-rust/borrow.click
```

Use a function or theorem name declared in the sidecar. `--trace-to LINE[:COLUMN]`
selects a written tactic within that proof. Only the named proof is checked;
other function contracts remain interfaces. Tracing validates the recorded
capture and does not rerun the compiler.

Every Rust example is a project: its `click.project.json` declares one Rust
unit per source, and a sidecar selects a unit with its ordinary `verifying`
path. A unit without a `crate` object is one `.rs` file compiled as a Rust 2024
library, with no other inputs:

```json
{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}}}}}
```

`click capture` runs the compiler with a bounded process and writes
`.click/captures/<unit>/<source>.ullbc` and `.click/captures/manifest.json`.
`click verify` reuses current captures and refreshes missing or stale ones.
Changes to the source, unit, artifact, or profile invalidate a capture.
Refresh captures after updating the extractor or adapter semantics.

A Rust unit's lock entry uses the envelope shared with C and C++, and its
import identity the shared formula ([`click capture`](cli/capture.md)); the `rust`
section records the lock schema, the source and the front end. Legacy
configurations still accept `"charon-trial"` as a backend compatibility alias.
Historical single-file crate/output labels inside serialized artifacts remain
stable.

Rust lock schema 9 records `frontend`: the Click release version, pinned Charon
version/revision, rustc commit and a SHA-256 identity of the complete extraction
and semantic profile. The front end's `identity` is the SHA-256 of that record,
so the import identity binds it to the unit, source closure and artifact. Local executable bytes, runtime paths and host
installation directories are absent. Source-built overrides use the same pins
and runtime handshakes, so equal inputs and extraction output give the same lock
as the packaged release. Extraction still detects executable changes during a
run. Single-file artifact source paths are normalized to their source filename;
crate paths remain relative to the unit root.

A schema-8 section, from releases before the `frontend` record, names the
exporter and Charon driver digests and the semantic profile it was prepared
under; it loads only while that profile is current. `click capture`
refreshes it into schema 9; a Click release or semantic-profile change also
requires refresh. Normal verification never rewrites a lock.

The typed decoder records the pointee of each reference, including array
bounds and slice element types. The `compositional-pointee-types-v1`
semantic profile requires a fresh `click capture` for older projects.
The saved artifact is still Charon output. The decoder's internal schema
and the lock schema have independent versions.

## Locked crates and qualified declarations

A unit with a `crate` object gives an explicit crate root and compiler
configuration:

```json
"adler2": {
  "language": "rust",
  "sources": {"src/lib.rs": {}},
  "crate": {
    "name": "adler2",
    "edition": "2021",
    "features": ["std"],
    "roots": ["adler2::adler32_slice"],
    "files": ["src/lib.rs", "src/algo.rs"]
  }
}
```

Click invokes rustc directly. For a local library, see
[direct Cargo path dependencies](#cargo-path-dependencies).
Editions 2021 and 2024 are supported. Roots are explicit qualified paths.
All compiler-read inputs, including unused modules and included data, must
appear exactly once in `files`. rustc dep-info checks that closure. A mismatch lists missing entries in
`crate.files` and extra configured entries, with bounded lists. If a module or
include is omitted, rustc may fail before emitting dep-info because only the
configured files are copied into the private compiler state. That error
retains rustc's filename/module diagnostic and explains how to check
`crate.files`; it never expands the compiler state implicitly. Files must
be regular, use normalized relative paths, and stay inside the unit root without symlinks. Environment-dependent source macros are rejected.


Extraction compiles a private state of those bytes. The aggregate source
hash covers every input, and configuration hashes bind the root, edition,
features, and entry points. Ordinary loading rechecks the full closure
without executing a compiler. Crate artifacts use the versioned
`click-charon-crate-v4` envelope; single-file units keep the earlier identity.

Module definitions and inherent methods retain compiler-resolved identities.
Proof identifiers encode tagged, length-prefixed path components, so `a::read`,
`b::read`, and `a_read` remain distinct even when their leaf names overlap.
Inherent methods include their resolved receiver type. Calls still follow
Charon's declaration IDs and execute imported bodies; names never grant a
library summary. Concrete assignment operators retain their trait,
implementation, signature, and associated-item checks across module paths.

Crate units support by-value returns of supported flat records, including owned
array fields and records with `Drop`. The concrete return layout enters the
kernel's aggregate-return interface: field values copy into fresh caller
storage. Reference, array, and
nested-record returns remain unsupported. By-value flat-record parameters use
the kernel aggregate-parameter interface: each callee receives independent
storage. Compiler moves consume the caller’s live value; compiler copies
preserve it. Record copies require plain scalar or supported array fields
and no destructor. These ownership events are checked at calls as well as
local assignments. Array parameters by value remain unsupported.

Contracts take owned parameters as `input: RecordType`. Use
`old(input.field)` for entry values when the body modifies the parameter.
Its private bytes have internal ownership and cannot be declared as contract
input resources. Passing a pointer field still requires the pointee's own
resource clauses; copying a record grants no ownership over its pointees.

Crate units import local named scalar constants (`bool`, `i32`, `u8`, `u16`,
`u32`, and target-width `usize`) with straight-line arithmetic initializers.
Each initializer retains its qualified identity and executes its imported CFG;
constant reads call that body through the ordinary checked function interface.
Sidecars prove an initializer contract before using its value in callers.
For example, a `CHUNK_SIZE` initializer computing `5552 * 4` needs a verified
`uint64 <qualified-initializer>() { ensures result == 22208u64; }` contract.
Overflow and other arithmetic obligations remain checked. Statics, anonymous
or trait constants, generic constants, references, initializer branches,
dependencies on other constants, and `const fn` calls remain unsupported.

Concrete `core::default::Default` implementations on local records execute
their imported bodies. Dispatch checks the standard diagnostic identity,
qualified trait path, associated method, implementation ID, signatures, and
return type. Ordinary constructors use the same body and return path. Sidecar
contracts use `struct <qualified-record> <function>(...)` and can state
`ensures result.field == value;`; those contracts must verify before callers
can use them.

The unchanged adler2 example proves `Adler32::default` and `Adler32::new` return
`a = 1`, `b = 0`. Concrete assignment operators also accept supported
by-value record operands through the checked call interface. Selecting the
complete checksum loop now produces a locked, prepared import, and its
`MOD` and `CHUNK_SIZE` initializer contracts verify. Its unchanged whole body
proves bounds, termination, and both final checksum fields against the common
specification for canonical seeds and every slice length, including full
batches and both remainders. General trait dispatch and arbitrary Rust
crates remain outside the supported subset.

### Cargo path dependencies

A project can verify its own library against a local dependency's
[interface](../concepts/library-interfaces.md). The
[two-crate example](https://github.com/clicklang/click/tree/master/tests/fixtures/rust-path-dependency)
has sibling directories `app` and `math`. In `app/Cargo.toml`, the caller declares

```toml
[dependencies]
math = { path = "../math" }
```

Set the Rust unit root to the common directory. Select `app/src/lib.rs` as
the source and `app::answer` as the proof root. Include the caller's
`Cargo.toml` in `crate.files` to enable path resolution. List both manifests
and all compiler inputs relative to the unit root. For this example the list
is `["app/Cargo.toml", "app/src/lib.rs", "math/Cargo.toml", "math/src/lib.rs"]`.

The sidecar imports `"math.interface.click"` explicitly. Its contract names
`math::shrink` using the dependency's library name. Click checks the
signature against the compiler declaration, proves the precondition at
the call and trusts the postcondition. A missing contract names the
function. To verify the implementation, treat the dependency as its own
verification project.

Run `click capture app.click` and then `click verify --locked app.click`.
Capture builds the dependency with the pinned rustc and extracts only
its declarations. Both manifests and the sources of both crates must
remain available and unchanged for locked verification. Replay needs
neither Cargo nor rustc.

This supports direct path entries and safe, non-generic free functions
with supported signatures. Each dependency key must match its library
name after converting hyphens to underscores. Use ordinary 2021 or 2024
libraries without features or build scripts. Registry and transitive
dependencies, workspace inheritance, procedural macros and target-specific
dependencies are outside this subset. Click reads the listed manifests
directly and does not use Cargo's resolver or `Cargo.lock`.

### Cargo registry dependencies

For a standalone library or workspace member with a `Cargo.lock`, let Cargo resolve the graph.
The [registry example](https://github.com/clicklang/click/tree/master/tests/fixtures/rust-registry)
depends on `memchr` and verifies a search on an empty slice. Its
`click.project.json` contains the library manifest and the functions to check.

```json
{
  "units": {
    "app": {
      "language": "rust",
      "manifest": "Cargo.toml",
      "roots": ["search::find"]
    }
  }
}
```

The manifest path is relative to the unit root. Cargo supplies the library
name, edition, activated features and resolved dependencies. Click
uses rustc's dependency information to discover local modules and included
files. Keep the usual `verifying "src/lib.rs";` in the sidecar and import
`"memchr.interface.click"` explicitly. The contract names
`memchr::memchr`. Click recognizes simple unconditional
`pub use crate::module::item` exports at the crate root. Otherwise use the
compiler's qualified declaration path. A missing contract names the item.

By default Cargo enables the package's default features. To select a
different build, add `"features": ["fast", "logging"]` and optionally
`"default_features": false` beside `manifest` in the unit. Each array entry
names one feature of the selected package. Cargo expands feature dependencies.
An empty list with defaults disabled requests no features. Both resolution
and compilation use the same selection. Changing either setting requires a
new capture, even when the source files are unchanged.

1. Generate and commit `Cargo.lock`. In a trusted checkout run
   `cargo click capture search.click` with
   Cargo on `PATH` and the Click Rust frontend installed. The separate `cargo-click` tool ships
   with `click add rust`. Treat it as a build command. It runs
   `cargo metadata --locked` for the verification target. Cargo may fetch
   registry packages. Set `CARGO_NET_OFFLINE=true` to require cached packages.
2. Commit the sidecar, interfaces and `.click/captures` alongside the
   project's sources and manifests. Cargo builds the locked library with
   the frontend's pinned compiler in a fresh target directory. This can
   execute arbitrary host code, including build scripts and procedural macros.
   The capture records package identities, features, checksums and the
   build scripts and macro crates reported by Cargo. It excludes dependency
   binaries and source trees.
3. Run `click verify --locked search.click` on a fresh checkout with Click
   alone. Changing the manifest, lockfile or a captured local input requires
   a new capture. Review trusted contracts after dependency updates. A
   matching signature alone cannot establish that the behavior is unchanged.

Click compiles with its own fixed flags, not the `rustflags` in Cargo's
configuration. Capture asks Cargo which settings that configuration makes for
the verification target and refuses a `--cfg` that Click did not compile with,
because it could select different source; a build script's `rustc-cfg` is
supported instead. Other flags are ignored, including `-C target-cpu` and
`-C target-feature`, so code under `#[cfg(target_feature = ...)]` can differ
from what your build compiles. Capture does not see a `RUSTFLAGS` environment
variable, and a later change to the configuration requires a new capture. A
build whose flags select other source is not the program that was proved.

Click checks the dependency calls reached from the selected roots. If a
contract is missing, the error names the function to import from an
`.interface.click` file. Dependency types and methods are unsupported.
For example, a parameter of type `&math::Token` produces a diagnostic
naming `math::Token`. An unselected function using that type does not
prevent verification of an independent root. Dependencies used only
inside a trusted library require no additional contracts. The same signature
limits as for local path dependencies apply.
This mode supports crates.io libraries, including transitive dependencies
and procedural macros. Custom registries are unsupported. For local
libraries outside a workspace use the explicit path configuration above.

Use the name visible to Rust in the caller when writing a dependency
contract. The [alias example](https://github.com/clicklang/click/tree/master/tests/fixtures/rust-aliases)
depends on two versions of the same package.

```toml
[dependencies]
legacy = { package = "memchr", version = "=1.0.2", default-features = false }
modern = { package = "memchr", version = "=2.8.2" }
```

Import separate contracts for `legacy::memchr` and `modern::memchr`.
Each alias is tied to its own locked package and compiler declaration.
Multiple versions used only inside dependencies need no extra configuration.
If a call reaches a function from an ambiguous transitive dependency, add
that version as a direct dependency with a distinct name.

The [Serde fixture](https://github.com/clicklang/click/tree/master/tests/fixtures/rust-serde)
uses `Serialize` and `Deserialize` derives. Its proof covers the selected
field accessor. It makes no claim about serialization. A selected root that
reaches generated code still has to meet Click's Rust restrictions.
When the compiler identifies a derived implementation, Click can name the
method that generated an unsupported item. For example, a refusal in
`Deserialize::deserialize` can identify a generated enum, even if the
source contains no explicit enum.

For a root build script, capture tracks the script source, passes its
`rustc-cfg` settings to extraction and snapshots UTF-8 files included from
`OUT_DIR`. Other environment-dependent source is unsupported. Build scripts
and macros can read additional files, environment variables or network data
that Click cannot track. Recapture when these change. Review the
`build_trust` package list in the capture manifest and the
[build provenance](../concepts/security.md) before relying on the proof.

### Cargo workspaces

Set the Click unit root to the workspace directory. Select a library by
pointing `manifest` at its member manifest, as in the
[workspace example](https://github.com/clicklang/click/tree/master/tests/fixtures/rust-workspace).
For example, `"manifest": "app/Cargo.toml"` selects the package in `app`.
A virtual workspace manifest alone does not select a library. Use one Click
unit per library you want to verify.

Cargo builds the selected library and its dependencies. A sibling member
used by that library still needs an imported interface for each function
the proof reaches. The capture tracks the workspace manifest and shared
`Cargo.lock`, the selected member's inputs, and manifests, build scripts
and rustc-reported sources of local library dependencies. Keep these files
inside the unit root. A sibling library that includes generated source from
Cargo’s temporary output directory is unsupported. Editing a tracked file
requires recapture. Unrelated
members' source files are unnecessary for replay. The usual source count,
size and environment restrictions apply to the combined local inputs.

## Signatures in Rust syntax

A sidecar for a Rust source states a function's signature as Rust does,
with Rust type names, and cast with `as`:

<!-- verified-example: tests/fixtures/rust-verification/fn_signatures.click -->
```click
verifying "borrow.rs";

fn add_byte(sum: u32, byte: u8) -> u32 {
    requires sum <= 4294967040u32;
    ensures result == sum + byte as u32;
}

fn times_three(value: u32) -> u32 {
    requires value <= 1431655765u32;
    ensures result == value * 3u32;
}

fn reduce(value: u32) -> u32 {
    ensures result == value % 65521u32;
}
```

A Rust source's function contracts require this form. A C-shaped signature
is refused with a suggestion of the `fn` form. A field through a
reference is `p.f`; `p->f` is refused. The
sidecar parser accepts every Rust integer and float type name, `bool`, `()`,
and a struct by name, but the importer admits only the types in
[Supported semantics](#supported-semantics); `usize` and `isize` are 64 bits. `expr as T` takes a
scalar type and binds as in Rust, tighter than a binary operator.

A parameter may be a reference, `&T` or `&mut T`, to a supported type.
The contract names what it refers to as Rust does: `*value` for the
referent and `parent.left` for a field. The type grants the authority a
safe caller holds, with no clause written:

- `value: &mut T` owns `*value` and `value: &T` views it for a scalar,
  an imported enum, or a struct whose fields are scalars or such structs.
  An inherent method's `&mut self` and `&self` do the same for the `impl`
  block's type.
- An owning enum also transfers its [type resource](#type-resources).
  A mutable reference consumes the resource at entry and produces it at
  exit. A shared reference views it. Moving a value into a function
  consumes the resource and returning it produces the resource.
- A [vector](#vec-values) reference covers both the header and the
  buffer. The buffer resource includes the resources of its elements.
- a slice `bytes: &mut [T]` or `bytes: &[T]` owns or views
  `bytes[0..bytes.len()]`, and an array `bytes: &[T; N]` owns or views
  `bytes[0..N]`;
- a box moved in, `b: Box<R>` for such a struct `R`, consumes
  `allocation(b, sizeof(R))` and `*b`, and a box moved out, `-> Box<R>`,
  produces `allocation(result, sizeof(R))` and `*result`.

The derived clause is the one a sidecar would write, so the callee is checked
against it and each caller must hold it. A sidecar that writes an `owns`,
`views`, `consumes` or `produces` clause naming the parameter (or `result`)
states its authority itself, and nothing is derived for it: `views
parent.right` on a `&mut Pair` promises the caller the field is not written.
`owns` through a shared reference is refused. A trait method, an explicit
`extern` or `contract` declaration and a reference to a struct containing a
box, pointer or array keep their written clauses. Click trusts an
`extern fn`, so it must have a `consumes` clause for each owning value it
takes: a `Box`, `Vec`, owning enum or struct, or a type parameter without a
`Copy` bound. Without one the caller would keep what it moved. `views` or
`owns` of the value, or a clause under an `if`, does not count. Write
`consumes Box<u64>(b);`, or for a struct with a destructor contract a clause
at each owning field
([`extern-owned-arguments`](https://github.com/clicklang/click/blob/master/tests/fixtures/rust-verification/extern-owned-arguments/handover.click)).
A generic `extern fn` cannot take such a struct by value, since
`consumes T(x);` states nothing about its fields; a verified generic function
can.
Click specializes a generic
function's transfers at the type arguments of each call.
Lifetimes may be written or
left out, `fn pick<'a>(value: &'a u32) -> u32`; the contract does not use
them. Type parameters are limited to the supported
[callable bounds](#function-pointers-and-named-contracts) and
[crate trait bounds](#trait-method-interfaces). A tuple struct's field is
named by its position, `self.0`.

A diagnostic about a function whose signature is written this way, and the
proof `click expand` writes for it, write its places the same way: a
slice's length `bytes.len()`, a cast `(x as u32)`, and a field through a
reference `p.field`.

<!-- verified-example: tests/fixtures/rust-verification/references.click -->
```click
verifying "borrow.rs";

fn choose(x: i32) -> i32 {
    requires 0 <= x;
    ensures result == (if x < 7 { x + 1 } else { 7 });
}

fn set_seven(value: &mut i32) {
    ensures *value == 8;
}

fn update(parent: &mut Pair) -> i32 {
    owns parent.left;
    owns parent.right;
    ensures parent.left == 8;
    ensures parent.right == old(parent.right);
    ensures result == 8;
}

fn shared_field(parent: &mut Pair) -> i32 {
    owns parent.left;
    views parent.right;
    ensures parent.left == 7;
    ensures result == old(parent.right);
}
```

A slice parameter `bytes: &[T]` or `bytes: &mut [T]` is one wide pointer.
Its type in Click's kernel is `Pointer(Slice(T))`. The data pointer
`bytes.as_ptr()` points to the first element and `bytes.len()` counts elements.
A reference to a fixed array, `&[T; N]`, has the thin pointer type
`Pointer(Array(T, N))`. A string slice `&str` has type `Pointer(Str)` and
counts bytes.

In a contract, `*bytes` names the whole slice. Use `bytes[i]` or
`bytes[a..b]` for an element or a range. Pointer arithmetic and pointer
comparisons require the data pointer, as in `bytes.as_ptr() + k`.
A function that returns `&[T]`, `&mut [T]` or `&str` also returns a single
value. Its contract can mention `result.len()` and `result.as_ptr()`.

A caller can bind a returned slice to a local and read it at a point where
the local was live. For example,
[`slice_returns::first`](https://github.com/clicklang/click/blob/master/tests/fixtures/rust-verification/slice-returns/returns.click)
calls `whole(bytes)` and indexes the returned `view`. The proof establishes
both `result == bytes[0]` and `at(statement(0).exit, view[0]) == bytes[0]`.
It can also name the data pointer at that point with
`at(statement(0).exit, view.as_ptr())`.

An index or a range bound keeps
its `usize` type, so nothing is cast and the contract states no bound on the
length:

<!-- verified-example: tests/fixtures/rust-verification/slices.click -->
```click
import click::integer;

verifying "borrow.rs";
theorem byte_reflexive(value: uint8) { ensures value == value by { close(); } }

fn length(bytes: &[u8]) -> usize {
    ensures result == bytes.len();
}

fn read(bytes: &[u8], index: usize) -> u8 {
    requires index < bytes.len();
    views *bytes;
    ensures result == bytes[index];
}

fn write(bytes: &mut [u8], index: usize, value: u8) {
    requires index < bytes.len();
    owns *bytes;
    ensures bytes[index] == value;
}

fn first(bytes: &[u8]) -> u8 {
    requires bytes.len() == 4;
    views bytes[0..4];
    ensures result == bytes[0];
}

fn increment_first(bytes: &mut [u8]) {
    requires bytes.len() == 4;
    requires bytes[0] < 255;
    owns bytes[0..4];
    ensures bytes[0] == old(bytes[0]) + 1;
} by {
    step_until(function.exit);
    have to_integer(old(bytes[0])) < 255 by { close(); }
    apply(integer::add_one_le_of_lt(to_integer(old(bytes[0])), 255));
    have 0 <= to_integer(old(bytes[0])) + 1 by { close(); }
    apply(integer::to_uint8_round_trip(to_integer(old(bytes[0])) + 1));
    have bytes[0] == old(bytes[0]) + 1 by {
        apply(byte_reflexive(to_uint8(to_integer(old(bytes[0])) + 1)));
        close();
    }
    close();
}

fn empty(bytes: &[u8]) -> bool {
    ensures result == (bytes.len() == 0);
} by {
    if bytes.len() == 0 { step_until(function.exit); close(); }
    else { step_until(function.exit); close(); }
}
```

A `bool` result is a specification `bool`
([Booleans](language/index.md#booleans)): `ensures result;` claims it is
`true`, and, as in Rust, a parenthesized comparison is a `bool` value, so
`ensures result == (bytes.len() == 0);` states it exactly. Outside a
parenthesized operand a comparison remains a proposition, and a C or C++
sidecar keeps every comparison a proposition. A `bool` parameter is a claim
too: `ensures early implies result == 7;`. Rust has no cast to `bool`, so
`x as bool` is refused.

In the program, a Rust `bool` is Click's `Bool`. A comparison, `!`, `&&` or
`||` that produces a `bool` value is the condition it tests, with no path
split: `let c = a < b;` and `match o { Some(b) => !b, None => true }` need no
written case split, and `a != b` over two `bool`s is their logical
disequality. `b as u8` and `b as i32` are 1 when `b` holds and 0 otherwise.
Slices of `bool` are not supported. Reading a `bool` through a reference `b`
owes that its byte is 0 or 1. The clause `views *b;` or `owns *b;`, written or
derived from the signature, says so. A `loop` block whose body writes `*b` and
reads it again needs its own `owns *b;`.

### Integer literals

An unsuffixed literal takes its type from what it is compared or combined
with, so `bytes.len() == 4` compares two `usize` values. Rust sidecars accept
decimal literals and the Rust radix prefixes `0x`, `0o`, and `0b`. Underscore
separators are accepted in the digits and before a suffix, as in
`65_535u16`, `0xff_ff_u16`, and `0b1_010usize`.

A suffix fixes the literal's native type: `i8`, `i16`, `i32`, `i64`, `isize`,
`u8`, `u16`, `u32`, `u64`, or `usize`. On the pinned target, `isize` and
`usize` are 64 bits. These are specification integer types; imported source
coverage is defined under [Supported semantics](#supported-semantics).
Floating-point suffixes and 128-bit integer suffixes are not supported.

A suffixed literal must fit its type; it is never truncated to make it fit.
A signed minimum, such as `-2_147_483_648i32` or `-(0x8000_0000i32)`, is
accepted under unary minus. The same positive magnitude is out of range.
Negating an unsigned suffixed literal is refused. Unsuffixed literals retain
contextual typing, including arbitrary-precision mathematical `Integer`
values when no native type is required.

<!-- verified-example: tests/fixtures/rust-verification/integer_literals.click -->
```click
verifying "literals.rs";

theorem literal_forms(word: u16, index: usize, signed_word: i32) {
    requires word == 0xff_ff;
    requires index == 0b1_010;
    requires signed_word == -0x8000_0000;
    ensures word == 65_535u16 by { close(); }
    ensures index == 0o12usize by { close(); }
    ensures signed_word == -2_147_483_648i32 by { close(); }
}
```

### Pure functions, predicates and theorems

A Rust sidecar's pure functions, predicates and theorems, their quantifier
and `let` binders, and algebraic datatype fields take Rust types too: the
scalars (`u8`, `i32`, `u32`, `u64`, `usize`, `bool`, ...) and a raw pointer
to one or to a crate struct, `*const T` or `*mut T`. Such a function takes values, not borrows,
and a reference `&T` is refused there. `x as T` casts in a body as in a
contract. The C forms (`uint8`, `const uint8*`, `x as int32`) still read
the same types.

A pure function, predicate, theorem or contract may use Click's tuples,
`(u32, u32)`, `(a, b)` and `t.0`
([grammar](language/grammar.md#tuples)). A `fn` signature takes and
returns a tuple of integers, `bool`s, slices and `&str`, `fn swap(p: (u32,
u32)) -> (u32, u32)` or `-> (&[u8], &[u8])`, which is the program's tuple
value ([tuples](#tuples)); a tuple holding a sized
reference, struct, enum or tuple is refused there.

A pure function may take a slice of scalars, `bytes: &[u8]`. The body reads
`bytes[k]`, `bytes.len()` and `*bytes`. Each slice is one argument of a call:
a slice parameter in scope, such as a `fn`'s `bytes` or another pure
function's, that parameter at another point, `old(bytes)` or
`at(point, bytes)`, or a slice built from a pointer and a length,
`slice::from_raw_parts(p, n)` (with `import click::rust::slice;`), as a
theorem over `p: *const u8` and `n: usize` writes it. Passing the pointer and
the length as two arguments is refused. Printed proofs write a call the same
way, `size(old(bytes))`. A call whose body reads the bytes is a value of the
state it is written at, as for a pointer argument: after a store to the slice,
`head(s)` and `old(head(s))` are different values, and goals spell the state.
A store elsewhere leaves the call unchanged
(`mdtests/a_function_of_a_slice_keeps_its_value_across_other_stores.md`).
The library's `Slice<T>`
(`library/rust/slice.click`) is the slice as one value, with `slice::len` and
`slice::as_ptr`; a `fn`'s slice parameter is that one value.

A theorem can bind a slice with `let saved = s;`. Both the claim and
its proof can use `saved.len()` and `saved.as_ptr()`. The binding retains
the element type of `s`.

<!-- verified-example: mdtests/slice_alias_methods.md -->

A slice in a value position is one `Slice<T>` value: the result of a pure
function, `fn half(bytes: &[u8]) -> &[u8]`, a type argument, `Option<&[u8]>`,
and an enum field, `Window(&[u8], usize)`. Rust's methods read it:
`half(bytes).len()`, `half(bytes)[i]` (a read under the caller's `views`) and
`half(bytes).as_ptr()`. They reduce without an `unfold` when the slice is
built, so `half(bytes).len() == bytes.len() / 2u64` closes by `close()`. A
slice value passes to a slice parameter as one argument,
`size(half(bytes))`. Failures print these forms, each reading back as
the same term: a written subslice as `bytes[1..3]` and its length as
`bytes[2..].len()`, a slice argument built from a pointer and a length as
`click::rust::slice::from_raw_parts(p, n)`. In a goal, a slice built as a
subslice prints as that subslice, `bytes[1..3]`: the kernel records it where
it is constructed, the same place its bounds are owed, so the printed form owes
nothing new when it is read back. A slice built any other way, such as the
body of `half` unfolded, prints as its construction,
`click::rust::slice::from_raw_parts(&bytes[1], 2u64)`. In a theorem
written in Click syntax, the library's calls print as calls,
`slice::len(slice::from_raw_parts(p, n))`. A slice is one built-in value,
a wide pointer holding its data pointer and its length, so `.len()` and
`.as_ptr()` of a constructed slice, such as a subslice, are its components
read in place, with nothing to unfold. A subslice,
`bytes[a..b]`, `bytes[a..]` or `bytes[..b]` of a slice parameter or a slice
value, is the slice value with data `bytes.as_ptr() + a` and length `b - a`
(`b` defaults to the length). It has no memory effect: `bytes[1..3][0]` reads
`bytes[1]` under the caller's `views`, and `bytes[1..3].len() == 2u64` closes
by `close()`. Its bounds are `usize`s, and they are Rust's: where Rust panics
unless `a <= b <= bytes.len()`, a subslice owes those bounds where it is
evaluated, as signed arithmetic owes its range. Under a guard, it owes them
only where the guard holds: `forall (k: usize) { k <= 2 implies ... bytes[k..2]
... }` owes `2 <= bytes.len()`, and the same claim without the guard is
refused. A bound the facts in scope do not establish is refused with its
condition, `not established: 5u64 <= bytes.len()`; establish it first, for
example `have half(bytes).len() == 2u64;` before `half(bytes)[1..]`. A
literal reversed range, `bytes[3..1]`, is refused as it is read. The
subslice is `slice::subslice(bytes, a, b)` from the
[slice library](library/index.md#slicesubslice). A method means what
its receiver's type says, however the receiver was introduced, so a slice
bound by a `match` arm, `Option::Some(s) => s.len()`, or by a `let`,
`let s = half(bytes); s[..1]`, reads with the same methods; a method the
type lacks is refused, "`Slice<uint8>` has no method `size`"
([methods](language/index.md#methods)). The
[byte-sum example](https://github.com/clicklang/click/blob/master/examples/rust-byte-sum/sum.click)
sums a prefix with `function prefix(bytes: &[u8], end: usize) -> Integer`,
whose body adds `to_integer(bytes[k] as i32)`, and calls it as
`prefix(bytes, i)`.

A method's contract is written in an `impl` block, `impl Type { ... }` or
`impl Trait for Type { ... }`, and its receiver is `self`, `&self` or
`&mut self`. It is the contract of the function the importer calls
`Type_name`. A trait with a type argument names its methods by that argument
too, as the importer does: the method of `impl MulAssign<u32> for Lanes` is
`Lanes_mul_assign_u32`, and of `impl AddAssign<&Lanes> for Lanes`,
`Lanes_add_assign_ref_Lanes`.

An item of a crate import is named by its path from the crate:
`fn quad::walk(bytes: &[u8]) -> u32`, a type `quad::Quad`, and
`impl adler2::algo::U32X4 { ... }`. The path stands for the name the
importer gives the item (`__rust_q_I4_quad_I4_walk`). A diagnostic prints
the path as a claim's owner, ``walk.click:12:1 (in quad::walk)``, and
`--trace-proof` takes it.
An operator-trait method prints in Rust's qualified form: the method of
`impl MulAssign<u32> for adler2::algo::U32X4` is
`<adler2::algo::U32X4 as MulAssign<u32>>::mul_assign`, a reference or by-value
argument reads `<T as AddAssign<&T>>::add_assign` or
`<T as AddAssign<T>>::add_assign`, and `impl Default for adler2::Adler32` is
`<adler2::Adler32 as Default>::default`. A call step can name an inherent method of
a concrete generic type as `step(generic_stack::Stack::<u32>::push, { ... })`.
A crate trait is named by its path,
and its method's implementation prints as
`<trait_methods::Square as trait_methods::Shape>::area` ([trait method
interfaces](#trait-method-interfaces)). `--trace-proof` takes that form, the
importer's name, or a `FILE:LINE` location in the sidecar; `--claim` takes the
location ([claim names](cli/expand.md#claim-names)). The importer names an inherent method by the
module its `impl` block is in, which Rust does not write: the method is
found in the import by its type and name, of which Rust allows one.

<!-- verified-example: tests/fixtures/rust-verification/impl_blocks.click -->
```click
verifying "borrow.rs";

impl Drop for Guard {
    fn drop(&mut self) {
        requires separate(memory(*self), memory(self.slot[0..1]));
        owns self.slot;
        owns self.saved;
        owns *self.slot;
        ensures self.slot == old(self.slot);
        ensures self.saved == old(self.saved);
        ensures *self.slot == old(self.saved);
    }
}

fn cleanup(value: &mut i32) {
    owns *value;
    ensures *value == 42;
}
```

A reference to an array, `&[T; N]` or `&mut [T; N]` with a scalar element,
is the pointer to its first element. Its type supplies pointer formation
bounds through the array's one-past address, including when coerced to a slice.
Reading or writing elements still requires explicit authority, so the
contract writes the length in its resource, `views bytes[0..4]`
([`examples/rust-array-slices`](https://github.com/clicklang/click/blob/master/examples/rust-array-slices/arrays.click)).

A signature the importer cannot lower is refused in the sidecar too: an
array or slice by value, a reference to a reference or to `()`, and a slice
or array whose element is not a scalar. `fn` in a C or C++ sidecar is
refused. Click's own words (`requires`, `ensures`, `owns`, `result`, the
tactics) are the same in every language.

### Function pointers and named contracts

A sidecar callable parameter must match the source signature. A mismatch
reports both types in C syntax, such as `uint32 (*)(uint32)` against
`int32 (*)(int32)`.

A parameter of a safe Rust-ABI function-pointer type of scalar parameters and
a scalar or unit result, `f: fn(i32) -> i32`, is a callback, as in C. A named
contract is written as a Rust item, `contract fn Doubling(x: i32) -> i32 {
requires ...; ensures result == x + x; }`, and `requires Doubling(f);` gives
a call through `f` that contract, and a function passing its own `f` on
needs the contract too. Passing a function item, `apply(twice, x)`,
reifies it as a pointer; the caller's proof needs `twice` to meet the
contract, which Click checks at the call from `twice`'s own contract. When
the two contracts agree only by a proof, a refinement theorem shows it,
naming the crate function as a value by its path, as Rust passes it:
`theorem twice_is_doubling() { ensures Doubling(function_pointers::twice) by
{ reveal(Doubling(function_pointers::twice)); close(); } }`, and the caller's proof applies it,
`apply(twice_is_doubling());`. The diagnostic that refuses the call suggests
that theorem. The importer reads Charon's `CastKind::FnPtr` of a
crate function item and its `FnOperand::Dynamic` call through a local, and
refuses unsafe or foreign function pointers and pointers of non-scalar
parameters
([`design/charon-trial/function-pointers`](https://github.com/clicklang/click/blob/master/design/charon-trial/function-pointers/callback.click)).

A named contract's value parameter is written with a Rust type,
`contract fn Adds(x: i32) -> i32 { let amount: i32; ensures result == x +
amount; }`, and attached with `requires Adds(f, { amount: k });`, as in C
([`design/charon-trial/parameterized-contracts`](https://github.com/clicklang/click/blob/master/design/charon-trial/parameterized-contracts/adds.click)).

A closure that captures nothing can be passed for such a pointer,
`apply(|y| y + y, x)`. The sidecar selects the written closure expression in its enclosing function: `fn closures::caller.statement(0).call(0).argument(0)(y: i32) ->
i32 { requires ...; ensures ...; } by { ... }`, verified like any function,
and the caller's proof shows it meets the contract the callee requires of
the pointer. The path counts written calls and arguments from zero. A closure
directly in a local initializer uses `statement(i).initializer`. Parentheses
and a reference around a closure leave this selection on the same expression. The importer keeps the closure's `Fn::call` body, rewritten as
a function of the closure's parameters, and reads Charon's cast of the
generated `ClosureAsFn` function as the closure's address. A closure called
directly is refused
([`design/charon-trial/closures`](https://github.com/clicklang/click/blob/master/design/charon-trial/closures/closure.click)).

A `&dyn Fn(i32) -> i32` parameter of scalar parameters and result is a
callback as a `fn` pointer is, and a closure passed for it may capture
variables, `shift(&|y| y + k, x, k)`. The closure's contract names its
captures as its body does, `fn capturing_closures::caller.statement(0).call(0).argument(0)(y:
i32) -> i32 { requires 0 <= k and k <= 1000; ensures result == y + k; }`,
and the callee states what it needs with a parameterized contract,
`requires Adds(f, { amount: k });`. Creating the closure gives a function
value carrying the closure's contract with its captures fixed to the values
captured, and a call requiring another contract of it holds when that
contract refines the required one, the caller's facts about the captured
values included. The check reads the contract facts the closure value
carries, looked up by its address, so a proof need not restate them; a
step that does writes the value as `statement(0).call(0).argument(0).result`.
The refinement uses exact routes and the condition
decider, not search: a capture of `k + 1` whose bound follows from a bound
on `k` is not shown. A shared borrow of a scalar is read when the closure
is created, which safe Rust's freezing of the borrowed variable makes
exact, and a `move` capture is copied. A closure that captures nothing is
its function's address. Captures by mutable reference, `FnMut` and
`FnOnce` callees, and non-scalar captures are refused
([`design/charon-trial/capturing-closures`](https://github.com/clicklang/click/blob/master/design/charon-trial/capturing-closures/closure.click)).

An `impl Fn(i32) -> i32` parameter, or one of a type parameter bound by
`Fn`, `fn apply<F: Fn(i32) -> i32>(f: F, x: i32)`, is a callable value as
`&dyn Fn` is, and the head writes it as the source does; a head has no
`where` clause, so a bound the source writes there goes in the head's
parameter list. A closure passed
for it is checked as one passed for `&dyn Fn`, and a crate function item,
`apply(inc, x)`, is its function's address. The importer reads the
parameter's type from its `Fn` bound and the output type constraint, a
call `TraitClause::call` through it as a call through the value, and the
closure state or `FnDef` constant the caller passes as the value; one
verified body covers every instantiation. Other callable bounds, including
`impl FnMut` and `impl FnOnce`, generic function items, and non-scalar callable
parameters or results are refused; crate trait bounds follow the
method-interface rules below
([`design/charon-trial/impl-fn`](https://github.com/clicklang/click/blob/master/design/charon-trial/impl-fn/closure.click)).

### Trait method interfaces

In [ordered keys](https://github.com/clicklang/click/blob/master/examples/ordered-keys/compare.click) the method contracts refer to
`TotalOrder::lt` on the keys. Each `impl` checks its own method bodies.
The proof of `dynamic` uses the [prefix lemma](https://github.com/clicklang/click/blob/master/examples/ordered-keys/order.click) under
the comparison contract. The caller still needs the borrow and the
precondition on the comparison counter. The verifier reports the
abstract `Compare::cmp` contract as an external assumption.

A method of a crate trait, `pub trait Shape { fn area(&self, scale: i32) ->
i32; }`, has a contract in a `trait` block. Put required methods in an
imported `.interface.click` file and name the trait by its path, as in
`trait trait_methods::Shape { fn area(&self, scale: i32) -> i32 { requires 0
<= scale and scale <= 1000; ensures scale < result and result <= 3001; } }`.
A sidecar verifying a default method declares that method separately in
its own `trait` block.

A call through a trait bound, `shape.area(scale)` for `shape: &T` and
`T: Shape`, or through a `&dyn Shape`, uses that contract. The caller
establishes the `requires` and may use the `ensures`. The head writes a
bound parameter as the source does,
`fn trait_methods::total<T: trait_methods::Shape>(shape: &T, scale: i32)`
or `shape: &dyn trait_methods::Shape`. A call on a known type,
`square.area(scale)`, is a call of that type's implementation, under its
own contract.

Each implementation is written in an `impl` block naming the trait and the
type by their paths, `impl trait_methods::Shape for trait_methods::Square
{ fn area(&self, scale: i32) -> i32 { ... } by { ... } }`, and verified as
any method is. It inherits the interface: the interface's `ensures` join its
own in the contract proof of
`<trait_methods::Circle as trait_methods::Shape>::area`; an implementation that writes no `requires` takes the
interface's. The inherited clauses are read with the implementation's own
names for its parameters: `Square`'s `area` names `scale` as `factor`. It may accept more calls than the
interface, a wider precondition, and its `requires` are checked to follow
from the interface's by the check that forms a named contract at `&f`,
which reads each clause exactly or decides a bare comparison: `requires 0
<= scale; requires scale <= 2000;` follows from `requires 0 <= scale and
scale <= 1000;`. An implementation whose `requires` do not follow is
refused, naming both, as is one with no contract. Without a `trait` block,
a call through the trait has no contract.

A default method, `fn twice(&self, scale: i32) -> i32 { self.area(scale) +
self.area(scale) }` in the trait, can be verified with its contract in a
sidecar `trait` block: `fn twice(&self, scale: i32) ->
i32 { requires ...; ensures result <= 6002; } by { ... }`.
The proof may be omitted, as any function's may; a contract the body does not
meet is refused either way. Only an imported interface file declares a default
method without proving it.
The body is verified once, for every type: a call of `area` in it is a call
through the trait, under `area`'s interface, and with object state it holds
the object as any method of the trait does. A call of `twice` through a
bound or `&dyn` is checked against its interface; a call on a type whose
`impl` keeps the default, `square.twice(scale)`, is a call of the default
body, with the struct packed into its object as for a generic call. An
`impl` that writes its own `twice` inherits and refines the interface as
for any method
([`design/charon-trial/trait-methods`](https://github.com/clicklang/click/blob/master/design/charon-trial/trait-methods/shapes.click)).

The interface's receiver is a reference to a value of a type it does not
know: the interface reads nothing through `self` and holds none of its
resources, except its trait's object state (below). An implementation
whose contract needs private receiver fields fails refinement. The
interface can transfer a by-value argument's own type resource or the
result's. For example, `Container<T>::put` consumes `T(value)` and
`Container<T>::take` produces `Option<T>(result)`.
Every implementation a call can reach is in the
import, since a generic call names its instance's implementation and a
`dyn` coercion its vtable, and each one is checked. The importer refuses a
crate trait with const generics, associated items, or supertraits, a method
that is generic or takes no `&self` or `&mut self`,
parameters other than scalars and type parameters, results other than those or
`Option` of them, an implementation for anything but a
crate struct, and a generic implementation other than one whose type
parameters are its trait's arguments (below)
([`design/charon-trial/trait-methods`](https://github.com/clicklang/click/blob/master/design/charon-trial/trait-methods/shapes.click)).

A crate trait may have type parameters, `trait Scale<T> { fn scale(&self,
x: T) -> T; }`. Each instance the crate implements or calls through,
`Scale<i32>`, is its own interface: its methods are the interface functions
`generic_traits::Scale<i32>::scale`, and its implementations are
`<generic_traits::Square as generic_traits::Scale<i32>>::scale`. A sidecar
may state every instance's interface once, in a block naming the type
parameters, and an instance's in a block naming its types; an instance's
interface is the generic block's clauses with its types for the
parameters, then its own block's. `trait generic_traits::Scale<T> { fn
scale(&self, x: T) -> T { ensures result != x; } }` binds every instance,
and `trait generic_traits::Scale<i32>` adds `requires 0 <= x and x <= 1000;
ensures x < result;` at `i32`. An implementation inherits and refines its
instance's interface in its contract proof, and a call through `S:
generic_traits::Scale<i32>` or `&dyn generic_traits::Scale<i32>` assumes
it. The generic block is also checked once for every type, whether or not
the import uses an instance: its interface, `generic_traits::Scale<T>::scale`,
is lowered with `T` an abstract type, whose values have `==` and `!=` and
nothing else. A clause that needs more, `ensures x < result;`, means
something at some types only and is refused there ("the generic interface
... does not mean something at every type"); it belongs in an instance's
block. A generic block whose object carries state (below) is read so too,
with its object at the abstract types. An instance is taken at `i32`, `u8`,
`u16`, `u32`, `usize` or `bool`, and the importer refuses a default method
of a generic trait
([`design/charon-trial/generic-traits`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-traits/shapes.click)).

Generic code is verified once for every type. An implementation whose type
parameters are its trait's arguments, `impl<T> Keep<T> for Echo`, and a
function generic over a type parameter bound by nothing but `Copy` or
`Clone`, `fn pick<U: Copy>(first: bool, a: U, b: U) -> U`, are imported once
with an abstract type, and the sidecar writes them so, `impl<T>
generic_impls::Keep<T> for generic_impls::Echo { ... }` and `fn
generic_impls::pick<U: Copy>(...)`. A value of `T` is passed, returned,
held in a local and compared with `==` and `!=`; the body is proved once,
and the implementation refines the generic block's interface. A head writes
`T: Copy` only where the Rust source bounds `T` so: a value of a `Copy`
parameter owns nothing, so an invented bound would drop what `T(x)` holds, and
it is refused. A call at
scalar types, `echo.keep(x)` with `x: i32`, calls the instance
`<generic_impls::Echo as generic_impls::Keep<i32>>::keep`, which the import
declares and whose contract is the generic function's at those types: a
clause that reads its abstract values only by `==` and `!=` means the same
at every type. A type argument can be a scalar, a crate struct, an owned
value or an abstract type of the calling generic code. Generic code
drops a `T` by the abstract drop, which consumes `T(x)` and requires
`Destruct::ready<T>(x)`. A function that
only moves an owner can accept it even when dropping it would require
a proof. When an instance drops an input with user cleanup, see
[generic destructor effects](#generic-destructor-effects).
A type parameter can own memory, so a
generic contract cannot say that every value is unchanged, `ensures forall
(v: T) { v == old(v) }`: at `T = Box<u32>` that covers a box the function
writes through another parameter. `at(point, v)` of a quantified value is
refused, and `old(v)` needs a premise that says where the value came from: `o ==
Option<T>::Some(v) implies result == old(v)` for a by-value parameter `o`,
`old(*p)` for a reference parameter `p`, or a `result` another clause equates
to one of these. The clause compares `old(v)` with `result` or a place such
as `*p`, never with `v`, which the call may have dropped. To say that a box in
`result` keeps its contents, match on it: `match result { Option::None =>
true, Option::Some(p) => (*p == old(*p)) }`. A
`T: Copy` bound does not lift this. A generic
predicate cannot read a `v: T` of its own at another point; it takes the two values
as two parameters. At a struct, `exchange<T: Copy>(left: &mut T, right:
&mut T)` called with two `&mut generic_struct_values::Pair` is the instance
`exchange<generic_struct_values::Pair>`, and its `ensures *left ==
old(*right)` compares two struct values: every field of one equal to the
same field of the other. A struct's value is all its fields: `*p`, and a
by-value struct parameter or result compared whole, compare field by field,
and a struct value is written `generic_struct_values::Pair { x: a, y: b }`.
A derived `Clone` of a `Copy` struct, which a `Copy` bound reaches, is the
copy Click already makes
([`design/charon-trial/generic-struct-values`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-struct-values/values.click)).
At an abstract type, `read_twice<U: Copy>` calling `read(cell)` calls `read<U>`, whose
contract is `read`'s with `T` read as `U`, and a call at the callee's own
parameter names calls the generic function itself. A reference to a value
of `T`, `&T` or `&mut T`, points at one value of `T` in memory, its
`sizeof(T)` bytes, as a generic struct's field is: `fn peek<T: Copy>(value: &T) -> T { views
*value; ensures result == *value; }` reads it, and a caller at `u32` lends
`&mut slots.a` as it lends any `&mut u32`
([`design/charon-trial/generic-refs`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-refs/refs.click)).

A generic struct, `struct Cell<T> { value: T, count: u32 }`, holds values of
its type parameters in memory. Each instance a type names is a record of its
own, written with its arguments in the sidecar, `generic_structs::Cell<T>` in
generic code and `generic_structs::Cell<i32>` in a caller. An
instance has the size and field offsets rustc gives it, which need not follow
declaration order: `click capture` records them for each concrete instance the
crate uses, and for the generic struct when they are the same at every type.
Any other instance, such as one at an abstract `T`, has a symbolic layout, its
fields at `offsetof` terms and a `T` field taking `sizeof(T)` bytes (below).
A generic function over the
struct, `fn read<T: Copy>(cell: &generic_structs::Cell<T>) -> T { views
cell.value; ensures result == cell.value; }`, is verified once: a store of a
`T` value into a field and a load from it are value moves, and two fields of
`T` are two values. Each instance a call names has the generic function's
signature and clauses at its types, read again at the instance's own layout:
`read<i32>` reads `Cell<i32>`'s `value` at its offset. A sidecar does not
write an instance's block; `fn generic_structs::read<i32>(...)` is refused.
The struct's own methods are written once in a generic `impl` block,
`impl<T: Copy> generic_structs::Cell<T> { fn get(&self) -> T { ... } by
{ ... } }`, named `generic_structs::Cell<T>::get`; a call at `u32` calls
`generic_structs::Cell<u32>::get`, whose contract is the block's at `u32`,
and an `impl` block at an instance, `impl generic_structs::Cell<u32>`, is
refused. A method can have type parameters of its own, `fn beside<U: Copy>(&self,
x: U) -> U`, in a generic `impl` block or a plain one; its contract is also
written once, and a call uses it at the types of both lists. Ownership
and `Destruct::ready<U>(x)` follow the corresponding parameter. For example,
a method `fn release<U>(&self, x: U)` on `Cell<T>` can consume `U(x)`
and require the readiness of `x` even when `T` is `Copy`.

A generic struct's field can have a parameter, scalar, enum,
vector or box type. Its [inherent `impl` blocks](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-structs/cells.click)
name its parameters in order. A generic struct can also implement
[`Drop`](#record-destructors). Its method may rename the parameters.
A struct's type parameter declared `T: ?Sized` is refused, and so is a
function's unless a crate trait bounds it: a box of an unsized type is wider
than an address.

A generic struct holding a box, `struct Node<T> { value: T, next:
Option<Box<Node<T>>> }`, has drop glue generic over its parameters, verified
once against `impl<T> Destruct for generic_stack::Node<T> { fn
drop_glue(&mut self) { ... } by { ... } }`; a drop at an instance,
`Box<Node<u32>>`'s, calls the glue's instance, `Node<u32>`'s, whose contract
is the block's written out at `u32`. The stack moves its elements. Its
`impl<T>` supplies no copy guarantee. The `Cons` arm of `nodes<T>`
owns `T(p.value)` as well as the allocation, storage and tail.
`push` transfers the value into that resource. `pop` transfers it into
the returned `Some`. Only destruction requires `Destruct::ready<T>(x)`
for each `x` listed in the remaining values. The node's glue consumes
`T(self.value)` and proves `Destruct::ready<T>(self.value)` for
`mem::drop<T>` before the recursive call. The lemma `listed_tail`
shows that the same precondition holds for every value in the tail.
For a stack of `u32`, the readiness check specializes to `true` even
when the stack still contains elements. The generic `drop_singleton`
leaves one element on the stack. It uses `push`'s postconditions for
the initialized head, length and list contents, and its own precondition
for the element's readiness at scope exit.
[`design/charon-trial/generic-stack`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-stack/stack.click)
verifies a generic stack, imported unchanged: `Stack<T>`'s `new`, `push`, `pop` and `size` are verified
once for every `T`, `push` and `pop` making the list `Cons(value, old list)`
and its tail and returning `first(old list)`, with `len` the list's length,
and `round_trip` returns `Some(x)` through their instances at `u32`.

A resource takes type parameters as a generic function does, `resource
cell<T: Copy>(c: *mut generic_resources::Cell<T>) { field value: T; owns
c.value; fact c.value == value; }`, and each use names its arguments:
`cell<T>(cell)` in a generic function's contract and proof, `cell<u32>(cell)`
in a caller's. The sidecar writes the resource out at its own parameters,
whose body and the generic functions over it are checked once for every
`T`, and at each argument list a use names, each a resource of its own laid
out at its types; a use in a body is at the instance's arguments. A call to
a generic function consumes and produces the instance at the call's types,
so `fn set_and_get(cell: &mut generic_resources::Cell<u32>, x: u32) -> u32 {
consumes before: cell<u32>(cell); produces after: cell<u32>(cell); ensures
result == x; }`, with the proof omitted, proves through `write<u32>` and
`read<u32>`, holding the produced instance under `after` at the exit
([language reference](language/index.md)). A `step` names a generic callee
with its arguments, `let { after: c } = step(generic_resources::write<u32>(cell,
x), { before: b });`. A generic resource takes no callable parameters.
Its [resource bounds](language/grammar.md#resource-bounds) are checked
at each use. A Rust `Copy` parameter satisfies both `Copy` and
`TrivialDrop` within its own scope. A `Clone` annotation alone supplies
neither. The cleanup bound does not require an implementation of Rust's
`Drop` trait
([`design/charon-trial/generic-resources`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-resources/cells.click)).
A use's type arguments are scalars or crate types named by path, so
`owned_box<boxed::Cell>(b)` is written out at `boxed::Cell`'s layout. A
resource may own a value of an abstract type in its own allocation through
a raw pointer to it: `resource owned_box<T>(p: *mut T) { ...; owns
allocation(p, sizeof(T)); owns *p; }`. There `sizeof(T)` is the number of
bytes a value of `T` takes, a term that is the type argument's own size at
each instance, and `*p` owns that many bytes
(`charon_generic_resource_owns_a_value_of_any_type_in_its_allocation`). A
generic struct holding a `T`, `Wrap<T>`, has a symbolic layout: rustc may
reorder its fields, so each field lies at `offsetof(Wrap<T>, value)` and the
struct takes `sizeof(Wrap<T>)` bytes, terms that are each instance's own
numbers. Two fields of one object are apart by the layout whatever their
offsets, and each lies inside the object's bytes; a claim that such a size
or offset is one number does not hold for every `T`.

A call through `Keep<i32>` may run a generic implementation, so one
answers to the instance blocks too: at each instance of the trait the crate
names and the implementation covers, its contract, read at the instance's
types, must imply that instance's interface. A block for `Keep<i32>` may add
`requires`, and promises that repeat the generic contract's or are one
comparison it decides, `result <= x` from `result == x`. Others are refused
even when they follow, such as an `or`, an `implies`, a quantifier or
arithmetic that relates `result` to `x`: write the promise in the
implementation's own contract, if it holds for every `T`, or write a concrete
implementation
(`charon_generic_implementations_refine_each_instance_block`).

A generic trait's object may carry state, as any trait's does (below). Its
object is a generic resource of the trait's type parameters,
`bags::Bag::object<T>`, whose fields are the generic block's functions:
`function last(self) -> T;` and `function items(self) -> List<T>;`. The
generic block's interface holds the object at `T`, and each instance's at
its types, `bags::Bag::object<i32>`. An `impl` of an instance defines the
functions at its types, `function items(self) -> List<i32> {
List<i32>::Cons(self.value, List<i32>::Nil) }`. The binding uses that instance's
definitions
([`design/charon-trial/generic-trait-objects`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-trait-objects/shapes.click)).

An implementation for every type of a generic struct, `impl<T: Copy>
Holder<T> for Wrap<T>`, is written in the sidecar as the source writes it,
`impl<T: Copy> generic_state::Holder<T> for generic_state::Wrap<T> {
function held(self) -> T { self.value } ... }`, naming the trait's type
parameters as its `trait` block does. Its methods are verified once, with
`T` abstract, on the struct's memory, `<generic_state::Wrap<T> as
generic_state::Holder<T>>::put`, and refine the generic block's interface
read there. Where a caller passes a `&mut Wrap<u32>` as a `Holder<u32>`'s
object, through a bound or `&mut dyn generic_state::Holder<u32>`, it is
packed into `Holder::object<u32>` with the definitions read at `u32`. Its
binding and release use the definitions at the trait instance the import
declares. A struct is packed at an instance's scalar types only
([`design/charon-trial/generic-state`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-state/holders.click)).

### Trait object state

A trait block may declare model functions of its object, `function
size(self) -> i32;`, which are the object's state: the trait's object is a
sealed abstract resource, `trait_objects::Shape::object`, with a field for
each function. A `&self` or `&mut self` method of the trait, a parameter
`x: &T` or `x: &mut T` with a `T: Trait` bound, and `x: &dyn Trait` or
`x: &mut dyn Trait` each hold the object `x` refers to, with no clause
written for it, and read its state as `size(x)`. A shared reference keeps
it, so the caller still knows `size(x)` after the call, and an `ensures`
reads it as it was at entry. A mutable one may change it: an `ensures`
reads the new state, `size(self) == half + half`, and `old(size(self))` the
state at entry, and the caller knows only what the `ensures` say. No proof
folds or unfolds the object: it has no body. A trait's model declarations
and required method contracts can live in an imported `.interface.click`
file. The sidecar's
`impl` blocks define the model functions and verify the methods against
those contracts.

The same field can be written `object_resource(x).size`. This selects
the resource already associated with the receiver `x` in the contract.
Checked certificates can use that form for field reads.

Each `impl` of such a trait defines every function from its type's
fields, `function size(self) -> i32 { self.side }`; an `impl` that omits
one is refused. A definition reads only the struct's own memory, and the
resource its block names (below). Its methods are stated on the struct's own memory, `owns
*self` for `&self` and `&mut self`, with `size(self)` read as the definition in its own
clauses and in the interface's it inherits, and its proof is an ordinary
method proof. Click checks refinement against the inherited interface on
that memory, using the implementation method's identity.

Where a struct reference becomes the object, at a call that instantiates a
bound type parameter with the struct or coerces it to `&dyn Trait`, the
importer binds the object before the call and releases it afterward. Click
selects the transfer contract by concrete type, trait instance, and borrow kind.
Proofs can
select the binding by its written call and argument, for example
`statement(1).call(0).argument(0).binding`. A method call uses
`.receiver.binding` for the receiver. The suffix `.release` selects the matching
transfer back after the call. At the binding frontier,
`let { object_resource(): packed } = step(statement(1).call(0).argument(0).binding);`
names the resource so the proof can read `packed.size`. For a `&mut`
reference, pack consumes the struct's memory and produces its object, whose
fields are the definitions read on it, and unpack returns the memory with
the definitions equal to the fields. For a shared reference, the shared pack
views the memory and produces, beside the object, a resource that keeps the
memory lent until the shared unpack consumes both; nothing can change it
meanwhile, so the caller keeps every field. An implementation's `&self`
method likewise only views `*self`. A caller passing `&Square { side: 3 }`
therefore knows `size` is `3` and gets the interface's guarantee read with
that value, and keeps the fields `size` does not read (`tag_after_dyn`); one
lending `&mut square` gets back a struct whose fields the definitions equate
to the object's new state, so after `reset(&mut square, half)` it knows
`square.side == half + half` and nothing of the side it lent. A default
method's body holds the object as the trait's other methods do. A generic
trait's object is a generic resource (above)
([`design/charon-trial/trait-objects`](https://github.com/clicklang/click/blob/master/design/charon-trial/trait-objects/shapes.click)).

An implementation whose object's state is not in its struct's fields, such
as a value in a box the struct points at, names the resource holding it in
its `impl` block, `resource state: boxed(self.item);`, and defines the
trait's functions from that resource's fields, `function item(self) ->
Option<u32> { state.value }`. Its methods hold the resource beside the
struct's memory, `owns state: boxed(self.item)`, with arguments read where
the clause is, so a method that replaces the box leaves `state` at the new
`self.item`. The pack consumes the resource with the memory, and the unpack
produces a new instance holding the object's final state. A caller that
lent its own, `owns state: boxed(slot.item)`, holds that instance under
`state` at its exit
([`design/charon-trial/resource-state`](https://github.com/clicklang/click/blob/master/design/charon-trial/resource-state/slots.click)).

The resource may be generic, and the functions any type its fields have. The
generic stack implements `trait Container<T>` once for every `T` with
`resource state: nodes<T>(self.head); function items(self) -> List<T> {
state.values }`, beside `function size(self) -> usize { self.len }`. The
interface's clauses may compare mathematical integers of the object's
state, `requires to_integer(size(self)) == length(items(self));`, and the
refinement check reads them on the implementation's memory and resource
as it reads other clauses; an `Integer` range fold in such a clause is
refused. A function's proof names a parameter's object
state as its clauses do, `apply(first_cons(x, old(items(container))));`, so
a caller through `&mut dyn Container<u32>` can apply lemmas about the list
([`design/charon-trial/generic-container`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-container/container.click)).

### Unmangled symbols

`#[no_mangle]` and `#[export_name = "..."]` have no effect on verification, but
an item is refused under a symbol the compiler or `std` uses for the C library's
or the runtime's own: rustc calls `memcpy` for a large copy, LLVM knows `abs` and
`remove`, and `std` calls `write` and `malloc`. Such an item would take calls the
crate does not write. The names are in
`src/languages/c/syntax/compiler_builtins.rs`. The rule covers every source file
of the crate, its workspace members and its generated sources, whether the roots
reach the item or not. It also refuses either attribute where the symbol cannot
be read: in a macro the crate defines, as `#![no_mangle]` inside a function, or
with a value other than a plain string, such as `concat!(...)`. `asm!`,
`global_asm!` and `naked_asm!` may hold only instructions, numbered labels and
data, in plain string literals: a named label, or a directive such as `.globl` or
`.set`, can define any symbol. Click does not look for such items in the code of
crates.io dependencies
(`tests/rust_import.rs::rust_items_linked_under_library_symbols_are_refused`).

### `extern` block functions

A `safe fn` declared in an `unsafe extern "C" { ... }` block has no body in
the crate, and a call to it needs no `unsafe`. The sidecar imports `ffi.interface.click`, which states the contract for
`fn extern_functions::clamp_reading(raw: i32) -> i32`. A caller must establish
the `requires` and may use the `ensures`. An interface contract takes no
program proof. A verified `fn` for such a declaration is refused. Charon keeps no parameter names for a foreign item, so the head
names them; its types must be the declaration's. Parameters and the result
are scalars, or `()` for the result. An `unsafe fn` item and other ABIs are
refused, as their calls need `unsafe`. Functions of other crates are not
imported
([`design/charon-trial/extern-functions`](https://github.com/clicklang/click/blob/master/design/charon-trial/extern-functions/ffi.click)).

### Core library methods

A call of a Rust core integer method, `a.min(b)`, `x.checked_add(y)` or
`n.unsigned_abs()`, calls an external function whose contract is a one-line
contract in `library/rust/integers.interface.click`
([Rust integer methods](library/index.md#rust-integer-methods)):
`extern fn u32::min(a: u32, b: u32) -> u32 { ensures result ==
click::rust::u32::min(a, b); }`. The importer appends the line of each method
an import calls, and only those. The extern's path names the program's
function; its `ensures` names the specification function of the same path,
which the library defines, with the others of each integer type, in
`library/rust/<type>.click`
([Rust core methods](library/index.md#rust-core-methods)), so
a sidecar writes the same function after importing its module: after
`import click::rust::u32;`, `fn smaller(a: u32, b: u32) -> u32` calling
`a.min(b)` verifies `ensures result == u32::min(a, b);`.

For a byte `b`, `b.is_ascii_digit()` tests [`bytes::ascii_digit`](library/index.md#bytesascii_digit),
the inclusive range 48 through 57.

The [decimal parser](https://github.com/clicklang/click/blob/master/examples/rust-parse-u32/parse.click)
combines this test with `checked_mul`, `checked_add` and `?`. It verifies
both outcomes against [`bytes::valid_decimal_u32`](library/index.md#bytesvalid_decimal_u32)
and the exact value against [`bytes::decimal_value`](library/index.md#bytesdecimal_value).

For a byte `b`, `b.is_ascii_whitespace()` reads a shared reference and tests
[`bytes::ascii_whitespace`](library/index.md#bytesascii_whitespace).
This includes tab, line feed, form feed, carriage return and space.
Vertical tab (11) is excluded.

The importer recognizes `min` and `max` of `Ord` and the inherent
`wrapping_add`, `wrapping_sub`, `wrapping_mul`, `saturating_add`,
`saturating_sub`, `checked_add`, `checked_mul`, `checked_sub` and `abs_diff` of every
integer type, and `unsigned_abs` of a signed one, by the callee's identity and
signature. A `checked_*` result is the library's `Option`. `o.unwrap_or(d)` of
an `Option` calls `Option::unwrap_or` the same way, whose contract
states its result with `click::rust::option::unwrap_or(o, d)`. A
sidecar can selectively import the helper with
`import click::rust::option::{unwrap_or};`. The `Result` method uses
`click::rust::result::unwrap_or` ([Result values](#result-values)). `unwrap` and `expect` are described under
[Panics](#panics). Use `reveal` to add the library function's defining
equality. To prove its value on the branch where `a` is smaller, write
`have u32::min(a, b) == a by { reveal(u32::min(a, b)); close(); }`.
Each contract is an assumption, listed in [trust](../concepts/trust.md); each
library function is checked at the edge of its type in
`mdtests/stdlib_every_symbol.md`.
[`design/charon-trial/core-methods`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.click)
verifies calls at several widths.

[`std::mem::swap`](library/index.md#memswapt) and `core::mem::swap`
exchange two initialized values through exclusive references. No `Copy`,
`Clone` or `TrivialDrop` bound is needed. The caller retains the resources
of the two values. The postconditions identify the new slot for each
value. The [generic swap proof](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-swap/swap.click)
checks an exchange twice, transfers an `Option<Box<T>>` into an empty
slot, swaps two `Vec<Option<Box<T>>>` values and returns one of two boxes
while dropping the other.

`xs.swap(a, b)` on a mutable slice of integers calls an instance of
`slice::swap<T>`, whose contract states the call's effect rather than a
result. The contract is the generic `extern fn` block in
`library/rust/core.interface.click`, written out at each called element type as a
sidecar's generic function is, with the instance's own parameter names by
position. Other generic core methods are stated there the same way:
the `Vec` methods ([Vec values](#vec-values)), `Option` and `Result`
`unwrap`, `expect` and `unwrap_or` ([Panics](#panics),
[Result values](#result-values)), and the slice-iterator operations
([Rust core interfaces](library/index.md#rust-core-interfaces)). The importer
maps generic methods to library paths. For concrete integer and `str`
methods it reads the signatures directly from the bundled interface files. The instance at `u32` is:

```text
extern fn slice::swap<u32>(s: &mut [u32], a: usize, b: usize) {
    owns *s;
    requires a < s.len();
    requires b < s.len();
    ensures s[a] == old(s[b]);
    ensures s[b] == old(s[a]);
    ensures forall (k: usize) { k < s.len() and k != a and k != b implies s[k] == old(s[k]) };
}
```

The two `requires` are Rust's index panics, so a caller shows both indices in
bounds. An element the call keeps is the last clause at its index: after the
call, `instantiate(forall (k: usize) { ... }, 1u64)` gives `xs[1] ==
old(xs[1])` once `1u64 < xs.len()` is held. Other core methods, such as `pow`,
remain unmodeled calls, refused with the callee's name.

## Supported semantics

The scalar slice supports every integer width but 128 bits, `i8`, `i16`,
`i32`, `i64`, `isize`, `u8`, `u16`, `u32`, `u64` and `usize`, each the C
integer of its width, `isize` and `usize` the target's 64 bits; booleans,
unit returns, initialized scalar
and reference locals, branches, direct calls within the selected file,
references to integers, and plain structs with integer or reference fields,
enum fields of any integer width or `bool`, and `Option` of any of them, field
access, local reborrowing of reference-backed places, and borrows of integer,
`bool`, enum and type-parameter locals ([Option values](#option-values)).
Arithmetic supports addition, subtraction, multiplication, division and
remainder at every width; negation at the signed widths; bitwise operations at
every width but `i8` and `i16`; shifts at every width; comparisons;
and boolean operations. Signed division and remainder truncate toward zero, as
in C. Each operation that could overflow owes Rust's panic check: an explicit
range check, labeled `Rust add panic check`, at the 8- and 16-bit widths, whose
arithmetic is computed in `int`, and at the unsigned 32- and 64-bit widths, and
the kernel's signed-overflow check at `i32`, `i64` and `isize`. Division and
remainder owe a nonzero divisor, and at the signed widths not `MIN / -1` or
`MIN % -1`: the kernel's check at `i32`, `i64` and `isize`, and `Rust div
panic check` or `Rust rem panic check` at `i8` and `i16`, where `MIN / -1`
fits `int`. Negation `-x` lowers as `0 - x` and owes the subtraction's check.
A shift owes `Rust shl panic check` or `Rust shr panic check`, that its count
is below the operand's width (a negative count is out of range too). A signed
left shift wraps, as Rust's does: the bits are shifted as an unsigned word and
reinterpreted at the operand's width. A signed right shift is arithmetic. An
exact claim such as `result == (x << n)` proves at `i32`, and `result == (x >>
n)` at `i32` and `i64`; at `i8`, `i16` and a 64-bit left shift the
reinterpreted result is not yet related to the spec's shift.
At `u8` and `u16`, remainder uses the same signed 32-bit promotion as its
contract expression; both operands fit that range and remain nonnegative.
A precondition such as `x % 2u8 == 0u8` therefore proves the corresponding
branch or `assert!` guard without an explicit proof. The nonzero-divisor
obligation still applies
([`design/charon-trial/narrow-remainder`](https://github.com/clicklang/click/blob/master/design/charon-trial/narrow-remainder/widths.click)).
For `i8` and `i16`, the nonzero divisor and narrow overflow exclusion
also establish that the promoted result fits the original type. Contracts
can use the normal Rust domain for either sign of the operands
([`design/charon-trial/signed-arithmetic`](https://github.com/clicklang/click/blob/master/design/charon-trial/signed-arithmetic/signed.click)).
A core `From` between
integers converts when every source value is a target value. Integer `as`
casts preserve Rust truncation and bit interpretation
([`design/charon-trial/integer-widths`](https://github.com/clicklang/click/blob/master/design/charon-trial/integer-widths/widths.click)).
A struct owned whole, `owns *account`, is held at its fields' widths, so
a 64-bit field reads as one value, as `deposit` there does. Record
size, alignment, and field offsets come from rustc for the selected target;
Rust's default field order is not assumed.

Single-file units use Rust 2024; crate units select
2021 or 2024. The rest of the fixed profile is compiler commit
`923c95cdf5ba65cea505aa2ea829f578e1506ed8`, target
`x86_64-unknown-linux-gnu`, overflow checks enabled, debug assertions enabled, panic abort, and MIR optimization level zero.
A release build normally disables debug assertions, so code that reads
`cfg!(debug_assertions)`, or a `debug_assert!` whose condition has an effect,
can behave differently there than in the proof. Click must
prove that arithmetic overflow does not occur. Compiler acceptance alone does
not prove a functional claim or panic freedom.

Unsigned arithmetic has Rust's checked semantics: addition, subtraction, and
multiplication require overflow freedom, and division/remainder require a
nonzero divisor. A shift count must be nonnegative and less than the left
operand's width (8, 16, 32, or 64); shifting away high bits is allowed. Casts to `u8` and `u16`
retain the low eight and sixteen bits, respectively. Checks follow operand evaluation order and respect
`&&`/`||` short circuiting. Compound assignments use the same operations.
These obligations are checked during execution; C unsigned wrapping alone
cannot establish Rust panic freedom.

[`examples/rust-unsigned/arithmetic.rs`](https://github.com/clicklang/click/blob/master/examples/rust-unsigned/arithmetic.rs)
is a synthetic scalar regression covering byte accumulation, multiplication,
modular reduction, shifts, packing, truncation, and unsigned comparison. Its
[sidecar](https://github.com/clicklang/click/blob/master/examples/rust-unsigned/arithmetic.click)
uses ordinary Click contracts and tactics. Expansion uses ordinary Integer laws and explicit normalization for widened
word bounds.
The [unchanged Adler2 computation](https://github.com/clicklang/click/blob/master/design/adler32/project/adler2/README.md)
is verified separately against the common checksum specification for every
slice length from canonical initial states. The unchanged `write_slice` and
`adler32_slice` wrappers compose checked bodies for every length, preserve
input bytes, and prove field and packed checksum correctness. A locked client
also proves that two actual updates equal the full-input checksum for every
valid split. The unchanged `from_checksum`
constructor is checked for every `u32` checksum. A separate
[resumed client](https://github.com/clicklang/click/blob/master/design/adler32/project/adler2/resumed.click)
restores the checksum of a checked prefix, updates with the suffix, and proves
the full-input checksum and byte preservation for every length and valid
split. Arbitrary saved words need not satisfy the canonical-seed preconditions
for an update.

```console
cargo run --bin click -- capture examples/rust-unsigned/arithmetic.click
cargo run --bin click -- verify examples/rust-unsigned/arithmetic.click
```

## Panics

A Rust panic is an obligation: Click proves no call reaches it. A block that
can only reach a call of `core::panicking`, the target of `assert!`,
`assert_eq!`, `assert_ne!`, `panic!`, `unreachable!`, `todo!` and
`unimplemented!`, is one obligation
named by the panic's message, ``Rust panic `assertion failed: x > 3` ``; the
statements that build the message, `format_args!` included, are not modeled,
because a block shown unreachable has no effect. A branch whose one side
panics is the assertion of the other side's condition, so after
`assert!(x > 3)` the fact `x > 3` holds, and a refusal names the condition as
its goal, ``could not show `x > 3u32` ``. A message with formatted arguments is
named `formatted message`. `o.unwrap()` and `o.expect("...")` on an `Option`
call `Option::unwrap<T>` and `Option::expect<T>`, whose contract
requires `o != Option<T>::None` and ensures `o == Option<T>::Some(result)`;
`expect`'s message is not passed. `Result`'s `unwrap` and `expect` are
described under [Result values](#result-values). `assert_eq!(a, b)` asserts `a == b` and
`assert_ne!(a, b)` asserts `a != b` of scalar operands, named ``Rust panic
`assertion left == right failed` `` or `left != right` whatever their own
message; the pair of borrows the macro compares through, `(&a, &b)`, reads
the operands themselves. An operand read through a reference that the other
operand reassigns, `assert_eq!(*p, { p = &y; 2 })`, is refused at import
([`design/charon-trial/panics`](https://github.com/clicklang/click/blob/master/design/charon-trial/panics/panics.click)).

## Byte slices and indexing

Shared `&[u8]` and mutable `&mut [u8]` parameters, local copies and reborrows,
builtin `.len()`, indexed reads and writes, and direct slice calls are supported.
A slice reference is one value, its data pointer and its length, as Rust
passes it. A shared slice has a shared data pointer and a mutable slice has a
mutable one. Proofs use `bytes.len()`
for a slice parameter or local named `bytes`. After a local is reassigned,
`at(point, bytes.len())` reads the length it held at the selected point.
On the pinned target, `usize` is a 64-bit unsigned value, including lengths,
index literals, comparisons, casts, returns, and general scalar arithmetic.
Addition, subtraction, and multiplication require checked overflow freedom at
the full 64-bit width; division/remainder require a nonzero divisor. Bitwise
operations, checked shifts, and scalar compound assignments are supported.
Casts to `u32`/`i32` retain the low 32 bits, casts to `u8` retain the low eight
bits, and `i32 as usize` sign-extends before interpreting the bits as unsigned.
See [`examples/rust-usize`](https://github.com/clicklang/click/tree/master/examples/rust-usize)
for contracts over arithmetic, casts, computed indices, and length increments.

Every index checks `index < length` at the full target width before address
formation. Shared reads require `views`; writes require `owns`. Local slice
copies and calls preserve both pointer and length. The compiler checks borrow
legality; Click checks memory authority and the indexed values.

The [byte-slice example](https://github.com/clicklang/click/blob/master/examples/rust-slices/bytes.click)
uses variable-length contracts with existing memory ranges, as `read` and
`write` in "Signatures in Rust syntax" do. A range bounded by a `usize` has 64-bit bounds, so the contract states no
limit on the length. `.len()` alone needs no byte resource. A function returns a slice as one
value, its data pointer and length. Range subscripts, indexed compound assignment, and
other slice element types remain unsupported. Supported shared and mutable
slice splitting is described below. Numeric contract casts are `x as i32`, `x as u32`,
`x as i64`, `x as u64` and the other scalar types, and like Rust `as` they
convert modulo 2^N. Use signed 64-bit widening to state full-width u32
addition guards, for example `(x as i64 + y as i64) <= 4294967295i64`.

## String slices

A `&str` parameter is a shared slice of the UTF-8 bytes it refers to: one
string slice value of type `Str`, its data pointer and its length in bytes.
A pure function's `&str` parameter takes it as that value. A sidecar
writes its type `&str` and reads its length as `s.len()`; the type grants
the same authority a `&[u8]` does. A reborrow `&*s` and a call passing a
`&str` on are supported. `s.len()` and `s.is_empty()` call `str::len` and
`str::is_empty`, one-line contracts in `library/rust/str.interface.click`
([Rust string slice methods](library/index.md#rust-string-slice-methods)),
reported as assumptions:

<!-- verified-example: tests/fixtures/rust-verification/str-views/strs.click -->
```click
verifying "strs.rs";

// A `&str` is a shared slice of its UTF-8 bytes: a contract reads its
// length in bytes as `s.len()`, as the code does. The library states
// `str::len` and `str::is_empty` over that length.
fn str_views::byte_len(s: &str) -> usize {
    ensures result == s.len();
}

fn str_views::blank(s: &str) -> bool {
    ensures result == (s.len() == 0u64);
}

// A call passes the string slice on, and the callee's contract gives its
// length.
fn str_views::longer(a: &str, b: &str) -> bool {
    ensures result == (a.len() > b.len());
}

// `is_empty` decides the branch, so each case gives its own result.
fn str_views::width(s: &str) -> usize {
    ensures s.len() == 0u64 implies result == 1u64;
    ensures s.len() != 0u64 implies result == s.len();
}
```

A `&str` in a value position, a pure function's parameter or result or a
theorem binder, is one string slice value of the type `Str`
([`click::rust::str`](library/index.md#clickruststr)): the same data pointer
and byte length as a byte slice, at its own type. Its methods are `str`'s:
`s.len()`, `s.as_ptr()` and `s.as_bytes()`, the same bytes as a `&[u8]`, all
read in place with no `unfold`. `click::rust::str::from_utf8_unchecked(v)`
makes a string slice of a byte slice `v`. A string slice is no byte slice:
`s[i]`, `s[a..b]`, a `&[T]` parameter and `s == bytes` refuse it, naming its
type. Failures print a string slice in these spellings.

A function may return a `&str`, as one string slice, and its contract reads
`result.len()` and `result.as_ptr()`. In imported Rust code, `s.as_bytes()`
calls `str::as_bytes`, whose one-line contract gives the same data pointer
and length as a `&[u8]`, reported as an assumption. The code reads the
result with the byte slice's methods, so its length is the string's and an
index into it is checked against that length:

<!-- verified-example: tests/fixtures/rust-verification/str-bytes/bytes.click -->
```click
verifying "bytes.rs";

// `s.as_bytes()` calls the library's `str::as_bytes`, whose contract gives
// the string's bytes as a byte slice: the same data pointer and length.
fn str_bytes::byte_count(s: &str) -> usize {
    ensures result == s.len();
}

// The byte view has the string's length, so its first byte is in bounds
// whenever the string is not empty, and it is the string's first byte.
fn str_bytes::first_byte(s: &str) -> u8 {
    requires 0u64 < s.len();
    views *s;
    ensures result == click::rust::str::as_bytes(s)[0];
}
```

A method may be called on the result in place, `s.as_bytes().len()` or
`whole(bytes).len()` for a crate `fn` returning `&[u8]`; a failure spells
that unnamed value as the call's result,
`at(statement(0).region(6).exit, statement(0).call(str::as_bytes, 0).result).len()`
(`tests/fixtures/rust-verification/call-slice-methods`). An
index into a bound local that may be out of bounds is refused with its
condition over the local, `0u64 < bytes.len()`. A
byte read through the result is the string's byte, so
`ensures result == click::rust::str::as_bytes(s)[0];` is proved. A
contract spells the byte view of a `fn`'s `&str` parameter that way: the
parameter's methods there are `s.len()` and `s.as_ptr()`. `&mut str`,
`String` and the other `str` methods are refused with
their names.

### UTF-8 validity and character boundaries

A supported Rust core `str` call gives the caller
`click::utf8::valid(s.as_ptr(), s.len())` for each input string `s`.
This is a reported Rust core assumption. The pure specification cast
`click::rust::str::from_utf8_unchecked` alone gives no validity fact.

Rust's `s.is_ascii()` tests [`utf8::ascii`](library/index.md#utf8ascii)
over the same bytes. An empty string passes this test.

Rust's `s.parse::<u32>()` returns `Result<u32, ParseIntError>`. It accepts
an optional ASCII `+` followed by one or more ASCII decimal digits, including
leading zeros. Empty input, a lone sign, whitespace, minus signs, non-digits
and overflow give `Err`. The contract leaves the error kind unspecified.
[`str::valid_u32(s)`](library/index.md#strvalid_u32) describes success and
[`str::u32_value(s)`](library/index.md#stru32_value) gives the mathematical
value on success. The importer checks the core `FromStr` implementation
for `u32`. Other parse targets are unsupported.

Rust's `s.trim_ascii()` returns a borrowed substring with all leading and
trailing [ASCII whitespace](library/index.md#bytesascii_whitespace) removed.
For example, `"  café au lait\t"` becomes `"café au lait"`. Vertical tabs
and nonbreaking spaces remain. The result satisfies
[`str::trimmed_ascii(s, result)`](library/index.md#strtrimmed_ascii)
and is valid UTF-8. All-whitespace input yields an empty slice, with
no particular offset promised. See `mdtests/ascii_trim.md` for the proof
of UTF-8 validity over the retained input range. A wrapper can forward
`str::trimmed_ascii(s, result)` directly. The implicit proof may miss
`utf8::valid(result.as_ptr(), result.len())` after the return storage write.

Rust's `s.is_char_boundary(index)` returns the shared
[`utf8::boundary`](library/index.md#utf8boundary) predicate at that byte
offset. For `"é"`, byte 1 is inside the character, byte 2 is the end
and byte 3 is out of range. Only byte 2 of those three returns true.
See `tests/fixtures/rust-verification/str-boundary/checks.click` for
the symbolic contract and all three literal examples.

For `p: &str`, Rust's `s.starts_with(p)` and `s.ends_with(p)` compare the
exact UTF-8 bytes at the start and end of `s`, respectively. See
[`str::starts_with`](library/index.md#strstarts_with) and
[`str::ends_with`](library/index.md#strends_with). The empty pattern matches
every input. Character and closure patterns are unsupported.

For the same `p: &str`, `s.strip_prefix(p)` returns an [`Option<&str>`](#option-values).
A mismatch gives `Option<&str>::None`. A match gives `Some` of the original
slice from byte `p.len()` to its end. An empty prefix therefore leaves the
slice unchanged. The [interface](library/index.md#rust-string-slice-methods)
uses `str::starts_with` to distinguish these cases.

### String splitting and indexing

In Rust source, `s.split_at(mid)` returns a pair of borrowed strings.
Click checks `utf8::boundary(s.as_ptr(), s.len(), mid)`, which includes
the upper bound. A successful `s.is_char_boundary(mid)` check supplies
this fact. A length check alone permits a cut inside a character.

String indices are byte offsets. The Rust importer supports `&s[i..j]`,
`&s[i..]`, `&s[..j]`, `&s[..]`, `&s[i..=j]` and `&s[..=j]` through
the [Rust core contracts](library/index.md#rust-string-slice-methods).
An inclusive end must be less than the length. The boundary check then
uses the following byte offset. Two explicit ends must be ordered after
this conversion. For example, `&"é"[..=1]` covers both bytes and
`&"é"[..=0]` would panic. Click refuses a `RangeInclusive` that may
have been advanced as an iterator because its bounds after exhaustion
are unspecified.

A byte scan can safely split on an ASCII delimiter even in multilingual
text. Given valid UTF-8, an in-bounds index and a byte below 128 at that
index, [`utf8::ascii_boundaries`](library/index.md#utf8ascii_boundaries)
proves both the index and its successor are character boundaries.
The [borrowed header example](https://github.com/clicklang/click/tree/master/tests/fixtures/rust-header)
uses this fact to prove that `"café:茶:🍵"` splits at the first colon and
that the same rule holds for any input.

The sidecar can specify a returned string by its data pointer and length
or by retyping the corresponding byte subslice. See
`tests/fixtures/rust-verification/str-ranges/ranges.click`.

### String equality

Rust source `a == b` and `a != b` on two shared `&str` values call the
standard `PartialEq` implementation. Click imports the corresponding
`str::eq` or `str::ne` contract. The specification predicate
`click::rust::str::equal(a, b)` compares the lengths and every byte,
including embedded zeros. It performs no Unicode normalization.
A proof of inequality can instantiate byte equality at a differing index,
as `eq::nul` does in the fixture below.

In a Click proof, `a == b` still means the same data pointer and byte
length. Two separate buffers can contain equal text. See
`tests/fixtures/rust-verification/str-equality/eq.click`.

### String literals

A Rust string literal gives a shared `&str` backed by exactly its UTF-8
bytes in read-only storage. The compiler decodes escapes and raw strings.
An embedded NUL is an ordinary byte. There is no extra terminator, and
the empty string has length zero and no readable byte. Occurrences can
share storage. Counts are bytes, so `"hé\0!"` has length five.

<!-- verified-example: tests/fixtures/rust-verification/str-literals/literals.click -->
```click
verifying "literals.rs";

fn literals::text() -> &str {
    ensures result.len() == 5u64;
    ensures click::rust::str::as_bytes(result)[3] == 0u8;
    ensures click::rust::str::as_bytes(result)[4] == 33u8;
}

fn literals::empty() -> &str {
    ensures result.len() == 0u64;
}

fn literals::size() -> usize {
    ensures result == 5u64;
}

fn literals::byte() -> u8 {
    ensures result == 169u8;
}
```

## Shared slice splitting

`split_at` on a shared slice of integers, `bytes.split_at(mid)` of a
`&[u8]` or `words.split_at(mid)` of a `&[u32]`, calls the library's
`slice::split_at<T>` at the element type, `slice::split_at<u8>` or
`slice::split_at<u32>`
([library reference](library/index.md#slicesplit_att)), whose
contract requires `mid <= s.len()` and returns the pair of subslices as one
tuple value, `(&[T], &[T])` ([tuples](#tuples)):

```text
fn slice::split_at<T>(s: &[T], mid: usize) -> (&[T], &[T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}
```

The importer checks the resolved core slice method and its signature, and
the call's result is the tuple local the source names or a temporary.
Local destructuring, `let (left, right) = bytes.split_at(mid)`, reads the
two components of that result; a retained pair, `let pair =
bytes.split_at(mid)`, copies and reassigns whole, and `pair.0` and
`pair.1` are its halves wherever they are read: `pair.0.len()` and
`pair.1[0]` read the component, though rustc copies it into an unnamed
temporary to dereference it. A function may return the pair,
`-> (&[u8], &[u8])`, and its contract states it as the library's does. The
call is reported among the caller's assumptions as `Rust core:
slice::split_at<u8>`, and an unproved midpoint is refused as the call's
precondition.

The left half has the receiver's data pointer and length `mid`; the right
starts at `bytes.as_ptr() + mid` and has length `bytes.len() - mid`, at the
full 64-bit `usize` width. A shared slice owns nothing, so no bytes are
copied and no authority is lent: a read through either half uses the
receiver's `views`, and the compiler rejects writes through either shared
result. Splitting at zero or at the length is valid, including an empty
input; reading an empty result still fails its index check.
Every integer element width a slice parameter takes splits the same way
([`widths.click`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/widths.click)).
For `str::split_at`, see [string splitting](#string-splitting-and-indexing).
Splitting a slice of non-integers is refused.
`split_at_mut` is [below](#mutable-slice-splitting). A tuple
parameter holding slices is accepted at the boundary, but a body cannot yet
read a slice component of a tuple whose value it does not know, as `p.0` of
such a parameter.

The [split fixture](https://github.com/clicklang/click/tree/master/examples/rust-split-at)
proves both result lengths and reads through each slice for variable split
points. Its regressions cover endpoints, full-width lengths and invalid split
indices, missing read authority, false values, and expanded proofs.

## Mutable slice splitting

`split_at_mut` on a mutable slice of integers, `bytes.split_at_mut(mid)` of a
`&mut [u8]` or `values.split_at_mut(mid)` of a `&mut [i64]`, calls the
library's `slice::split_at_mut<T>` at the element type
([library reference](library/index.md#slicesplit_at_mutt)), whose contract
is the shared split's on mutable slices:

```text
fn slice::split_at_mut<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}
```

It names no resource. A Rust reference is the address of the place it
borrows, and rustc has checked the borrows, so the halves own nothing of
their own: the caller's `owns *bytes` covers a write through either one,
`left[i]` writing `bytes[i]` and `right[j]` writing `bytes[mid + j]`, and
passing a half to a callee whose contract `owns *x` lends that sub-range of
what the caller holds. The call is reported as `Rust core:
slice::split_at_mut<u8>`, and an unproved midpoint is refused as its
precondition. Destructuring, `let (left, right) = bytes.split_at_mut(mid)`,
binds two `&mut [u8]` locals, and a function may return the pair,
`-> (&mut [u8], &mut [u8])`, with the library's `ensures`.

Direct writes through both halves verify without a proof, and so does
lending each half to a callee: after a call that writes through the right
half, a byte of the left half keeps its value with no written proof
([`lend_halves`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/mutable.click)).
The implicit closer proves the call's written range, `bytes[mid..]`,
separate from the byte and preserves it across the call, as for a C call
lent `p + mid`.
A retained pair, `let pair = bytes.split_at_mut(mid)`, reads and writes
through its halves the same way: `pair.0.len()`, `pair.1[0]` and
`pair.1[0] = 7`, which writes `bytes[mid]` under the caller's `owns *bytes`
([`retained.click`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/retained.click)).
A `&mut [i64]` splits, is written through and lends its halves the same way
([`widths.click`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/widths.click)).
A split of a slice of other than integers is refused.

## Fixed arrays, copies, and checked indexing

Shared `&[T; N]` and mutable `&mut [T; N]` parameters support `u8`, `u32`,
and `i32` elements with concrete, compiler-evaluated lengths. A fixed-array
reference lowers to a typed pointer without a separate length parameter:
`&[u32; 3]` becomes `const uint32*`. The length remains in the prepared
execution and every indexed read, write, or element borrow checks
`index < N` at the full 64-bit `usize` width before forming an address.
Typed pointer arithmetic preserves element widths; word indices do not become
byte offsets. Array storage must fit the current signed-word memory model
(`N * sizeof(T) <= INT32_MAX`).

Compiler storage starts for local scalar arrays create checked fresh backing at
that point, including inside symbolic iterator loops. Plain record storage
starts also restore backing for array-field state copies. The loop contract
need not list compiler-created local arrays as input resources. Re-entry checks
live borrows and replaces the previous object's identity; initialization and
complete source/destination copy authority remain required.

Builtin `.len()`, local reference aliases and reborrows, and direct fixed-array
reference calls are supported. `.len()` requires no memory authority, including
for zero-length arrays. Reading any element of a zero-length array cannot pass
the checked panic obligation. Reads require `views` or `owns`, and writes
require `owns`; Rust reference types do not supply these resources implicitly.
The compiler checks conflicting borrows, while Click rejects false functional
claims and contracts that fail to establish bounds or memory authority.

The synthetic [fixed-array example](https://github.com/clicklang/click/blob/master/examples/rust-arrays/arrays.click)
covers all three element types, a checked element reborrow, a direct helper
call, parent reuse, and preservation of an untouched word. Its helper owns
only the indexed word, allowing the caller to retain the remaining storage.

```console
scripts/build-charon.sh --install-toolchain
cargo run --bin click -- capture examples/rust-arrays/arrays.click
cargo run --bin click -- verify examples/rust-arrays/arrays.click
cargo run --bin click -- audit examples/rust-arrays/arrays.click
```

Initialized local arrays support literals (`[3u32, 5]`), repeats (`[value; 4]`),
and whole-array copies (`let copied = original`, `words = replacement`,
`*target = *source`). Each local has independent automatic storage. Constructor
operands are evaluated in source order before writing the destination; a repeat
operand is evaluated once, even when its length is zero. Copies capture all
source elements before writing and require read authority over the entire
source and write authority over the entire destination. Local arrays can be
borrowed, indexed, and passed to fixed-array reference parameters.

The synthetic [array-values example](https://github.com/clicklang/click/blob/master/examples/rust-array-values/arrays.click)
checks independent copies, replacing an array from its own elements, copies
through references, empty arrays, and constructor calls with observable effects.

Fixed byte arrays coerce to `&[u8]` and `&mut [u8]` in local initialization,
slice reassignment, and direct calls. The slice points at the original array
and carries its fixed length as 64-bit metadata; coercion allocates no storage
and grants no memory authority. Mutable sources can also coerce to shared
slices. Zero-length arrays support length-only calls without memory authority.
The compiler checks borrow validity, and Click still checks slice bounds and
the callee's `views`/`owns` requirements. See the synthetic
[array-to-slice example](https://github.com/clicklang/click/blob/master/examples/rust-array-slices/arrays.click).

A shared or mutable slice of any integer element, `&[i64]` or `&mut [u16]`,
is a pointer and a length, as a byte slice is: indexed reads and writes owe
`Rust slice index panic check`, `xs.len()` is the length, a slice passes to a
callee whole, a guard may read either kind's length, and a shared slice
iterates by the remaining count `for &x in xs` keeps
([`design/charon-trial/scalar-slices`](https://github.com/clicklang/click/blob/master/design/charon-trial/scalar-slices/slices.click)).
Slices of records or of slices, by-value array parameters or returns, and
nested arrays remain unsupported. Supported flat records can contain owned array fields,
including in crate-unit record returns described above. Imported
assignment-operator bodies support indexed `u32` updates, as checked by the
[assignment-operator fixture](https://github.com/clicklang/click/blob/master/design/charon-trial/assignment-operators/operators.rs).
The builtin length operation also supports non-byte fixed arrays by
recovering their fixed length; this does not enable general library
methods.

Single-file units exclude modules and imports; crate units support
the locked module closure described above. Macros, semantic attributes,
dependencies beyond the path and registry subsets, unsafe code, heap allocation beyond
[boxes](#boxes), nested aggregate parameters,
reference returns other than slices, and other integer widths are outside this slice. Trait
dispatch and type parameters are limited to the forms described under
[callable bounds](#function-pointers-and-named-contracts) and
[trait method interfaces](#trait-method-interfaces); const generics
remain unsupported. Unsupported syntax
fails during extraction or direct lowering. This is not general Cargo-project
support.

## While loops and invariants

`while` loops, including nested and labeled loops, use the shared checked
loop rules. Sidecars can declare `invariant`, memory/resource clauses, and numeric
`decreases` measures. Entry and preservation are separate obligations;
arithmetic and indexing in the body retain Rust's panic-freedom checks.
A decreasing measure proves termination through the existing loop checker.
Charon locals with unique source names use those names in sidecars. A
compiler temporary that holds part of a source expression is put back into
that expression, and a call nested in an expression, as in
`or_zero(ok_if(x, true))`, is a call step whose result a proof names by its
call, `call(result_values::ok_if, 0).result`
(`charon_a_nested_call_result_is_named_by_its_call`). A proof names a
point by the statements as written, `statement(i)`, `S.statement(j)`,
`S.call(f, j)` and the rest, as a C proof does; Click reads them from the
source with `syn` (`src/languages/rust/source_statements.rs`). In
`call(f, j)`, `f` is written as a diagnostic prints it: a crate function's
path, an inherent method's path through its type, `call(calls::Acc::set, 0)`
(`a_call_selector_names_an_inherent_method_by_its_path`), or a library
function's path with its type arguments,
`call(Box::drop<box_fields::Cell>, 1)`, `call(str::as_bytes, 0)` or
`call(Option::unwrap<u32>, 0)`; a turbofish, `Box::drop::<box_fields::Cell>`,
names the same instance. `Box::drop` without its type arguments selects none
of the function's calls; the refusal lists the instances it does call,
`Box::drop<box_fields::Cell>`, as a selector writes them
(`charon_a_library_call_is_selected_as_a_diagnostic_prints_it`). A source name
bound more than once, as `word` in two `Some(word)` arms, `x` in two `match`
arms, or a shadowing `let`, is one declaration per binding, as in C: each
starts where rustc starts its storage and ends where rustc ends it, so a
proof's `word` names the live one. Inside `let x = x + 1;` the new `x` has the
name from its storage start, before its value is written, as a C declarator's
scope starts before its initializer. `f.statement(3).local(word)` names the
`word` that statement declares, and `f.local(i)` names a declaration by its
position among the function's locals; diagnostics write a repeated name in
that canonical form, `"lib.rs"::f.local(5)`
(`charon_repeated_source_names_are_distinct_declarations`). The importer
can retain an unnamed operand as an expression value, including some
arithmetic operands and enum call results. When the importer still lowers
an unnamed MIR local as a binding, its compiler identity can change when
the artifact is refreshed.

A materialized array or struct literal, such as the array in `read(&[x, 7])`,
can be named as `f.compound_literal(i)`. The index counts written array
and struct literals in the function from zero, including repeat expressions
such as `[x; 2]`. For example, read the array's first element as
`f.compound_literal(0)[0]` or a struct's field as `f.compound_literal(0).value`.
A constructor materialized for an enum's `Drop` method also has a
literal selector. Additional enum constructors follow the array and
struct literals in source order. For `drop(Cleanup::Value(x))` in the
[enum destructor example](https://github.com/clicklang/click/blob/master/design/charon-trial/enum-drop/slot.click)
use `enum_drop::constructed.compound_literal(0)` at call entry.
Use a program point where the object's storage is live. A recorded point can
still name the object that was live there.

Conditions currently support scalar comparisons, boolean combinations,
negation, casts, and builtin `.len()`. Calls, indexing, and arithmetic in a
condition require repeated preparation of checked operands and are rejected.
`loop`, `break` (with or without a value) and `continue` are supported.
A loop whose body breaks lowers to `while (1)` whose test also exits by
`break`, so each exit runs its own path, including its storage ends, to the
code after the loop
([`design/charon-trial/loop-control`](https://github.com/clicklang/click/blob/master/design/charon-trial/loop-control/control.click)).
Every exit of a loop reaches one join through straight blocks, or returns.
A `return` from a loop body, from any depth, runs straight to the function's
exit as a C `return` does, so the loop's invariants are not owed on that path
and the contract is checked there. A labeled `break 'outer` or `continue
'outer` from an inner loop leaves each loop it crosses: the inner loop exits
and the enclosing loop takes the corresponding `break` or `continue` path.
Click keeps the routing state private. In a written `maintain`, a body branch that returns is a proof-level `if` whose
returning arm steps to
`function.exit`
([`design/charon-trial/early-exits`](https://github.com/clicklang/click/blob/master/design/charon-trial/early-exits/exits.click)).
General iterators remain unsupported; the slice, array, range and `enumerate`
`for` forms described below are supported.

[`examples/rust-loops/loops.rs`](https://github.com/clicklang/click/blob/master/examples/rust-loops/loops.rs)
and its [sidecar](https://github.com/clicklang/click/blob/master/examples/rust-loops/loops.click)
verify a scalar counter, checked accumulation, and a byte-slice walk with a
full-width `usize` counter. The walk uses `invariant i <= bytes.len()` and
`decreases bytes.len() - i`; slice access requires `views` authority.
Full-width range endpoints retain the target’s `usize` width; contracts using
signed indices must separately justify their conversions. The accumulator contract fixes the added value
to one. These are synthetic loop regressions, not a checksum-library proof.
Verification, profiling, auditing, and proof expansion use the shared engine.

```console
cargo run --bin click -- capture examples/rust-loops/loops.click
cargo run --bin click -- verify examples/rust-loops/loops.click
```

The [byte-sum example](https://github.com/clicklang/click/blob/master/examples/rust-byte-sum/sum.click)
proves a functional loop over arbitrary input bytes. For slices of length
`0..=1000`, its unchanged Rust source returns the exact mathematical sum of
the input at function entry. A prefix fold
and the bound `0 <= total and total <= 255 * i` establish the result and
safety of every intermediate addition. It covers empty input and supports
profiling, audit, and expanded-proof reverification.

A loop's clauses read its pass count as `iterations`, and a Rust local of
that name as `program::iterations`: `program::name` names a program binding a
Click name shadows, in Rust as in C
([`design/charon-trial/program-bindings`](https://github.com/clicklang/click/blob/master/design/charon-trial/program-bindings/bindings.click)).

## Slice iterator loops

`for &byte in bytes`, `for byte in bytes`, and either pattern over
`bytes.iter()` support an immutable binding of type `&[u8]`.
The pinned compiler resolves `IntoIterator::into_iter` and `Iterator::next`;
the exporter checks their identities and the compiler's `Option` match before
lowering the loop. The `.iter()` method must resolve to the standard core
inherent slice method. Copied patterns read each yielded byte into a `u8`
binding; reference patterns bind a shared `&u8` address whose dereferences
require view authority. Shared-reference qualifiers survive local declarations.
The original Rust source stays unchanged.

The adapter retains Charon's native control flow, iterator calls, and `Option`
branches. An iterator is held as the slice it still covers, the slice
`iter.as_slice()` returns: one slice value, with its data pointer and its
length. `core`'s `slice::Iter`
holds the same slice as a start and an end pointer. Each successful
`next()` yields the element at `iter.as_slice().as_ptr()`, binds the loop variable to
its shared address, and moves the slice on by one element before entering
the Rust body; no `Option` or compiler temporary holds it, as for a range. A
`match` on `next()` whose `Some(_)` arm binds nothing only moves the slice
on. An exhausted iterator exits without a read, including for an empty
slice.

A proof reads a loop's iterator as `iter` inside that loop's clauses and
phases, and as `loop(i).iter` anywhere, through Rust's own methods:
`iter.len()` is the length left, and `iter.as_slice()` the remaining
elements, a slice that reads as a slice parameter does: `iter.as_slice()[k]`,
`iter.as_slice().len()` (which is `iter.len()`) and its data pointer
`iter.as_slice().as_ptr()`. Pointer comparisons and arithmetic are written on
`iter.as_slice().as_ptr()`, as on a slice parameter's `bytes.as_ptr()`; a
slice compared with a pointer, `iter.as_slice() == bytes.as_ptr()`, is a type
error naming `.as_ptr()`. The importer records which iterator each loop
advances, so the iterator needs no name of its own; diagnostics print its
state the same way. Where the iterator stands is an invariant the proof
states:

```text
loop {
    decreases iter.len();
    views bytes[0..bytes.len()];
    invariant iter.len() <= bytes.len();
    invariant iter.as_slice().as_ptr() == bytes.as_ptr() + (bytes.len() - iter.len());
    ...
}
```

Moving the slice on from `bytes.as_ptr() + k` to `bytes.as_ptr() + k + 1` owes the offset's
bound in the forms the step reads, `to_integer(k) + 1 <=
to_integer(bytes.len())` and `to_integer(k + 1u64) <= to_integer(bytes.len())`,
and the invariant is carried by regrouping `(bytes.as_ptr() + k) + 1u64` as
`bytes.as_ptr() + (k + 1u64)` from `to_integer(k) + 1 <= 18446744073709551615`
([full-width pointer association](tactics/index.md#simplification-with-selected-premises)).
A `maintain` script splits on `0u64 < iter.len()` with a proof `if`; the
empty arm steps to the exit
([`examples/rust-iterators/sum.click`](https://github.com/clicklang/click/blob/master/examples/rust-iterators/sum.click)).

There is no generated processed-count or index variable. Sidecars choose their
own properties of iterator state. The sum examples derive a processed prefix
as original length minus remaining length; the remaining length also proves
termination. This length is the iterator's remaining slice metadata,
represented as full-width `uint64` for the locked 64-bit target. Signed
prefix-index observations require a checked range and conversion in the
sidecar. Reads require view authority and body arithmetic retains its panic
checks. Immutable slice bindings keep the original pointer and length stable;
mutable bindings and slices are rejected.

[`examples/rust-iterators/sum.rs`](https://github.com/clicklang/click/blob/master/examples/rust-iterators/sum.rs)
and its sidecar prove the same exact byte sum as the `while` example for arbitrary
bytes and lengths `0..=1000`. Verification, profiling, audit, and expanded-proof
verification have regressions. The
[reference iterator fixture](https://github.com/clicklang/click/blob/master/examples/rust-iter-references/sum.rs)
proves the same sum using `for byte in bytes.iter()` and `*byte`. Missing views
and attempts to write through yielded shared references are rejected.
Shared iteration over fixed `i32`, `u8`, and `u32` arrays is also supported,
including borrowed arrays, local arrays, explicit `.iter()` calls, stored
`Iter` locals, and moves of the remaining iterator. See the locked
[array iteration example](https://github.com/clicklang/click/tree/master/design/charon-trial/array-iteration).
The compiler retires an iterator's source when it is moved; repeated
exhaustion yields no element.

`for (i, x) in xs.iter().enumerate()` over a slice of any integer width is
`core`'s `Enumerate { iter, count }`: the slice iterator above and `count`,
how many elements it has yielded, which a proof reads as `iter.count`
(`iter.len()`, `iter.as_slice()` and `iter.as_slice().as_ptr()` read the slice iterator). The exporter
checks that `enumerate` is the core `Iterator::enumerate` default method and
that `next` is the core `impl<I: Iterator> Iterator for Enumerate<I>`. Each
iteration yields index `iter.count` and the element at `iter.as_slice().as_ptr()`,
then counts it and moves the slice on; a reference pattern `(i, x)` binds
the element's address and a copied pattern `(i, &x)` reads it. A pattern
that keeps the pair, `for entry in ...`, binds the tuple `(i, &x)`
([tuples](#tuples)), read as `entry.0` and `*entry.1`.
[`design/charon-trial/enumerate`](https://github.com/clicklang/click/blob/master/design/charon-trial/enumerate/enumerate.click)
proves the last index a loop yields with `iter.count == xs.len() - iter.len()`
and `iter.as_slice().as_ptr() == xs.as_ptr() + iter.count`.
`.iter_mut()` and by-value array iteration remain outside this subset; a
crate's own iterator is [below](#crate-iterators).

## Range loops

`for i in a..b` over an integer `a..b` of any admitted width holds the range
as its two bounds, of its element type. A proof reads them through the
range's own public fields, `iter.start` and `iter.end`, inside the loop, and
`loop(i).iter.start` anywhere; `iter.len()` is `iter.end - iter.start`. In
nested loops `iter` is the inner loop's iterator inside it, and the outer
one is `loop(i).iter` there. A range stored in a local first,
`let r = a..b; for i in r`, is the same. The exporter checks that
`into_iter` and `next` are the core
`impl<I: Iterator> IntoIterator for I` and `impl<A: Step> Iterator for
Range<A>`. `next` yields `Some(iter.start)` and advances `iter.start` while
`iter.start < iter.end`, else `None`; the advance owes the addition's check,
which the guard decides. The loop's variable is bound where `next` yields:
`i = iter.start`, then the advance. The `Option` is never built, and no
compiler temporary holds it.

Invariants are written over the bounds: `decreases iter.end - iter.start`
ranks the loop, and after it the exit guard gives `iter.start >= iter.end`.
[`design/charon-trial/ranges`](https://github.com/clicklang/click/blob/master/design/charon-trial/ranges/ranges.click)
verifies counts over `u32`, `i32` `a..b` and `i64` ranges, the last byte a
loop over `0..bytes.len()` reads, and nested ranges.

For an inclusive range `a..=b`, proofs use `iter.is_empty()` to tell
whether there is another item, and `iter.start()` and `iter.end()` to
read the bounds while the range is nonempty. A reversed range starts
empty. A nonempty range becomes empty after yielding its endpoint, even
when that endpoint is the largest value of the integer type.

The counting proofs in
[`design/charon-trial/inclusive-ranges`](https://github.com/clicklang/click/blob/master/design/charon-trial/inclusive-ranges/inclusive.click)
rank the loop by the original length minus the number counted. While the
range is nonempty, its start is the next value to count. Once it is
empty, the count equals the original length. This also covers
`0u8..=255`, whose count is 256. `.rev()`, `.step_by()` and other range
adapters remain later work.

## Primitive unsigned conversions

Calls such as `u32::from(byte)` and `<u32 as From<u16>>::from(half)` support
compiler-resolved core `From` conversions between modeled unsigned scalar
types (`u8`, `u16`, `u32`, `usize`) when the source width is no greater than
the destination width. The Charon adapter validates the selected core
implementation, signature, and concrete types before constructing Click's
`IntegerFrom` operation;
lowering preserves the value and evaluates its argument once in source order.
These pinned standard-library primitive conversions are interpreted builtins;
their library bodies are not imported. Matching a method's name alone does
not authorize a conversion. User conversion implementations, `.into()`, bool
conversions, and general trait dispatch remain unsupported. The same adapter
rule applies inside supported owned-record functions.

`u16` has checked arithmetic, scalar references, and compiler-layout record
fields with two-byte storage. It does not extend the supported fixed-array
element or slice types. The
[integer-conversion fixture](https://github.com/clicklang/click/tree/master/examples/rust-integer-conversions)
checks shared reads, exclusive updates, preserved neighboring fields, and a
fixed checksum-style accumulator boundary case. It does not verify arbitrary
checksum updates or import adler2.

## Exact chunk iterators and remainder

The core shared byte-slice `chunks_exact(size)` method supports stored local
iterators, `for chunk in chunks`, `for chunk in &mut chunks`, and direct or
nested `for chunk in bytes.chunks_exact(size)` loops. The exporter checks the
resolved core slice method, the concrete `ChunksExact<u8>` type, and the
compiler's standard iterator/Option desugaring. `chunks.remainder()` checks
the resolved core inherent method and retains a `ChunkRemainder` expression.
The receiver is a shared byte-slice local; parameters or returns of iterator
type, adapters, and explicit `next()` calls are unsupported. Mutable chunk
iterators and chunks of non-byte slices remain unsupported.

An iterator is held as its own fields, the ones `core::slice::ChunksExact`
declares: `v`, the chunks still to come, `rem`, the elements they leave
over, and `chunk_size`. A slice field is its data and its length. The
importer runs `core`'s own code over them:

- `bytes.chunks_exact(size)` panics on a zero size (the `Rust chunks_exact
  panic check`), then sets `chunk_size = size`, `v` to the first
  `bytes.len() - bytes.len() % size` bytes, and `rem` to the rest;
- `next()` yields `None` while `v.len() < chunk_size`; otherwise it yields
  `v`'s first `chunk_size` bytes and moves `v` on by `chunk_size`;
- `remainder()` returns `rem`.

Construction evaluates the size once. Input lengths and chunk sizes keep the
locked target's `usize` width. The compiler enforces moves and borrows.
Neither `next()` nor `remainder()` copies bytes or creates write authority:
reads through chunks, aliases, calls, and tails need the original input's
views, and so does moving `v` on, whose result must stay inside the input.
No trusted chunk contract is involved.

In a loop's clauses and phases a proof reads the iterator the loop advances
through its fields: the slices `iter.v` and `iter.rem`, each one wide value
whose data pointer is `iter.v.as_ptr()` and count `iter.v.len()` (an index
`iter.v[i]` reads through the data pointer), and `iter.chunk_size`; and
`iter.len()` is `iter.v.len() / iter.chunk_size`, Rust's
`ExactSizeIterator::len`. A pointer comparison writes `iter.v.as_ptr()`: a
slice compared with a thin pointer is a type error. `loop(i).iter` names them outside the loop.
Inside a loop, `iter` is the loop's iterator even where the function has a
local of that name. A pass's `next()` splits on `iter.chunk_size <=
iter.v.len()`, so a `maintain` script splits the same way with a proof `if`;
the other arm takes the exit with three `step()`s. A chunk is still `chunk`
and `chunk_len`, and the remainder `tail` and `tail_len`.

Where the iterator stands is an invariant over `v`:

```text
loop {
    decreases iter.v.len();
    views bytes[0..bytes.len()];
    invariant iter.chunk_size == 4u64;
    invariant iter.v.len() <= bytes.len() - bytes.len() % 4u64;
    invariant iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len());
    ...
}
```

A pass moves `v` from `bytes.as_ptr() + k` to `bytes.as_ptr() + k + 4`. The proof states the
offset's bounds in the forms the step owes, `to_integer(k) + 4 <=
to_integer(bytes.len())` and `to_integer(k + 4u64) <= to_integer(bytes.len())`,
and regroups `(bytes.as_ptr() + k) + 4u64` as `bytes.as_ptr() + (k + 4u64)` from
`to_integer(k) + 4 <= 18446744073709551615`
([full-width pointer association](tactics/index.md#simplification-with-selected-premises),
[proof](https://github.com/clicklang/click/blob/master/examples/rust-chunks-exact/chunks.click)).
A read through the chunk, `chunk[3]`, is a read of `bytes` at `k + 3`.

## Crate iterators

A `for` loop over a value of a crate struct with its own `impl Iterator`
calls that `next` each pass, as written. The struct is the loop's
iterator, so a proof reads its fields as `iter.<field>` inside the loop and
`loop(i).iter.<field>` anywhere. `next` is an ordinary crate function under
its own contract, declared in the sidecar's `impl Iterator for S` block and
proved from its body. The exporter checks that `into_iter` is the core
`impl<I: Iterator> IntoIterator for I`, which moves the struct into the
loop's iterator, and that `next` is the crate's local, non-generic
`Iterator::next` for that struct.

The `Option` that `next` returns is no local. The loop tests the call's
result for `Some` without ending it, and the `Some` arm's payload read binds
the loop variable and ends it. A pass is decided by `next`'s contract. When
the contract's cases are stated over the iterator's fields, a `maintain`
script splits on the same fields with a proof `if` and states the case's
premise in the contract's own form before the call:

```text
fn count(n: u32) -> u32 {
    ensures result == n;
} by {
    step_until(loop(0).entry);
    loop {
        decreases iter.n;
        invariant to_integer(passes) + to_integer(iter.n) == to_integer(n);
        maintain by {
            if 0u32 < iter.n {
                let iteration = loop(0).head;
                have iter.n != 0u32;
                have passes <= 4294967294u32;
                step_until(loop.back_edge);
                have to_integer(iter.n) == to_integer(at(iteration, iter.n)) - 1;
            } else {
                have iter.n == 0u32;
                step(); step(); step();
                have passes == n by { close(); }
            }
        }
    }
    step_until(function.exit);
    close();
}
```

The `else` arm ends the loop when `next` returns `None`. A loop exit keeps
only the facts each exit proves, so that arm states `passes == n` before
it leaves; the invariant alone does not reach the code after the loop.
[`design/charon-trial/user-iterator`](https://github.com/clicklang/click/blob/master/design/charon-trial/user-iterator/countdown.click)
proves the count of a countdown's passes and the last value it yields.
Generic iterators, iterator adapters over a crate iterator and a `next`
reached through a trait object remain outside this subset.

## Moves and drops

[`examples/rust-move-drop/guard.rs`](https://github.com/clicklang/click/blob/master/examples/rust-move-drop/guard.rs)
constructs a guard, moves it, changes borrowed storage, and returns through two
paths. Its checked `Drop` contract restores the original storage value. The
caller proves the result was captured before cleanup and that the storage was
restored on both paths.

A function returns its value directly when nothing runs between computing it
and returning. When a drop runs in between, the value is held in a local named
`result`, which a proof reads before the exit as any local
([magic variables](magic-variables.md#result)).

Local non-Copy structs support whole-value construction and moves, scope and
early-return cleanup, conditional initialization/moves, and explicit
`std::mem::drop`. Structs can have lifetime parameters and a local `Drop`
implementation. The compiler selects drop order and drop flags through its
ULLBC control flow; Click does not reconstruct cleanup
from source scopes. Destructor bodies require verified sidecar contracts.

The imported MIR is drop-elaborated, so rustc has already decided which
values are live at each move, read and drop. A move copies the struct's fields
into its destination and a drop runs its destructor; Click adds no live flags
of its own, so no generated name appears in a proof's state or a step's
frontier. The compiler places each drop on the paths where its value is
still live, as in a branch that moves a guard and one that keeps it.
Struct storage uses
existing checked stack allocation and typed field loads/stores. Moving a reference field carries the same borrowed address; it
does not create allocation or deallocation authority.

Borrowing fields of local owned structs is supported. In
[`examples/rust-field-borrow/guard.rs`](https://github.com/clicklang/click/blob/master/examples/rust-field-borrow/guard.rs),
a child guard borrows its parent's saved field. Its destructor writes 42 to
that field, and the parent's destructor subsequently writes 42 to the caller.
Existing `owns` contracts suffice: the checked call planner consumes the
returned field owner and the retained storage fragments to supply the next
call. Each actual supplier is consumed once; views and gaps cannot supply
ownership. Regressions also cover parent mutation after explicit child drop,
disjoint mutable field borrows, false final-value claims, and compiler rejection
of conflicting parent access and use after move. The example passes verification,
profiling, audit, expansion, and re-verification without new Click syntax.

rustc establishes source borrow legality. These checks do not yet extract a
complete Rust borrow protocol or infer ownership contracts from Rust types.

The adapter supports moving a reference field out of a plain local struct.
It still excludes general partial moves with cleanup, nested owned fields,
nested aggregate arguments or returns, unstructured control flow, heap owners
other than [`Box<T>`](#boxes) and [`Vec<T>`](#vec-values), and panic
unwinding. Arithmetic, owned values, and loops use the
same native body representation; there is no whole-function coverage switch.

```console
cargo run --bin click -- capture examples/rust-move-drop/guard.click
cargo run --bin click -- verify examples/rust-move-drop/guard.click
cargo run --bin click -- capture examples/rust-field-borrow/guard.click
cargo run --bin click -- verify examples/rust-field-borrow/guard.click
```

## Boxes

A `Box<R>` of a crate struct `R` is the address of an allocation it owns:
its contents, `*b`, are an `R`, and `b.field` reads and writes through it.
`Box::new` and the box's drop are calls of the library's
[`Box<T>` contracts](library/index.md#boxt), instantiated at `R`:
`Box::new` states `allocates(result, sizeof(T)); produces *result;` and
`ensures *result == x;`, and `Box::drop` consumes `allocation(b, sizeof(T))`
and `uninitialized(*b)`.

Every box owns an allocation of `sizeof(T)` bytes, which may be 0. For a
zero-sized type Rust calls no allocator and returns a dangling, aligned,
non-null pointer; Click models that as a zero-byte allocation, which holds no
block and whose free frees nothing, and `*b` is the empty range. So a box is
handled the same way at every type, an abstract `T` included, with no case
on its size. A type's own size, `sizeof(T)` or a symbolic layout's, is an
allocation size up to `isize::MAX`. A zero-byte allocation's address may be
another's, as Rust's dangling boxes share theirs: a new allocation whose size
is not known to be positive holds bytes disjoint from every other block, but
a comparison of its address with another pointer is decided only by the
facts.

A box of a type parameter has a type resource too, `Box<T>(b)`, the
library's `type Box<T>` at `T`; at a concrete instance `Box<u32>(b)` is the
box resource it always was. A call at a concrete type, a scalar or a crate
struct such as `boxed::<Marker>(m)`, reads the generic contract at that type.
[`design/charon-trial/generic-boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-boxes/boxes.click)
verifies `fn boxed<T: Copy>(x: T) -> Box<T>` and `fn unboxed<T: Copy>(b:
Box<T>) -> T` once, with no written proof, `unboxed(boxed(x)) == x` at `u32`,
and the same round trip at the zero-sized `Marker`. It refuses a generic claim
that `sizeof(T) > 0`, and a free of a box the callee does not own.

What a value owns is its type's resource applied to it, `T(v)`, and a box
owns its value's: `type Box<T>` holds `owns T(*self);`, and `Box::new(x)`
consumes `T(x)` and produces `T(*result)`. For a scalar, a `Copy` type
parameter, or a crate struct, `T(v)` is nothing and is not written. An
instance of a generic crate struct with no box field owns what its fields'
values own: `Wrap<T>(w)` for `struct Wrap<T> { value: T, count: u32 }` is
`T(w.value)`, written out as that, and at `Wrap<u32>` it is nothing. A
generic struct that holds a box, a list's node, has no derived type resource
yet and states its own. For a box, `Box<u32>(v)`. For an
unbounded type parameter it is an opaque resource named by the parameter,
`T(x)`, which only contracts move: a by-value parameter `x: T` consumes
`T(x)` from its caller, and a result `-> T` produces `T(result)`, with no
clause written.

Each function or `impl` declares its own type parameters. The methods of
`impl<T: Copy> Wrap<T>` inherit its bound. In the same sidecar,
`duplicate<T: Copy>` writes `x` to an output cell and returns `x`, while
`discard<T>` consumes `T(x)`. The two functions can appear in either order.
The compiler's bounds determine what a value owns, even when the sidecar
omits `Copy`, as in [generic-option-loans](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-option-loans/loans.click).
A sidecar cannot add `Copy` to an unbounded parameter. When `through_box<T: Copy>` calls
`boxed<T>`, the result owns the allocation and cell. The same generic
`boxed` body also transfers the payload's resources at owning types.

A caller's type parameters keep their bounds inside arguments to an
[imported contract](../concepts/library-interfaces.md#checking-a-local-function-incrementally).
In [owned-options](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-options/slot.click),
`pass<T>` calls `forward<U>(slot: Option<U>)` with `U = Box<T>`.
Moving `forward` to an interface leaves the transfer of
`Option<Box<T>>` unchanged. Declare only `U` on `forward`. Its
`ensures result == slot;` lets `pass` prove the same equality.

[`design/charon-trial/owned-generics`](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-generics/owned.click)
verifies `fn boxed<T>(x: T) -> Box<T>` and `fn unboxed<T>(b: Box<T>) -> T`
for an unbounded `T`, the box holding `T(x)` and `unboxed` returning `*b` with
what it owns, and `unboxed(boxed(x)) == x` at `u32`. It refuses a contract
that also keeps `T(x)` for the caller, and an `unboxed` that does not consume
the box it frees. A box of a box, `Box<Box<u32>>`, is a `uint32**`, and
`Box::new` of one moves the inner box's resource into the outer box. A generic
call at a box type argument, `boxed(Box::new(x))` at `T = Box<u32>`, consumes
the argument's `Box<u32>(x)` and produces the result's in place of `T(x)` and
`T(result)`.

Dropping a value drops what it owns. The drop of a value of a type
parameter is the abstract drop, a call of the library's `mem::drop<T>`,
which consumes `T(x)`. At an instance it is that type's drop glue, with
any [additional value requirements](#generic-destructor-effects). The drop
of a generic struct with no `Drop` of its own, whose field holds a value of a
type parameter, is the same call at the struct's type, `mem::drop<Wrap<T>>`,
a step at the drop that consumes `Wrap<T>(w)`. A by-value `w: Wrap<T>` and a
result `-> Wrap<T>` move it with no clause written, and a generic call at a
box type argument moves the box's: the fixture's `wrap_nested` moves a box
into a `Wrap<Box<u32>>` and frees it by dropping that. A box's drop is
Rust's: the drop of the value in it, the same drop a local of its type has,
then `Box::drop`, which frees the box. A value of a type parameter is dropped
by `mem::drop<T>(*b)`, a struct with a `Drop` of its own or with drop glue by
that destructor, and a box in the box by the same rule again, each a step at
the drop. The fixture's `discard_nested` frees both boxes of a
`Box<Box<u32>>` through `discard_box`'s `mem::drop<T>`, and `drop_nested`
frees them as `Box::drop<u32>(*b)` and then `Box::drop<Box<u32>>(b)`, over
the boxes' allocations and cells, unfolded from the `Box<Box<u32>>(b)` the
generic `boxed` returns. A box of a generic struct holds the library's
`Box<T>` clauses at the struct, so `Box<Wrap<T>>(b)` holds `T((*b).value)`:
the fixture's `discard_boxed_wrap<T>` drops its box by `mem::drop<Wrap<T>>`
of the struct and `Box::drop`, and `boxed_wrap_nested` frees both boxes of a
`Box<Wrap<Box<u32>>>`. A generic `discard_box<T>(b: Box<T>)` consuming
`Box<T>(b)` cannot also hand `T(*b)` back. A sidecar type resource whose box
holds a name that is not a crate struct, a Rust scalar, a box, a generic
struct instance, or a type parameter some function of the sidecar declares, such as `Box<Integer>(b)`,
is a type error.

Click `==` is equality of values, never executed. A value of a type whose
`type` declaration says `owns *self` is its direct part, a box's address, and
the value of the cell it owns through itself, read in that value's own
state: a parameter's at entry, `result`'s where it is read, `old(e)`'s and
`at(p, e)`'s at that point. So on two values of one such type `a == b` is
`a == b` on the direct parts and `*a == *b` on the cells: for `b: Box<u32>`
and `-> Box<u32>`, `result == b` says `result`'s address is `b`'s and
`*result == old(*b)`, and on `Box<Box<u32>>` the comparison goes one cell
deeper. The type is the one the signature declares for a parameter or
`result`, and `*e`'s is the cell's type its declaration gives,
`owns T(*self)`; no rule names `Box`. A comparison of the direct parts alone
casts one side to a raw pointer, `(result as *mut u32) == b`, or
`old(b as *mut T) == result` for a value read at entry, and raised facts
print that way; the cast keeps the address, so it lowers to exactly that
comparison, and a generic contract's `*mut T` reads `*mut Box<u32>` at
`T = Box<u32>`. A raised conjunction of the direct parts' comparison and the
cells' equality prints as the `a == b` it lowers like.
A reference, a raw pointer, a field and a call result declare no such type,
and `==` on them compares what they are. Nor does an enum value or a payload
bound in a `match`: `==` on an `Option<Box<u32>>` compares the variant and the
box's address, not the number in the box, so to say the contents are kept,
write `*b` in the `Option::Some(b)` arm. `Box::new`'s `*result == x` at
`T = Box<u32>` therefore keeps the inner `u32`: the fixture's `wrap`, `boxed`
at `Box<u32>`, proves `*result == b`, and `unwrap_nested` proves
`result == old(*b)`, the inner box with its value. A generic function's
proof at an abstract `T` never opens `T(x)`, so its `*result == x` holds at
every instance.

A function contract may also state clauses under a condition, `if c {
produces ...; allocates(result, n); consumes ...; }`. A condition that
compares numbers alone, or compares with 0 the size of a symbolic layout with
a field of known nonzero bytes, is decided where the contract is read. Any
other condition is a guard: a call whose facts decide it selects the clauses,
and one whose facts leave it open is split on it; `allocates` makes the result
a new block only where its guard holds. A verified function's own guarded
`consumes` is not held at its entry.

`Box::new(r)` moves the record `r` into a new allocation and returns its
address; `Box::new(R { a, b })` builds the record in a local first.
`allocates` makes the box a block no earlier pointer reaches, as `malloc`'s
result is ([Fresh allocations](language/c.md#fresh-allocations)), so a
field the proof knows keeps its value across the caller's later stores.
Allocation failure aborts the process, so `Box::new` returns only a non-null
box. Click assumes the program's global allocator is correct, for `Vec` as for
`Box`: a `#[global_allocator]`, in the crate or in a dependency, is neither
checked nor reported. The compiler places the drop: a box of a struct with drop glue or a
`Drop` of its own calls that destructor on the contents first, then
`Box::drop`, which needs only the box's storage, initialized or not, and
frees it; the fixture's `latched` drops a boxed `Latch` through `Latch`'s
`Drop::drop`. An `Option<Box<R>>` drops through
`Box::drop` when it is `Some`. A struct with fields of an abstract type `T`
has a symbolic layout, and `Box::new` and `Box::drop` are instantiated at it
as at any struct.
[`design/charon-trial/boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/boxes/boxed.rs)
verifies

```rust
pub struct Cell { value: u32, }
pub fn boxed(x: u32) -> u32 {
    let mut b = Box::new(Cell { value: x });
    b.value = b.value + 1;
    b.value
}
```

against `requires x < 100; ensures result == x + 1;` by running the body
and closing the goal.

A box of a scalar, `Box<u32>` or `Box<u64>`, is the address of its value,
a `uint32*` or `uint64*`. `Box::new(x)` copies `x`, a constant or a local,
into a new allocation through the library's `Box::new<u32>`, `*b` reads and
writes it, and its drop frees it through `Box::drop<u32>`. A sidecar names
its type resource as for a box of a struct, `Box<u64>(b)`, the library's
`type Box<T>` at `u64`, and prints it back that way.
[`design/charon-trial/scalar-boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/scalar-boxes/scalar.click)
verifies making, reading and writing one, passing and returning a
`Box<u64>` by value, matching on an `Option<Box<u32>>`, and lending one: a
reference to a box of a scalar, `&mut Box<u32>`, is a `uint32**`, whose `*b`
is the box's address and `**b` the value, `owns **b;`.

A box of a zero-sized type, a crate struct with no fields, owns a zero-byte
allocation, as above: `Box::new` returns a non-null, aligned pointer, `*b` is
the empty range `b[0..0]`, and its drop frees no block. A zero-sized local
holds the empty range too, so copying one moves no byte.
[`design/charon-trial/zero-sized-boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/zero-sized-boxes/marker.click)
verifies making, dropping and passing a `Box<Marker>` of `struct Marker;`,
and refuses a claim that the box is null or owns a one-byte allocation.

An `Option<Box<R>>` is an instance of the library's `Option<T>` datatype.
A sidecar compares it with `Option<Box<R>>::None` or binds the box in an
`Option::Some(b)` arm. A drop of `Some(b)` drops the contents and frees the
box. A drop of `None` has no payload to drop. Safe Rust exposes the variant
and its fields, so proofs need no assumption about the null-pointer niche.
[`design/charon-trial/option-boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/option-boxes/options.rs)
verifies `maybe`, which boxes a `Cell` only when asked and matches on the
option, and `dropped`, whose possibly-`Some` option is dropped at scope end.
A call returning an option of a box that the caller tests and moves out of,
`match made(x, make) { Some(b) => .., None => .. }` or `let b = made(x, make)?;`,
reads its result as the call step's, `call(option_boxes::made, 0).result`; no
local holds it (`read_made` and `tried` there).

`o.take()` calls the library's [`Option::take<T>`](library/index.md#optiontaket)
contract through a mutable reference. The importer checks the identity and
signature of the method. For both scalars and boxes the result equals the
old value of the slot and the slot now holds `None`. Only the slot is in
the method's write footprint. If the old value held a box, its type
resource now belongs with the result.
[`design/charon-trial/option-take`](https://github.com/clicklang/click/blob/master/design/charon-trial/option-take/take.click)
verifies `taken`, which takes a boxed `Cell` and finds the option `None`
after, `taken_twice`, whose second `take` finds `None`, `scalar_taken`, and
`take_param(o: &mut Option<u32>) -> Option<u32>` with `ensures result ==
old(*o);` and `ensures *o == Option<u32>::None;`.

A crate struct may hold a box or an option of one in a field.
In [`design/charon-trial/box-fields`](https://github.com/clicklang/click/blob/master/design/charon-trial/box-fields/holder.click)
`owns self.slot;` grants the field and the type resource of its contents.
`Holder::read` returns the old box's `value` or `0u32` for `None` and
leaves `None` in the slot. `Holder::put` stores a new `Some` and frees
the old box if present. A proof matches on `self.slot`, unfolds its option
resource in either arm, and unfolds the box resource in the `Some` arm.
Removing the field permission is refused at the first read.

### Type resources

The resource of a value describes the ownership transferred with that
value. The library declares [`Box<T>`](library/index.md#boxt) with
`type Box<T>`. It owns the allocation of `sizeof(T)` bytes, the cell
`*self` and the type resource `T(*self)`. For a scalar the last part is
empty. For an unbounded type parameter it is a separate abstract resource.
Only library declarations can define `type` resources.

The library can seal an entire owner with `abstract;`, as in
[`Vec<T>`](#vec-values). A function can transfer this owner or borrow
a view. A caller cannot create it by folding facts about the value.

An imported enum derives its resource from the fields of the active
variant. `Option<Box<T>>(slot)` owns `Box<T>(b)` when `slot` is `Some(b)`.
It owns nothing inside `None`. The slot's storage is separate from both.
Each variant can own zero, one or several resources. For example,
`Result<Box<T>, Box<E>>(input)` owns `Box<T>(b)` in the `Ok(b)` arm
and `Box<E>(e)` in the `Err(e)` arm. Even when `T` and `E` are the same
type, exactly one box moves with the result.

A function can pass the folded resource on without inspecting the value.
To use its contents, establish the constructor, usually with `match input`,
then write `unfold(Result<Box<T>, Box<E>>(input));` in the arm. Only that
arm's fields are available. A nested enum remains folded until its own
constructor is known. A `fold` consumes the selected payload, and Rust's
drop visits just those fields. Explicit `owns`, `consumes` and `produces`
use the same resources as the implicit transfers. The
[owning variant proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-variants/slot.click)
cover moving a payload to another variant, passing a folded result
through a vector, and dropping a crate enum that holds either a
`Vec<Option<Box<T>>>` or a `Box<E>`.

A wrapper that calls `slot.take()` needs only two value postconditions.
Click derives the storage and payload permissions from the mutable
reference and the result type.

<!-- verified-example: tests/fixtures/rust-verification/owned_option_take.click -->
```click
verifying "slot.rs";

fn owned_options::take<T>(slot: &mut Option<Box<T>>) -> Option<Box<T>> {
    ensures result == old(*slot);
    ensures *slot == Option<Box<T>>::None;
}
```

Writing `owns *slot;` explicitly takes over the parameter's permissions.
This clause alone grants only the slot's storage. The contract must also
consume the old option's resource to transfer the payload to the caller.

[`owned-options/slot.click`](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-options/slot.click)
verifies the transfer for arbitrary `T`. In `take` the clause `owns *slot;`
keeps the storage, `consumes Option<Box<T>>(*slot);` takes ownership of the
old contents and `produces Option<Box<T>>(result);` returns it. In the
`Some` arm, separation from the call's footprint preserves `*ptr`.
`round_trip` takes twice, checks that the second take finds `None`, then
unboxes the first result and returns the original `T` with its resource.
`nested` instantiates the proof at `Box<u32>`, `marker_trip` at a zero-sized
type and `owner_trip` at `Wrap<Box<u32>>`. Whole-record equality includes
the cell owned by the box field, so the caller can read the original
`u32` before dropping the wrapper. `discard` handles both variants on
scope exit. The implicit proof of `dispose` splits on the temporary that
Rust moves into `drop(slot)` and opens both resources in the `Some` arm.
`drop_result` uses the same derivation at `Result<Box<T>, u32>`, and
`extract_ok` returns an abstract `T` from `Result<T, u32>`.

`box_some` and `unbox_some` move a payload between `Option<T>` and
`Option<Box<T>>`. Both preserve `None`. In the `Some` arm of `box_some`,
the proof uses the result of `Box::new<T>` as the witness for a box
containing the original value. In the other direction, `unbox_some`
specifies the returned value with `old(*p)` because the allocation has
been freed by the time the function returns.

Both `pass` and `scalar` call `forward<U>(Option<U>)`. At `U = Box<T>` its
argument transfers the box when present. At `U = u32` the argument and
result transfer no resource. `extract` uses `unwrap` with a proof that
the option is full. `or_default` uses `unwrap_or`, which takes both
arguments and drops the fallback if the option is full. Both calls
consume the option and return the selected box with its resource.
For `direct<T>`, which returns `*Some(Box::new(value)).unwrap()`, the
proof names each call result with `let { result: name } = step();`. It
instantiates the library postcondition at the original pointer to prove
that the selected box still holds `value`.

A field permission such as `owns self.slot;` consumes the entry value's
resource and produces the exit value's. A record whose compiler-generated
drop glue uses an explicit recursive invariant states that resource by name.

A struct may hold a box of its own type, `Node { value: u32, next:
Option<Box<Node>> }`. Dropping a box runs the struct's drop glue before
freeing the allocation. For a `Some(b)` link the glue drops the next node
recursively. At `None` it stops. The glue has no source function, so the sidecar states its
contract in an `impl Destruct for R` block, with a `fn drop_glue(&mut self)`
whose contract consumes the resources its box fields own and whose proof
frees them; a recursive glue ranks its recursion by the resource it consumes.
[`design/charon-trial/recursive-drop`](https://github.com/clicklang/click/blob/master/design/charon-trial/recursive-drop/list.click)
verifies `impl Destruct for recursive_drop::Node`'s `drop_glue` with `owns
self.value; owns self.next; consumes rest: nodes(self.next); decreases rest;`,
proved by matching on `rest.chain` and unfolding `rest`. The resource
`nodes(link)` has a `List<u32>` field for the public sequence and a chain
that records each `Some(p)` witness. A nonempty link owns the allocation,
the node and `nodes(p.next)`. With it, a stack's
`push`, which takes the head and assigns `Some(Box::new(Node { value, next
}))`, and `clear`, which assigns `None` and so frees every node, verify.

A field that is a crate enum is dropped like an `Option` field. If a variant
stores a box inline, even through several enums, the struct has drop glue.
The glue consumes the enum's resource, which the proof folds before the drop.
This example uses `struct W { e: E }` with `enum E { A(u32), B(Box<u32>) }`.

```text
impl Destruct for m::W {
    fn drop_glue(&mut self) { owns *self; consumes m::E(self.e); }
}
fn m::f(v: Box<u32>) { consumes Box<u32>(v); } by {
    fold(m::E(m::E::B(v)));
    step_until(function.exit);
    close();
}
```

For a struct without a user method or other cleanup at its address, a
variant holding a vector or a type parameter selects `mem::drop<m::W>`,
which needs the same fold. This includes an `Option<T>` field. A vector
of boxes is still a vector here. Its consuming contract covers the elements.

A struct holding a box may be owned by value. Its drop calls its glue, and the
glue's contract takes the resource the caller holds over the struct's box
fields: the call binds the one instance of that resource the caller owns, so
the compiler-placed drop needs no proof step. The caller comes to hold it as
any resource, from a contract: `Stack::new() -> Stack` states `produces after:
nodes(result.head);`, a resource over the returned struct's field, and in the
fixture's `pushed`, `let mut s = Stack::new(); s.push(x); x` verifies by
running its body, `push` taking and returning the list and the drop of `s` freeing
it. A drop whose caller holds no such resource is refused at the glue call.

`?` reads an option of a box as it does one of a scalar, and moving a field
out of a box, `self.head = node.next`, leaves the box to be freed without its
glue: the compiler calls `<Box<R> as Drop>::drop(&mut node)`, which the
exporter checks is the library's own and lowers to the free alone. The
fixture's `pop`, `let node = self.head.take()?; self.head = node.next;
Some(node.value)`, verifies `ensures result == first(old(before.values));`
and `ensures after.values == rest(old(before.values));`, splitting on the
list and refolding the tail, and `round_trip`, `let mut stack = Stack::new();
stack.push(x); stack.pop()`, verifies `ensures result ==
Option<u32>::Some(x);` by running its body and one unfold of `first`.

A box, or an option of one, also moves into a function and out of one by
value, with its allocation and its struct. A sidecar writes the type as Rust
does, `Box<boxed::Cell>` or `Option<Box<boxed::Cell>>`. Taking a box by
value consumes what it owns. Returning a box produces that ownership
for the caller. A function that returns a box it made states `allocates`
only when every box it returns is new; one that may return a box it was
given states `produces allocation`.
In the fixture, `make(x) -> Box<Cell>` states `produces allocation(result,
sizeof(boxed::Cell)); produces *result; ensures aligned(result, 4); ensures
result.value == x;`, `read(b: Box<Cell>) -> u32` consumes them, and
`through(x)`, `read(make(x))`, verifies `ensures result == x;` by running
its body and closing the goal. The fixture also shows a custom `cell_box(link)`
resource that exposes an `Option<u32>` model. Its `Some(v)` arm records a
pointer `p` with `link == Option<Box<boxed::Cell>>::Some(p)` and owns
the cell and its allocation. Its `None` arm states that `link` is `None`.
`maybe` folds it on each side of its `if`, `value_or` unfolds it on each side of its
`match`, and `maybe_through` verifies `value_or(maybe(x, make), 0)` by cases
on `make`. A `read` that keeps what it consumed (`owns` for `consumes`) and a
`make` that does not produce its allocation are refused.

A reference to a box, `&Box<R>` or `&mut Box<R>`, points at the box's
address, as a C `struct R**` does. In a sidecar `*b` is that address, the
place `views *b` names, and `b.value` reads the field of the struct the box
holds, as Rust's auto-dereference does. A caller lends its own box with
`&b` or `&mut b`.
[`design/charon-trial/borrowed-boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/borrowed-boxes/borrowed.click)
verifies a `read` through `&Box<Cell>`, a `bump` through `&mut Box<Cell>`
that owns `b.value`, and an `owner` that lends its box to both.

A reference `&mut Option<Box<R>>` points to an enum slot. Replacing its
contents drops the old value. The same fixture's `clear` explicitly
consumes `Option<Box<borrowed_boxes::Cell>>(*o)` and leaves `None`.
`set` gets its input and output permissions from the mutable reference.
`cleared` folds the box and the surrounding option before lending `&mut o`.

### Record destructors

Scope exit, explicit `drop(x)` and the destruction of a boxed record use
the same operation. A record with its own `Drop` method and only trivial
fields needs just the method contract. This includes fields of a parameter
bounded by `Copy`. When fields also need cleanup, give both the user method
and the compiler's `Destruct::drop_glue` a contract. Callers
establish the glue's requirements once. The glue proof applies the method
contract, then discharges the obligations for the fields left on return.

In the [record proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/record-drop/records.click),
`Batch<T>` holds an enum with a `Vec<Option<Cleanup<T>>>` variant.
The method requires `self.state == 0u32` and preserves `self.contents`.
The glue consumes the payload resource and requires its readiness.
`call(record_drop::Batch<T>::drop, 0)` selects the method inside the glue,
including when the `Drop` implementation calls its parameter `U`.

An enum field with a user destructor delegates to its checked consuming
`Destruct::drop_glue(self)`. In `Queue<T>` the head is a `Cleanup<T>`
and the tail can contain a vector of optional cleanups. The two field
resources and their readiness suffice for the whole queue. If either
guard is missing, `mem::drop<Queue<T>>` cannot discharge its precondition.

`Drain::drop` assigns `None` to an `Option<Box<u32>>` field and consumes
the old option. Its postcondition lets the glue prove that the field
no longer holds a box. The same glue runs before `Box::drop` frees the
storage of a `Box<Drain>`. In `Pair<T>`, the method writes through the
box in the second field. The glue retains the record while dropping the
first field with `Cleanup<T>`'s consuming contract, then frees the box.

### Consuming a record through a generic operation

Use `fn drop_glue(self)` when the record's storage and the resources
its fields own suffice to destroy it. Keep the Rust method's ordinary
`fn drop(&mut self)` contract. The consuming signature supplies
`owns *self` for the initialized place and consumes the record's type
resource. State the value requirements on its fields. Click checks the
compiler's entire glue body under those permissions, including the call
to the method and cleanup of the fields it leaves behind.

In the [owned record proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-drop/records.click),
`Drain` needs only the option it owns. Its `impl Destruct` declares
`fn drop_glue(self) {}` with no extra preconditions. The proof steps through
`call(owned_drop::Drain::drop, 0)` and uses the method's postcondition
`self.slot == Option<Box<u32>>::None` to finish cleanup. This lets
`discard<T>` consume either a `Drain` or a `Vec<Option<Drain>>` with only
the corresponding type resource. In `finish`, `discard(pass(d))` moves
the returned record straight into the next call. Neither operation
requires `Copy`.

In `choose`, two such vectors pass through a conditional swap. The
`swap<T>` contract consumes the owners in the two input slots and
produces them in the output slots. For example, `consumes T(*left)`
names the value before the call and `produces T(*left)` names the
value after it. This lets `choose` discard the unselected vector and
return the selected one with its resources intact.

`Ticket` owns nothing and still requires `self.state == 0u32`.
In `optional_ticket`, a `Some` arm applies `Destruct::ready` directly to
the bound ticket. The `None` arm has no requirement.
`Batch<T>` requires both that guard and
`Destruct::ready<Vec<T>>(self.contents)`. For `Vec<Option<Batch<T>>>`
these conditions apply to each live `Some` payload. Use the whole
option's readiness predicate to keep quantifiers outside Boolean match
arms. In `batches`, a quantified precondition applies the record predicate
to the value returned by `click::rust::vec::get`. In `boxed_batches` the same
conditions read each record through its box. Moving a batch
through `pass<T>` or exchanging vectors with `swap<T>` requires no
readiness proof. See [generic destructor effects](#generic-destructor-effects).

Use `fn drop_glue(&mut self)` to state an explicit memory contract when
the operation depends on the record's address or needs another permission,
such as access through a borrowed pointer. A move can change the address.
The pure readiness predicate cannot supply a memory permission.

## Option values

A Rust `Option<T>` is a value of the library's
[`spec enum Option<T>`](library/index.md#clickoption) at `T`. Its payload
can be a supported scalar, `&str`, a function's type parameter, a
[box](#type-resources), an imported enum or a [vector](#vec-values).
In particular, popping a `Vec<Option<Box<T>>>` yields
`Option<Option<Box<T>>>`. Popping a `Vec<Vec<T>>` yields `Option<Vec<T>>`.
Click imports the option like a [crate enum](#enums-and-match). `Some(x)`
and `None` construct it, and `match`, `if let` and `matches!` on it step and
split as on any enum. A sidecar writes the type as Rust does, `Option<u32>`,
and a parameter or `result` of that type is an `Option` value: compare it with
a constructor, or `match` on it.
[`design/charon-trial/option-values`](https://github.com/clicklang/click/blob/master/design/charon-trial/option-values/options.click)
verifies `some_if`, whose contract is `ensures make implies result ==
Option<u32>::Some(x);` and `ensures make == false implies result ==
Option<u32>::None;`, and `or_zero`, whose contract is `ensures result ==
(match o { Option::Some(v) => v, Option::None => 0u32 });`, each by running
its body and closing the goal, and a caller, `round(x) = or_zero(some_if(x,
true))`, whose `ensures result == x` follows from the two contracts by
`close()`. A fact
the caller learns that matches on a value it already knows is a constructor,
`result == match o { .. }` after `o == Option::Some(x)`, is also kept reduced
at that constructor, `result == x`. In the same fixture `flag(o: Option<bool>)`
matches an `Option<bool>`, and the generic `wrap<T: Copy>(value: T) ->
Option<T>`, with `ensures result == Option<T>::Some(value);`, and
`unwrap_or<T: Copy>(o: Option<T>, default: T) -> T` are verified once with `T`
abstract; a caller at `i32`, `unwrap_or(wrap(x), 0)`, uses both contracts at
`Option<i32>`. A generic function's type parameters name the program's types
in its whole contract, so `Option<T>` in an `ensures` clause is the same type
as in its signature.

`o?` on an `Option` returns `None` from the function when `o` is `None` and
otherwise yields `Some`'s payload: the exporter checks that the compiler's
`branch` and `from_residual` calls are the library's own `impl Try for
Option<T>` and `impl FromResidual<Option<!>> for Option<T>`, then lowers them
to the `match` they define, for an option of a box too
([boxes](#boxes)). In the fixture `plus_one(o: Option<u32>) ->
Option<u32>`, `let v = o?; Some(v + 1)`, proves that `Some(v)` returns
`Some(v + 1)` and `None` returns `None`. Its precondition
`requires match o { Option::Some(v) => v, Option::None => 0u32 } <
4294967295u32;` excludes overflow. The generic `same<T: Copy>(o: Option<T>)`, `let v = o?;
Some(v)`, verifies `ensures result == o;` once with `T` abstract. A `match` on
a local, a call's result or the option `?` reads, splits like one on a
parameter, and its arms also learn the constructor for each value a premise
equates with it, so `read_passed`, a `match` on `passed(o)` whose contract is
`ensures result == o;`, proves a postcondition written about `o`. Each of
several `?`s in a function returns `None` through the same tail, which the
importer lowers in each arm that reaches it, as a C early `return`: the
fixture's `sum(a, b)`, `let x = a?; let y = b?; Some(x + y)`, proves the
sum and both early-return cases after splitting on `a` and `b`. The
[core contracts](library/index.md#optiont-and-resultt-e-unwrapping) also
cover `unwrap`, `expect` and `unwrap_or`. See [type resources](#type-resources)
for the ownership transferred by `take` and these methods.

A `&Option<T>` or `&mut Option<T>` parameter, and a reference to a crate enum,
refers to one value of the enum: the contract writes `views *o` or `owns *o`
and reads, compares and matches `*o`, and `old(*o)` is its value at entry. The
body reads, writes and matches through it; a `match *o` tests a copy of the
referent taken at the match, then reads each field through `o`. A local of an
enum, of a type parameter, or of an integer or `bool` that the body borrows
with `&` or `&mut` keeps its value in its stack object, so a callee's write
through the borrow is the value the caller reads next; an enum or
type-parameter local the body never borrows keeps its value in its binding.
A proof names such a local's value by the local's name, `o`, read where the
program last wrote it, so a fact a callee's contract gives about `*o` is one
a proof can cite: in
[`design/charon-trial/held-values`](https://github.com/clicklang/click/blob/master/design/charon-trial/held-values/held.click),
`constructed` and `returned` close `result < x` by arithmetic over
`shrink`'s `size(*o) + 1 <= size(old(*o))` about the borrowed local `o`.
[`design/charon-trial/option-refs`](https://github.com/clicklang/click/blob/master/design/charon-trial/option-refs/refs.click)
verifies `take_it(o: &mut Option<u32>) -> Option<u32>`, with `ensures result ==
old(*o);` and `ensures *o == Option<u32>::None;`, `fill`, which stores
`Some(x)`, and `peek(o: &Option<u32>)`, a `match *o`; a caller `round(x)`
borrows its local `o` for `fill` and then `take_it` and proves `result == x`,
and `cleared(x)` proves `result == 0u32` after `clear(&mut o)` wrote `None`
over its local's `Some(x)`. A fact a call adds that matches on the enum behind
a reference the facts already equate to a constructor is kept reduced, as for
a variable. The same fixture borrows a local of a type parameter in
`replaced<T: Copy>` and a `u32` local in `bumped`.

## Result values

A Rust `Result<T, E>` is a value of the library's
[`spec enum Result<T, E>`](library/index.md#clickresult). Each argument
can name a supported scalar, an imported enum, a [box](#type-resources),
a [vector](#vec-values) or one of the function's type parameters.
`Ok(x)` and `Err(e)` construct it, and `match`, `if let` and `matches!` on it
step and split as on any enum. A sidecar writes the type as Rust does,
`Result<u32, u8>`, and constructs `Result<u32, u8>::Ok(x)`; a pattern is
`Result::Ok(v)`. An unsupported payload such as `[u8; 2]` is refused by
name.

A crate enum payload is that enum's own `spec enum`: `Result<u32, ParseError>`
constructs `Result<u32, ParseError>::Err(ParseError::TooBig(x))`, a `match`
arm `Result::Err(e)` binds `e` as a `ParseError`, and a Rust `match` on
`Err(ParseError::Empty)` tests the error as it tests any enum local.
An `Option` can also hold a crate enum. Single-file units use the local
enum name. Crate units use its [qualified path](#enums-and-match), also as a
type argument: `Option<t::Bit>::Some(t::Bit::Zero)`
([example](https://github.com/clicklang/click/blob/master/design/charon-trial/crate-enum-payloads/slot.click)).
[`design/charon-trial/result-errors`](https://github.com/clicklang/click/blob/master/design/charon-trial/result-errors/errors.click)
verifies `check`, which returns either `ParseError` variant, `forwarded`,
whose `?` returns whichever it met, `doubled`, `describe`, a nested
`match`, and `wrapped` and `unwrapped` over an `Option<ParseError>`; each
false claim mutated into the sidecar is refused
(`tests/rust_import.rs::charon_result_errors_carry_a_crate_enum`). The
callers' proofs rest on a kernel rule for an implication whose consequent the
facts make an equation of two constructors: `x == 0 implies r ==
Err(ParseError::Empty)` beside `r == Ok(v)` is `x != 0`, and `P implies
Ok(v) == Ok(x)` is `P implies v == x`.

`r?` on such a `Result` returns `r`'s `Err` unchanged and otherwise reads
`Ok`'s payload: the importer checks that the compiler's `branch` and
`from_residual` calls are the library's own `impl Try for Result<T, E>` and
`impl FromResidual<Result<!, E>> for Result<T, F>`, and rewrites them to the
`match` they define. Only a `?` whose function returns the same error type,
`F == E`, is read, where the `From::from` the library applies is the
identity; one that converts the error is refused ("`?` that converts the
error type with `From`").

`r.unwrap()` and `r.expect("...")` of a `Result` call
`Result::unwrap<T, E>` and `Result::expect<T, E>`, whose contract requires
`exists (value: T) { r == Result<T, E>::Ok(value) }` and ensures
`r == Result<T, E>::Ok(result)`; the panic on `Err` is that requirement, and
`expect`'s message is not passed. A caller that knows `r ==
Result<u32, u8>::Ok(5u32)` meets the requirement by `close()`, which takes the
known constructor's payload as the witness, and a contract that reads the
result through `match r { .. }` reduces the `match` by the call's
`r == Ok(result)`.
`r.unwrap_or(d)` calls `Result::unwrap_or`, whose contract is
`ensures result == click::rust::result::unwrap_or(r, d);`.
Its consuming preconditions follow the variant. On `Ok` the default
must be ready to drop. On `Err` the error must be ready to drop.
The [generic fallback test](https://github.com/clicklang/click/blob/master/tests/rust_import/destructor_effects.rs)
checks both calls at a type with a guarded destructor.

[`design/charon-trial/result-values`](https://github.com/clicklang/click/blob/master/design/charon-trial/result-values/results.click)
verifies `ok_if`, `or_zero` and a caller `round` composing them, `plus_one`
(`let v = r?; Ok(v + 1)`), `quarter`, whose `?` on `divide(x, 2)` feeds a
second `divide`, `error_code` (`if let Err(code) = r`), a generic `same<T, E>`
with a caller at `Result<i32, bool>`, and `must`, `must_say` and `or_default`
over `unwrap`, `expect` and `unwrap_or`; each false claim mutated into the
sidecar is refused (`tests/rust_import.rs::charon_result_values_read_as_click_results`).
Other `Result` methods, `map_err`, and `?` across error types remain later
work.

## VecDeque values

Use `VecDeque<T>`, `std::collections::VecDeque<T>` or the corresponding
shared or mutable reference in a Rust signature. A signature with that
owner loads [`click::rust::deque`](library/index.md#clickrustdeque).
Use `import click::rust::deque;` to name the module explicitly.
The contract expressions `q.len()` and `q[i]` observe `deque::count`
and `deque::item` at a logical index from the front. Index zero
is the front even when the physical buffer wraps.

The [contracts](library/index.md#vecdequet-methods) cover `new`, `len`,
`push_front`, `push_back`, `pop_front`, `pop_back`, both forms of indexing
and cleanup. An insertion transfers the element's owner into the deque.
Both pops return `Option<T>`. Popping an empty deque transfers no element.
A shared subscript lends a view. A mutable subscript suspends the owner
until the returned reference expires, restores the final slot and
preserves the length and the other slots. A reference returned by a helper
can use a saved index computed from the entry length.

See the [checked examples](https://github.com/clicklang/click/blob/master/design/charon-trial/indexed-owners/items.click)
for a move through an unconstrained type parameter, returning references
into a `VecDeque<Option<Box<T>>>`, and recursive destruction of a deque
of optional vectors and a vector of optional deques. `VecDeque` and
`Vec` have distinct owners. A deque has no contiguous slice contract
or iterator contract in this interface.

## Vec values

A Rust vector has a [logical sequence](library/index.md#rust-vectors)
and a [type resource](library/index.md#vect-methods). Write `Vec<T>`,
`&Vec<T>` or `&mut Vec<T>` in a Rust signature. Click loads the
`click::rust::vec` module for that signature. In contracts, `v.len()` and
`v[i]` denote `vec::len(v)` and `vec::get(v, i)` with an automatic
dereference for a reference. A contract can read an element's logical
value without acquiring the resource that allows moving or dropping it.

An enum, tuple or library value held in memory occupies the bytes rustc
gives its type: `Option<u8>` two, `Option<u64>` 16 and `Vec<u8>` 24 on the
supported target. `click capture` records each size by a second, monomorphic
Charon translation of the same source, so no size is written in Click. A
capture made before sizes were recorded has none, and a value over 4096
bytes or of no bytes gets none: its bytes are `sizeof(Option<u64>)`, a term
with no known value. A claim that depends on the number is then not proved,
and neither is a store of such a value into a struct field, or that another
such value keeps its own across a store. Capture an old unit again to record
its sizes. An `Option<Box<T>>` and a `Vec<T>` need no recorded size: Rust
gives them eight and 24 bytes for every `T`. A generic struct with a field of unknown size
has an unknown size itself. A struct field of such a type is a value in a contract,
`ensures p.v == v;` or
`requires click::rust::vec::len(p.v) < 5u64;`
([`design/charon-trial/value-sizes`](https://github.com/clicklang/click/blob/master/design/charon-trial/value-sizes/sizes.click),
[`design/charon-trial/enum-sizes`](https://github.com/clicklang/click/blob/master/design/charon-trial/enum-sizes/sizes.click)).

The library declares `type Vec<T> { abstract; }`. One opaque resource
`Vec<T>(v)` covers the backing storage and `T(x)` for every initialized
element `x`. Each live position counts once, including for a zero-sized
element. Spare capacity contributes no element resources. The resource
can move through calls. A proof cannot unfold it to access the allocation,
and knowing a sequence's length and elements cannot create its owner.

A by-value argument transfers its owner to the callee. A result transfers
its owner to the caller. By default, a shared reference grants both
`views *v;` and `views Vec<T>(*v);`. A mutable reference grants
`owns *v;`, `consumes Vec<T>(*v);` and `produces Vec<T>(*v);` for the
entry and exit values. An explicit resource clause for a parameter
replaces its defaults. In particular, `owns *v;` alone covers the vector
header. Indexing, pushing, popping and removing also require access to the buffer.

A struct owns the vectors in its fields, `Vec<T>`, `Option<Vec<T>>` or a
`Result` of one: `m::Log(log)` is `Vec<u32>(log.entries)`. A by-value struct
parameter consumes it, a struct result produces it, and dropping the struct,
at the end of its scope or by `drop`, is a call of `mem::drop<m::Log>` that consumes it. A struct whose field is
built as `Some(v)` holds the option's resource, so a proof folds
`Option<Vec<u32>>(Option<Vec<u32>>::Some(v))` before the drop, and a
`Result` field's likewise. In
[`design/charon-trial/struct-vectors`](https://github.com/clicklang/click/blob/master/design/charon-trial/struct-vectors/logs.click),
`left` moves one vector out of a struct of two and drops the other.

- `Vec::new()` and `Vec::with_capacity(n)` produce an empty vector.
- `v.push(x)` moves `T(x)` into the vector. The old vector owner is
  consumed and the extended vector owner returned. The length must be
  below `u64::MAX`. The last element becomes `x`. To reason about an earlier
  element, instantiate the contract's prefix preservation fact at its index.
- `v.pop()` leaves an empty vector unchanged and returns `None`. Otherwise
  it shortens the vector by one, preserves the prefix and returns
  `Some(x)` with the resource of the removed element. When the element
  type is itself an option, `Some(None)` is a successful pop.
- `v.remove(i)` requires `i < v.len()` and returns the old `v[i]` with
  its owner. The new length is one smaller. At each valid new index
  `k`, the value is `old(v[k])` for `k < i` and `old(v[k + 1])` otherwise.
  For `Vec<Option<Box<T>>>`, removing an empty slot returns `None`.
  Popping that same slot at the end would return `Some(None)`.
  The [removal fixture](https://github.com/clicklang/click/blob/master/design/charon-trial/vector-removal/slots.click)
  checks both operations without a `Copy` bound.
- `v.len()` borrows the vector. Indexing requires `i < v.len()`.
  A shared loan `let slot = &v[i];` grants read access to `*slot` and
  the resources of its value. Reading a `Copy` element uses this loan.
  Overlapping shared loans are allowed, even at the same index and
  even when the vector was passed by mutable reference.
- `let slot = &mut v[i];` gives the caller the element cell and its type
  resource while the buffer owner is suspended. The caller keeps the
  header and the loan for this index. A reborrow can pass the slot's
  access to a helper. At the end of the loan the vector contains the
  slot's final value at the original index, with its other elements and
  length preserved. Every value still in the slot returns with its
  resources. In particular, `slot.take()` on an option moves out the
  option and leaves `None` in the vector.
- Implicit and explicit drop consume the remaining vector through
  `mem::drop`. Reallocation, capacity and the backing address stay private.

The [element loan fixture](https://github.com/clicklang/click/blob/master/design/charon-trial/borrowed-vectors/slots.click)
shows how to prove a read, a write, and a transfer out of a
`Vec<Option<Box<T>>>`. In `inline_read`, `if let Some(b) = &v[i]` lets
the function copy `**b` through the shared view. In `update`,
`if let Some(b) = &mut v[i]` allows `**b = x` for any `T`. The `Some`
arm drops the old payload and puts `x` in the same box. The `None`
arm drops the unused `x`. Both arms preserve the option in the slot.
When the Rust expression leaves the reference unnamed, the proof can
bind the index call's result with `let { result: slot } = step();`.
In the `Some` arm of `update`, `call(2)` returns the loan. The proof
uses `have at(call(2).effect, exact(*p)) == x;` to name the payload
read in the final `match`. A plain `*p` can already reduce to `x`,
leaving only `x == x` for the match to use.

`update_boxed` calls `update` with `T = Box<u32>`. The caller consumes
`Box<u32>(x)` in either arm. Before the call, it unfolds this resource
to show that the allocation is separate from the vector header. That
[separation](tactics/index.md#preservation) lets the proof identify the
header at exit with the header returned at the call's effect.

The record examples in the same fixture exercise both kinds of loan.
`read_right` copies one field through `&v[i]`. In
`match old(v[i]) { Option::Some(p) => (result == old(p.right)), ... }`,
the declared result of `vec::get<T>` supplies the element type, so the
arm reads `right` at its offset in `Pair`. In `write_right`, the binding
from `&mut v[i]` permits a store to `b.right`. The proof keeps `b.left`,
the box pointer and every other slot unchanged. Neither field access
requires `Pair: Copy`.

For the call's separation facts, `memory((&p.left)[0..1])` names the
bytes of one field value. This also works when `memory(p.left)` includes
padding up to the next field. The same proof works if Rust reorders
the fields, since their offsets come from the captured layout.

`replace_marker` calls `inline_read` and then `update` on the same slot.
The first call reborrows the mutable vector as shared. Its borrow ends
before the second call, even when the copied argument is a zero-sized
record. Expansion spells the value of this fieldless record as
`borrowed_vectors::Marker {}`. A record with fields still requires each
field exactly once.

The importer saves the receiver and result of the index call. It
invokes the library's `on_expiry` contract after the last use of the
reference or a reborrow on each path. A mutable loan also saves the
evaluated index and the receiver's original value as `before`. The companion's
`old(*slot)` reads the element just before expiry. Reassigning the local
used for the index does not redirect the write.

In `replace_copy<C: Copy>`, a shared loan supplies a copy of the
element. Once the read finishes, a mutable loan of the same index can
replace the element. The function returns the saved copy, `old(v[i])`,
even when the verifier has no concrete byte count for `C`.

For `Vec<Vec<T>>`, a loan of `row[j]` keeps a borrowed `row` live.
The cell returns to the row before the row returns to the outer vector,
including on a branch that skips the final access. In `replace_word`,
the last read through `&v[i][j]` ends both shared loans. The function
can then write through `&mut v[i][j]` and return the value it read.

An indexing function can [return its loan](#returning-a-borrowed-element)
to its caller. Element loans support type parameters, scalars, boxes,
supported algebraic values and inline records.

The [inline record proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/inline-records/borrow.click)
use a `Drain` with a `slot: Option<Box<u32>>` field and a
[consuming destructor](#consuming-a-record-through-a-generic-operation).
In `append`, `v.push(d)` moves the entire record. Under the usual length
bound, the previous elements are unchanged and the new element satisfies
`v[old(v.len())] == old(d)`. The field
owner moves with the value. The storage that held the argument stays
local to the call. The same rule applies to `q.push_back(d)` on a
`VecDeque` and to a record literal passed directly as an argument.

With `requires i < v.len();`, a function returning `&v[i]` can promise
`*result == v[i]`. A function returning `&mut v[i]` can promise
`*result == old(v[i])`. Read a field through the reference with
`d.slot`. In a proof, `let { result: selected } = step();` at the index
call gives the same field access through `selected.slot`. To bind the
payload of a logical element, match its constructor, as in
`match old(v[i]) { inline_records::Drain::Drain(s) => (result == s) }`.
In `take_at`, `d.slot.take()` returns that option and its owner. The
loan ends with `None` in the slot. The length and all other elements
stay unchanged.

A record literal may list fields in any order. Constructor patterns
bind them in declaration order. In `retag<T>`, the mutable loan of a
`Row<T>` changes only `tag` and preserves the owner of `value`.
In `tag_at`, Rust places `value` before `tag` in memory for `Row<u32>`,
and the pattern still reads `inline_records::Row::Row(flag, n)`. In
`append_copy`, that same instantiation is `Copy`, so Rust can read the
original `row.tag` after pushing `row`. In `round_trip`, `v.len()` and
`v[0u64]` in the proof refer to the function's local vector.

At a loop back edge Click requires the same [stable view
identities](../internals/stable-views.md#loops-and-branches) as at the
head. Opening and ending a shared element loan directly in a loop can
fail this check even after its last use. A scan can call the fixture's
`occupied(v, i)` instead. Both the borrow and its expiry then happen
inside one verified call. For a loop that writes through `&mut v[i]`,
a loop resource can package `owns *v;` and `owns Vec<C>(*v);` together.
Unfold it before indexing and fold it again with the updated sequence
after the loan ends.

See the [scalar vector fixture](https://github.com/clicklang/click/blob/master/design/charon-trial/vec-values/vecs.click)
and [generic vector fixture](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-vectors/vecs.click).
In `boxed` a proof pushes `Some(Box::new(x))` into a
`Vec<Option<Box<T>>>`, pops it, unwraps twice, drops the vector and
proves the pointee still equals `x`. The library's
[intact transfers](language/index.md#read-and-write-resources) preserve
the payload's allocations and contents. The caller must recover the
owner to read through it. `pop_match` uses a nested pattern in place of
the two unwraps. `owners` pops one of two boxes and drops the other
with the vector. `double_vec` shows that the payload of the popped
option can itself be a vector. For a vector whose elements implement
`Drop`, [`recover`](#dropping-owned-elements) shows how a pop transfers
the obligation to clean up the returned element.

`discard` requires `Destruct::ready<Option<Box<T>>>(x)`. For `Some(b)`,
the proof separates the local vector slot from the box. The slot's
initialization and the intact transfer into `push` leave `*b` unchanged.
This proves readiness at the one live index. `None` needs no payload proof.

`move_one` transfers an element between two borrowed vectors in one
statement, `into.push(from.pop().unwrap())`. The proof uses separation
of the source slot from the push's footprint to retain the source's
new length. `same_contents` drops one of two vectors containing `None`
and returns the other with its owner.

`push_into` mutates a by-value vector parameter. The entry value
remains available as `old(v)` in the proof. `twice<C: Copy>` can push
the same element twice, including a zero-sized `Marker`. An unconstrained
`T` requires its owner on each push.

### Iterating over borrowed elements

For a generic element `T` or a nested owner such as `Option<Box<T>>`,
`v.iter()` lends shared references and `v.iter_mut()` lends exclusive
references. Each `next()` returns `None` when no elements remain.
Otherwise it returns `Some` and decreases the remaining count by one.
The [library contracts](library/index.md#borrowed-vector-iteration)
describe the cursor and the permissions delivered with each result.

In the [Rust example](https://github.com/clicklang/click/blob/master/design/charon-trial/iterator-loans/slots.rs),
`occupied` reads an option through a shared reference. In `exchange`, two
mutable references remain usable after `drop(it)`. The
[proof](https://github.com/clicklang/click/blob/master/design/charon-trial/iterator-loans/slots.click)
opens the two item resources, swaps the slots and closes both resources.
The vector regains its owner after the last outstanding loan expires.
Each cursor records its original sequence and the index of its next
element. The item at that index initially holds the original value.
When a mutable item expires, its final value replaces just that entry in
the current sequence. The saved cursor supplies the index even after
the iterator has moved. For two or more elements, `exchange` proves the
exact sequence with entries zero and one exchanged. A shorter vector
is unchanged.

`shared_one` and `exclusive_one` prove that a one-element vector yields
`Some` followed by `None`. In a `for` loop over `v.iter()` or `v.iter_mut()`,
the compiler calls `into_iter` before the first test. The local `iter`
names the cursor in the loop proof. Use `vec::remaining(iter)` or
`vec::remaining_mut(iter)` as the decreasing measure. Each item loan
must end before the next pass. The range loan survives until loop exit.

Loan tracking also follows local moves, construction and extraction of
an `Option` containing a reference. In `wrapped`, extracting the reference
and calling `take` updates the original indexed slot.
A mutable reference to an `IterMut` or to an optional mutable reference
cannot give it a different loan: Click refuses `*r = w.iter_mut()` and
`std::mem::swap(&mut a, &mut b)` on two cursors. `next` through such a
reference and swaps of the yielded elements are supported, and so is
swapping two `Iter` cursors.
The same rule covers the halves of `split_at_mut`. The import accepts
exchanging the two halves of one split, which share a loan, and refuses
halves of two vectors or of different splits. After `*q = r` through a
reference to `l`, `l` is the right half. After `mem::swap(&mut l, &mut r)`
no proof can use either half yet.
The body of a generic function shows no loan in its `T`. A call that gives
`T` an `IterMut` through a mutable reference is therefore refused if the
type of another argument names `T` too, even if the body exchanges nothing.
Integer slice loops use the separate slice iterator support.

### Borrowing from disjoint halves

For a vector of generic elements, `v.split_at(mid)` and
`v.split_at_mut(mid)` require `mid <= v.len()`. The left half covers
`[0, mid)` and the right half covers `[mid, v.len())`. For example,

```rust
pub fn exchange<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) {
    let (left, right) = v.split_at_mut(mid);
    std::mem::swap(&mut left[i], &mut right[j]);
}
```

The proof needs `i < mid` and `j < v.len() - mid`. It exchanges positions
`i` and `mid + j` without a `Copy` bound. Each half has its own loan,
so both references may be live during the call.

A function can return both halves of a generic vector or select one
of them. Its input vector must be traceable to a parameter. The midpoint
may be a [calculation on entry values](#computed-indices-and-midpoints).
A returned half can be split again.

```rust
pub fn halves_mut<T>(v: &mut Vec<T>, mid: usize) -> (&mut [T], &mut [T]) {
    v.split_at_mut(mid)
}

pub fn exchange_nested<T>(v: &mut Vec<Option<Box<T>>>, mid: usize, cut: usize) {
    let (_, rest) = halves_mut(v, mid);
    let (left, right) = rest.split_at_mut(cut);
    std::mem::swap(&mut left[0], &mut right[0]);
}
```

The second split needs `cut <= v.len() - mid`. Access to both first
elements needs `0 < cut` and `cut < v.len() - mid`. Their original indices
are `mid` and `mid + cut`. The child loans restore the parent range before
the vector becomes available. When only one half escapes, the function
ends the unused loan locally. For a mutable borrow the caller also holds
a resource recording that the sibling has expired. A function can also
return a descendant or the final split pair from one vector.

```rust
pub fn window_mut<T>(v: &mut Vec<T>, start: usize, width: usize, skip: usize) -> &mut [T] {
    let (_, tail) = v.split_at_mut(start);
    let (span, _) = tail.split_at_mut(width);
    span.split_at_mut(skip).1
}
```

Here each split must fit its input range. Prove `start <= v.len()`,
`width <= v.len() - start` and `skip <= width`. The returned slice starts
at `start + skip` and has width `width - skip`. It can be empty. Reading
or taking its first element requires `skip < width`. The shared version
uses `split_at` at each step. See the [proofs for both versions](https://github.com/clicklang/click/blob/master/design/charon-trial/deep-splits/ranges.click).

The [nested split proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/nested-splits/ranges.click)
show the result offset, width and backing sequence clauses for shared and
mutable wrappers.

See the [split contracts](library/index.md#split-vector-loans) and
[checked examples](https://github.com/clicklang/click/blob/master/design/charon-trial/split-loans/halves.click).

### Returning slices from independent vectors

A tuple can return generic slices from distinct vector parameters.
Each slice keeps its own element type and vector, even when the
order of the calls differs from the order of the fields. Integer
and `bool` fields can appear between slices. For example, in
`(&mut [T], usize, &mut [U], &mut [T])`, only fields 0, 2 and 3
carry loans.

```rust
pub fn select_mut<'a, T>(
    a: &'a mut Vec<T>, b: &'a mut Vec<T>, i: usize, j: usize,
) -> (&'a mut [T], &'a mut [T]) {
    let (left, _) = b.split_at_mut(j);
    let (_, right) = a.split_at_mut(i);
    (right, left)
}
```

The function requires `i <= a.len()` and `j <= b.len()`. If `i < a.len()`
and `0 < j`, swapping the first elements exchanges `a[i]` and `b[0]`.
The caller holds both loans until the pair and its borrowed elements
are finished. Each vector then recovers its own contents and length.
The two returned halves may not be exchanged, only their elements.
The shared version uses `split_at` and ties each read to its own backing
sequence. The [two-vector proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/multi-splits/ranges.click)
show the contracts and callers for `Vec<Option<Box<T>>>`.

### Returning an optional vector element

A function can forward a single optional loan from a borrowed vector.

```rust
pub fn lookup<T>(v: &Vec<T>, i: usize) -> Option<&T> {
    v.get(i)
}

pub fn lookup_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    v.get_mut(i)
}
```

For a `usize` index, `Some` gives the caller access to the element at
that index. A miss returns `None` and leaves the vector unchanged.
When a mutable loan ends, the final value replaces just the borrowed
slot. The shared methods `first()` and `last()` and their mutable counterparts
`first_mut()` and `last_mut()` return `None` exactly when the vector is empty.

See the [Rust examples](https://github.com/clicklang/click/blob/master/design/charon-trial/optional-loans/slots.rs)
and [proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/optional-loans/slots.click).
In `take`, the outer `Option` reports whether the index exists.
The inner `Option<Box<T>>` reports whether that slot holds a box.

The [contracts](library/index.md#optional-vector-elements) apply to
direct vector access through the compiler's temporary slice conversion.
Returning an item from a local iterator's `next()` is unsupported.

### Returning an element in another enum

A wrapper can reconstruct an optional loan or return the same reference
inside a different enum. Both shared and mutable references work.

```rust
pub fn lookup_mut<T>(v: &mut Vec<T>, i: usize) -> Result<&mut T, usize> {
    match v.get_mut(i) {
        Some(p) => Ok(p),
        None => Err(i),
    }
}
```

On success, the caller can edit the element through `p`. The original
index determines which slot gets the final value. On failure, `Err(i)`
carries the index and the vector stays unchanged. The wrapper proves
any guarantees about the index, bounds and element value in its own
contract.

The [Rust examples](https://github.com/clicklang/click/blob/master/design/charon-trial/structural-loans/slots.rs)
also return `MaybeRef<R>` with variants `Missing` and `Found(usize, R)`.
In the [proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/structural-loans/slots.click),
`occupied` reads a shared slot and `take` empties a mutable slot of
`Vec<Option<Box<T>>>`. The index is ordinary data. Only the second
field of `Found` contains the reference.

Each variant can have its own path to the reference. For example,
[these helpers](https://github.com/clicklang/click/blob/master/design/charon-trial/loan-groups/slots.rs)
return `Slot<R>` with variants `Missing`, `Plain(R)` and
`Indexed(usize, R)`. For both `R = &T` and `R = &mut T`, a hit
must carry the original reference. A miss must carry none. The
[proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/loan-groups/slots.click)
check callers that match the tag and callers that let the result
expire without inspecting it. At most one path can be live in any
variant, with the same reference type on every such path.

When every variant carries a reference, the match itself can return
that reference. For example, `lookup_mut` returns `Ok(&mut v[i])` or
`Err(&mut v[j])`. Its [checked contract](https://github.com/clicklang/click/blob/master/design/charon-trial/loan-groups/slots.click#L263-L268)
requires only the selected index to be in bounds. It promises that
the vector is unchanged at return and that dereferencing
`match result { Result::Ok(p) => p, Result::Err(q) => q }` gives
the element at that index on entry.

While the tag is unknown, the match denotes one pointer. Matching
the result lets the caller identify that pointer with the reference
in the active arm. The ordinary index loan still governs access and
writeback. For example, `take_selected` proves that taking the value
from either arm updates just the selected slot in a
`Vec<Option<Box<T>>>`. Its proof names the returned value `item`.
The range `memory((match item { Result::Ok(x) => x, Result::Err(y) => y })[0..1])`
denotes that one cell, with the element width from the return type.
The shared version, `lookup`, works the same way for reads.
The reference can also be nested inside another enum,
as in `label_mut`. A caller can let the loan expire without inspecting
either tag.

An optional access such as `get_mut` can still be forwarded through
a result with no missing case. See `either_mut` for a proof that
rules out the miss.

An enum can also wrap an entire optional result. For example,
`Ok(v.get(i))` returns a `Result<Option<&T>, usize>` without opening
the inner option.

### Returning borrowed elements in a tuple

A tuple result can contain scalar data and independently borrowed
fields. Each borrowed field needs a known origin. Several shared
fields can read the same vector, even at the same index. The element
types can differ when the vectors differ. For example, in
`(Option<&T>, usize, Option<&U>)`, field 1 is data and fields 0 and 2
each have their own presence test and expiry. The tuple needs no
special resource.

A tuple can also hold a reference directly.

```rust
pub fn lookup_mut<T>(v: &mut Vec<T>, i: usize) -> (usize, &mut T) {
    (i, &mut v[i])
}
```

Use `requires i < v.len();` for the indexing operation. The guarantees
`ensures result.0 == i;` and `ensures *result.1 == old(v[i]);`
describe the position and the initial value at the reference. After
the caller writes through the second field, expiry updates slot `i`.

A field may hold an enum with a named reference field, such as
`Entry::Present { label: i, at: p }`. In a result of type
`(usize, Entry<'_, T>)`, use `result.0` for the scalar and
`match result.1 { ... }` for the enum. Match its fields in declaration
order. In the caller, a proof can match the local the Rust code
destructured or use a tuple pattern on the whole result.

### Returning two borrows of one vector

The [examples](https://github.com/clicklang/click/blob/master/design/charon-trial/loan-groups/slots.rs)
use `(&v[i], i, &v[j])` for two reads and a split for two writes.

```rust
pub fn across_mut<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) -> (&mut T, &mut T) {
    let (left, right) = v.split_at_mut(mid);
    (&mut left[i], &mut right[j])
}
```

Prove `mid <= v.len()`, `i < mid` and `j < v.len() - mid`. The
references point to slots `i` and `mid + j` in the original vector.
When the caller swaps two `Option<Box<T>>` values, each child loan
writes its final value back into the current sequence. The parent
recovers the vector once both halves return. The
[proof](https://github.com/clicklang/click/blob/master/design/charon-trial/loan-groups/slots.click)
checks the whole sequence, including the elements that stayed put.

Two independent mutable indexing calls on one vector cannot supply
these permissions. Use a split to establish disjoint ranges. The
result can also return the halves themselves in either order, with
scalar fields between them. In `mix_mut`, the result is
`(&mut T, &mut [T])`. It contains an element of the right half and
the entire left half. Each half accounts for exactly one component.

### Choosing a borrowed element

A boolean parameter can select which optional element loan to return.

When both arms call the same method on the same receiver, the
default contract can use the flag to select an index. For example,
the loan from `if left { v.get_mut(i) } else { v.get_mut(j) }`
uses `if left == true { i } else { j }` as its index. A caller
saves the flag and indices at entry, even if it ignores the result.

```rust
pub fn pick<T>(v: &mut Vec<T>, front: bool) -> Option<&mut T> {
    if front { v.first_mut() } else { v.last_mut() }
}

pub fn choose<'a, T>(a: &'a mut Vec<T>, b: &'a mut Vec<T>, left: bool) -> Option<&'a mut T> {
    if left { a.first_mut() } else { b.last_mut() }
}
```

Click saves the flag and the original arguments at the call. When the
loan expires it runs only the selected method's expiry contract.
For `choose`, the lifetime ties the result to both inputs. The flag
determines which vector receives the update. An empty selected vector
leaves both vectors unchanged, even when the other vector has elements.

The [proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/conditional-loans/pick.click)
use explicit conditional resources for the mutable cases. The selector
returns `write_item<T>(result)` along with `at_front` and `at_back`.
Only the resource whose guard holds contains a loan. For two vectors,
`untouched` also holds the unselected vector's owner. Split on the flag
to fold these resources at return and unfold them in the caller.
The [Rust callers](https://github.com/clicklang/click/blob/master/design/charon-trial/conditional-loans/pick.rs)
use `Option::take` on `Vec<Option<Box<T>>>`. Their proofs specify the
whole resulting sequence for each vector.

The supported choice is a single boolean input or its negation, with
one direct library loan per arm returned without intervening work.
Shared projections such as `first()` versus `last()` require the same
backing vector. Direct indexed references and iterators still require
a single origin.

### Returning a borrowed iterator

A function can return a shared or mutable iterator over a borrowed vector.

```rust
pub fn items<T>(v: &Vec<T>) -> std::slice::Iter<'_, T> {
    v.iter()
}

pub fn items_mut<T>(v: &mut Vec<T>) -> std::slice::IterMut<'_, T> {
    v.iter_mut()
}
```

In a Click signature, write `Iter<T>` or `IterMut<T>`. Click follows the
iterator back to the vector parameter and derives the resource clauses
from its borrow. The function proves the cursor's source, position and
remaining count in its own contract. A return that chooses between
different loans is unsupported.

In the [caller proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/iterator-loans/slots.click),
`occupied` reads the first element returned by `items` on a
`Vec<Option<Box<T>>>`. The caller of `items_mut` can drop the iterator
before swapping two yielded elements. Each element still writes back to
its original index. The last outstanding loan restores the vector owner.

### Returning a borrowed element

Both [Rust getters](https://github.com/clicklang/click/blob/master/design/charon-trial/returned-elements/slots.rs)
take an index `i: usize`. Their [checked contracts](https://github.com/clicklang/click/blob/master/design/charon-trial/returned-elements/slots.click)
state `requires i < v.len();` and describe the value the caller can
read through `result` at return.

| Getter | Vector parameter | Returned expression | Postcondition |
| --- | --- | --- | --- |
| `element<T>` | `v: &Vec<T>` | `&v[i]` of type `&T` | `ensures *result == v[i];` |
| `element_mut<T>` | `v: &mut Vec<T>` | `&mut v[i]` of type `&mut T` | `ensures *result == old(v[i]);` |

Click derives the resource clauses from the [indexing
interface](library/index.md#vect-methods). The getter proves its bounds,
value claims and returned resources. An explicit resource clause for
the borrowed vector or the result replaces the loan defaults. A clause
for another parameter leaves them in place.

The loan survives the getter's return. The caller can pass on the same
reference, reborrow it or use it locally. Click saves the vector and
pointer at the call and ends the loan on each path after its last use.
For a mutable loan it also saves the index. The vector then contains the
slot's final value at that index. A write to the caller's index variable cannot
redirect that write-back.

In the fixture, `read` observes the box in a shared
`&Option<Box<C>>` and copies its payload. `take` calls
`element_mut(v, i).take()` on a `Vec<Option<Box<T>>>`. It returns
`old(v[i])` with its owner, leaves `None` in that slot and preserves the
length and every other slot. `extract` takes a boxed value through a
second getter, reuses and drops the vector and recovers the original
payload. A getter that writes before returning must prove the value
it leaves in the slot. In `touch` the box pointer stays the same while
the payload changes to `7`.

The return must trace to a single indexing call, possibly through
named references, whole-place reborrows and other getters. A wrapper
can reorder its inputs, fix an index as in `first_mut`, or compute an
index. A choice of direct indexing calls, a recursive chain or a loan
carried across a loop header is unsupported.

### Publishing a returned loan

Describe a returned borrow in a Rust interface with the same permissions
the caller will return at expiry. Here are the two getters above with
their permissions written out.

```text
fn returned_elements::element<T>(v: &Vec<T>, i: usize) -> &T {
    views *v;
    views Vec<T>(*v) as backing;
    requires i < v.len();
    projects element_view<Vec<T>, T>(result, old(*v)) from backing;
    ensures *result == v[i];
}

fn returned_elements::element_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    owns *v;
    consumes Vec<T>(*v);
    requires i < v.len();
    produces element_loan<Vec<T>, T>(v, i, result, old(*v));
    produces *result;
    produces T(*result);
    ensures *result == old(v[i]);
}
```

A shared reference keeps a view of the named input. Releasing it
requires no index. A mutable reference suspends the vector owner and
gives the caller the cell and the value in it. Its `element_loan`
records where the final value goes. Equal values at two indices cannot
tell the caller which slot receives a write. Conversely, the permission
alone makes no promise about the value read through `result`. State that
in `ensures`.

Click matches these permissions to the inputs of a library
[`on_expiry` contract](library/index.md#split-vector-loans). It checks
the owner, access mode, saved inputs and result type against the Rust
signature. Expose the permission directly. A value equality or a
permission hidden inside a user-defined resource cannot select an expiry.
The [computed index rules](#computed-indices-and-midpoints)
also apply here. Use `old(other.len())` to save the entry length of a
second vector, even if the helper changes that vector before returning.

| Borrow | Permissions returned |
| --- | --- |
| An optional mutable element | `produces optional_loan<T>(v, i, old(*v));` and `produces write_item<T>(result);` |
| A shared iterator | `projects range_hold<T>(v) from backing;` |
| A mutable iterator | `produces range_write<T>();` with one unambiguous consumed vector owner |
| One surviving half of a mutable split | `produces part<T>(v, result);` and `produces retired_half<T>(v);` |
| Two shared references with a scalar between them | Project one `element_view` each for `result.0` and `result.2` from the same input view. |

For [`mix_mut`](https://github.com/clicklang/click/blob/master/design/charon-trial/loan-groups/slots.rs)
the first result field is a reborrow of the right half. The second
field is the left half. After taking the vector as above, return these
permissions.

```text
produces part<T>(v, result.1);
produces part_loan<T>(v, vec::partition_mut(old(*v), mid, 1u64), j, result.0);
produces *result.0;
produces T(*result.0);
```

The second permission identifies the hidden half by its entry
descriptor. Click ends the child borrow first. That restores the right
half, so both halves are available when the split ends. Two independent
mutable borrows of the same vector are rejected.

A local definition can omit the permissions and let Click infer them.
An imported contract stays fixed even with
[`verify`](../concepts/library-interfaces.md#checking-a-local-function-incrementally).
Checking the helper proves its permissions and value guarantees, including
the backing view of a projection or the precise index of a write. An
opaque helper's contract is an assumption. After adding `verify`,
[recapture](cli/capture.md) if the old capture omits the body. The
selected helper uses the default proof. For a proof that needs explicit
steps, check a local definition with the same contract and a `by` block.

The [two-interface example](https://github.com/clicklang/click/blob/master/design/charon-trial/interface-dependencies/slots.click)
takes a value from `Vec<Option<Box<T>>>` and passes it to
[`discard`](https://github.com/clicklang/click/blob/master/design/charon-trial/interface-dependencies/discard.interface.click).
The [getter](https://github.com/clicklang/click/blob/master/design/charon-trial/interface-dependencies/element.interface.click)
promises `Destruct::ready<V>(*result)`. The box can retain the same
address even if its payload changes. Removing just the readiness promise
leaves the caller unable to prove the payload can be dropped. The
capture of the [Rust source](https://github.com/clicklang/click/blob/master/design/charon-trial/interface-dependencies/slots.rs)
includes the caller's body and only the two helpers' signatures. The
compiler omits `slots::at`, which only the getter calls. Checking
`slots::element_mut` brings in that signature and still trusts its
contract. To discharge both getter contracts, select both functions.
To check `slots::at` alone while trusting the getter, add `slots::at`
to the crate's `roots`, select it with `verify slots::at;` and recapture.

### Computed indices and midpoints

An element loan or split can return through a helper that computes its
index or midpoint from `usize` parameters, literals and the entry lengths
of vector parameters. For example,

```rust
pub fn next_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    &mut v[i + 1]
}

pub fn after_mut<T>(skip: usize, v: &mut Vec<T>, start: usize) -> &mut T {
    let i = start + skip;
    next_mut(v, i)
}
```

The requirement `start + skip + 1u64 < v.len()` compares the mathematical
sum to the length. It proves both additions fit and the index exists.
A bound on the wrapped sum alone would allow an overflow panic.
In the [checked examples](https://github.com/clicklang/click/blob/master/design/charon-trial/computed-origins/ranges.click),
`take_after` takes a value from a `Vec<Option<Box<T>>>` and proves the
whole resulting sequence equals `vec::set(old(*v), start + skip + 1u64,
Option<Box<T>>::None)`. The saved call arguments determine the writeback
even when the caller reassigns its index, as in `snapshot`.

The [Rust source](https://github.com/clicklang/click/blob/master/design/charon-trial/computed-origins/ranges.rs)
also uses `get_mut(i + 1)`, a shared split at `n + 1`, a mutable split at
`lo + (hi - lo) / 2` and two fields with different midpoints depending on
the same `n`. Each split must fit its range. Reading the first element of
a returned tail additionally requires a nonempty tail.

Click follows single definitions and copies and preserves the grouping of
`+`, `-`, `*`, `/` and `%` on `usize`. Rust's overflow and zero-divisor
checks remain in the function performing the arithmetic. After composing
helpers, one calculation can contain at most 16 nested operations and 512
operations in total.

An index or midpoint may use `Vec::len` in the callee. For example,

```rust
pub fn middle<T>(v: &Vec<T>) -> &T {
    &v[v.len() / 2]
}

pub fn tail_mut<T>(v: &mut Vec<T>) -> &mut [T] {
    let mid = v.len() / 2;
    v.split_at_mut(mid).1
}
```

The [shared and mutable proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/observed-origins/ranges.click)
use `0u64 < v.len()` when selecting an element. The split itself allows an
empty vector. The callee proves the loan's resource clauses using the
entry length. When expiry needs the length, a caller saves it at the
call, even when the observation and the borrow use different parameters.
In `take_saved`,
the callee grows `other` before returning a reference to the selected
`Option<Box<T>>` in `v`. The writeback index is still `old(other.len())`.

The entry read appears in the caller's proof as a `Vec::len` call before
the helper call. To select the helper by name, `take_middle` uses
`call(ranges::middle_mut<core::option::Option<Box<T>>>, 0).entry`.
Its proof binds the returned slot with `let { result: slot } = step();`.

When inferring a local contract, Click cannot recover an index from
reassigned or mutably borrowed scalar inputs, multiple definitions,
arbitrary loads or unregistered calls. The caller can pass a computed
`usize` to the helper, as in `take_stride`. Alternatively, state the
[returned permissions](#publishing-a-returned-loan) explicitly. For
example, a getter that indexes with `choose(i)` can prove a mutable
loan at `i` if the contract of `choose` guarantees `result == i`.
The caller uses the index in the permission.

## Tuples

A Rust tuple of 1 to 12 components is a value of Click's tuple datatype at
its components' types ([grammar](language/grammar.md#tuples)): the program's
`(x, y)` is the contract's `(x, y)`, and its `t.0` is the contract's `t.0`.
A body builds a tuple, copies it whole, destructures it with
`let (a, b) = t` and reads its fields. For example, in `(k, &xs[k])`
the expression `*t.1` reads the element. A function takes and returns a tuple of
integers, `bool`s and slices including `&str`, and its contract spells it in Rust
syntax: `fn swap(p: (u32, u32)) -> (u32, u32)` with `ensures result ==
(p.1, p.0)`, or `-> (&[u8], &[u8])` with `ensures result == (bytes[..mid],
bytes[mid..])` ([shared slice splitting](#shared-slice-splitting)), and
`-> (&mut [u8], &mut [u8])` alike
([mutable slice splitting](#mutable-slice-splitting)). A field of a parameter whose
value is not known is its projection, so a body's `p.0` and the contract's
`p.0` are one value, which diagnostics print as `p.0`. The `()` type is
the unit. Results can also contain [slices from independent vectors](#returning-slices-from-independent-vectors)
and [borrowed elements](#returning-borrowed-elements-in-a-tuple)
alongside scalar fields. `design/charon-trial/tuples/` checks construction,
copies, destructuring, parameters, results and `bool` components.

The pair an enumerated slice iterator yields is the tuple `(usize, &T)`:
`for entry in xs.iter().enumerate()` binds it, and `entry.0` and `*entry.1`
read the index and the element. Click refuses tuple parameters containing
sized references, a returned borrow of a scalar parameter inside a tuple,
nested tuple components and enum components without a loan. The pair of
borrows `assert_eq!` builds belongs to its panic check.

## Enums and `match`

The import declares a corresponding `spec enum` for the sidecar.
For example, `Shape` below is
`spec enum Shape { Circle(u32), Rect(u32, u32), Empty }`. Variant fields
can hold a supported integer, `bool`, a type parameter, a box, a vector,
another imported enum, a supported record by value or a
[borrowed element](#returning-an-element-in-another-enum).
The sidecar reads a struct variant's fields in declaration order.
For example, `Shape::Rect { width, height }` is
`Shape::Rect(width, height)`. Contracts use the enum's constructors, equality
and spec-level `match`:

<!-- verified-example: tests/fixtures/rust-verification/enums.click -->
```click
verifying "shapes.rs";

fn grow(s: Shape) -> Shape {
    requires match s { Shape::Circle(r) => r, Shape::Rect(w, h) => 0u32, Shape::Empty => 0u32 } < 4294967295u32;
    ensures result == match s {
        Shape::Circle(r) => Shape::Circle(r + 1u32),
        Shape::Rect(w, h) => Shape::Rect(w, h),
        Shape::Empty => Shape::Empty,
    };
}
```

Enum values pass by value as parameters, returns and locals, and are built
by constructor expressions. A `match` on an enum, `if let`, and `matches!`
lower to an `if` chain whose conditions test the variant (`s is Circle` in
diagnostics); a field read selects its field from the variant its arm
established. A `match` on an integer, including or-patterns and a wildcard
arm, lowers to an `if` chain of equality tests.

`if`, integer `match` and enum `match` step and split alike. `step()` enters
an arm whose variant the facts decide. Where the variant is open, `step()`
refuses and names the split: a proof `match` on the value, one arm per
variant, with each field bound as `<local>_<variant>_<index>` (variant in
snake case, made fresh against the function's locals):

```text
`step` reached a Rust `match` of `s`, whose variant is not known here; each variant is its own proof arm. Write `match s { Shape::Circle(s_circle_0) => { ... }, Shape::Rect(s_rect_0, s_rect_1) => { ... }, Shape::Empty => { ... } }` here, or end the script here and let its implicit tail split it
```

Leaving the split to the implicit tail that ends every proof script means the
tail inserts that proof
`match` and runs each arm to the function exit, as it splits at an undecided
C condition; expansion shows it. An arm that learns `s == Shape::Circle(s_circle_0)` also gets every fact
that matches on `s`, reduced at that constructor, so a requirement
`match s { Shape::Circle(r) => r, ... } < 4294967295u32` becomes the citable
`s_circle_0 < 4294967295u32` for the `+ 1` panic check. A written proof
`match s { Shape::Circle(r) => { ... }, ... }` placed before the C does the
same with its own binders. A scalar spec `match` retains its symbolic term
while its scrutinee is symbolic, even when the facts identify a constructor.
Signed arithmetic in an arm contributes a definedness obligation guarded by
that constructor, universally quantified over its payloads. Only a selected
arm owes that obligation; checking reduces the term using the branch facts.

A single-file unit can use a local enum at concrete arguments, such as
`Either<Box<u32>, Box<u64>>`. To verify a function generic over the
payload types, use a crate unit and the enum's crate path. For an enum
`Either<A, B> { Left(A), Right(B) }` in crate `choices`, a signature can
use `choices::Either<Box<T>, Box<E>>`, a constructor can use
`choices::Either<Box<T>, Box<E>>::Left(b)`, and a proof pattern uses
`choices::Either::Left(b)`. The type arguments determine the fields'
[resources](#type-resources) at each instance. An arm can combine a scalar
tag with several owners or have no fields at all.

[Nested variant fields](https://github.com/clicklang/click/blob/master/design/charon-trial/enum-composition/slot.click)
can mention several type constructors directly, as in
`Batch<T, E> { Items(Vec<Option<Box<T>>>), Error(Box<E>) }`. The
`Many(Batch<B, A>)` variant of `Envelope<A, B>` reverses the arguments,
so the inner error owns a `Box<A>`. Match and unfold each selected
enum in turn. A record stored by value
has one constructor, named after the record. Match a `Tagged<U>`
payload as `enum_composition::Tagged::Tagged(value, tag)` in declaration
order. In `Tagged<Vec<Option<Box<A>>>>`, the first field owns the vector.
For a boxed field, match the record before opening the outer owner so
its pointer has a bound name.

A stored enum uses the target size and alignment from the capture.
The [layout examples](https://github.com/clicklang/click/blob/master/design/charon-trial/enum-layouts/slot.click)
show `sizeof(Option<u32>) == 8u64`, `alignof(Option<u32>) == 4u64`
and preservation of adjacent fields through assignment and `take`.

A generic enum can implement `Drop`. Write its contract and proof in
`impl<T> Drop for enum_drop::Cleanup<T> { fn drop(&mut self) { ... } }`.
The method gets the receiver's storage and type resource under the
usual mutable-reference rules. Scope exit and explicit `drop(a)` must
establish its preconditions. A proof can stop at
`call(enum_drop::Cleanup<T>::drop, 0).entry`, step through the call,
then match the **current** value and open its resources for field cleanup.
The [destructor proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/enum-drop/slot.click)
check a store through a boxed field and rule out a panicking variant.
An unchanged discriminant requires a guarantee from the method.

Crate enums with lifetime or const parameters and recursive variant
definitions remain unsupported. For a record with its own `Drop` method
stored by value, see [consuming a record through a generic operation](#consuming-a-record-through-a-generic-operation)
and [`Work::Pair`](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-drop/records.rs).
Click also cannot yet reduce a callee's `match` precondition over a call
result whose constructor the caller knows only from the call's
postcondition (`perimeter(square(side))`).

The [enum example](https://github.com/clicklang/click/tree/master/examples/rust-enums)
covers construction, field reads, a requirement instantiated per arm,
`matches!`, `if let` with a written proof `match`, and an integer `match`.

### Dropping owned elements

The [composable destructor proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/composable-drop/slot.click)
use `Cleanup<T>` with two boxed variants and a `Pending` variant whose
destructor panics. In addition to the Rust `Drop` method, prove
`fn drop_glue(self)` in `impl<T> Destruct for composable_drop::Cleanup<T>`.
This Click method consumes the value and its type resource. Click
generates its body from the same cleanup steps as for a local. It calls
`Drop::drop` with a mutable borrow, then drops the fields of the resulting
value. In this example both methods exclude `Pending`. The consuming
method also requires `forall (p: Box<T>) { self == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) }`.
`Drop::drop` requires and preserves that condition on `*self`. After
the call, use `instantiate` at `b` in the `Value(b)` arm. The `Counter`
arm writes its own `u32` and needs no evidence about any `T`.
Write both contracts once, for `Cleanup<T>`. One for an instance such as
`Cleanup<u32>` is refused, since an instance has no body of its own.

In `optional`, scope exit drops an `Option<Cleanup<T>>`. The `Some` arm
passes the payload and its resource to `drop_glue`. The `None` arm has
no payload to clean up. The same rule applies to a field of a crate
enum, as in `parcel`.

For `Vec<Cleanup<U>>`, the [vector drop contract](library/index.md#vect-methods)
requires the consuming method's preconditions at every live index.
In `batch`, prove
`forall (j: usize) { j < vec::len(a) implies Destruct::ready<composable_drop::Cleanup<U>>(vec::get(a, j)) }`.
In `singleton`, the proof establishes that condition after a push.
In `recover`, a pop transfers the value and its resource to the returned
option. Even `Pending` can move out this way. The vector is empty at
scope exit.

For `Vec<Option<Cleanup<U>>>`,
[`optional_batch`](https://github.com/clicklang/click/blob/master/design/charon-trial/composable-drop/slot.click)
uses the same bound on `j` and matches `vec::get(a, j)`. For each
`z: Box<U>` the `None` arm is true. The `Some(x)` arm excludes
`Pending` and requires `Destruct::ready<U>(*z)` if `x` is `Value(z)`.
Write the arms in declaration order. Parenthesize a comparison or
conjunction used as a Boolean arm value.

For an enum without its own `Drop`, Click matches the active variant
and combines the requirements of its fields. This applies recursively
to `Option`, `Result` and crate enums. At an enum with its own `Drop`,
the consuming method takes over.
It checks the method call and destruction of the resulting fields.
For example, `parcels` proves both conditions for a `Pair` but only
one for an `Item`.

Each nested vector contributes its own live indices. For
`Vec<Option<Vec<Cleanup<V>>>>`,
[`nested_batch`](https://github.com/clicklang/click/blob/master/design/charon-trial/composable-drop/slot.click)
matches `vec::get(a, j)` for each `j < vec::len(a)`. A present row
requires the consuming contract at `vec::get(row, k)` for each
`k < vec::len(row)`. Neither `None` nor an empty row needs evidence
about a `Cleanup` value. Quantify `k` and the inner `z: Box<V>` outside the
match because each arm needs a Boolean value. Keep the row length
inside `Some`, where the row is in scope. A contract can name the whole
operation instead, as in `groups`.

In `packed_row`, `observe` exposes the box inside a `Value` while
leaving the owner folded. The fact `before_move` records readiness
and separation from both local vector slots before the first push.
Each `push` moves its input intact.
Use the preserved contents to prove readiness at the live index.
Fold the option around the current row before moving it into the
outer vector. In `recover_row`,
`remove(0)` transfers the entire first slot to the result. Its row may
contain `Pending`. The proof shows that the only remaining slot is `None`.

An enum's by-value consuming contract can state `consumes` for its own type
resource or use the default transfer. Its `requires` clauses give the
conditions to prove at each live value. Its own proof checks all
postconditions. If the type resource is empty, add `ensures true;` to
give the method a body-safety claim. A separately owned memory location
needs an explicit memory contract. A collection cannot supply that
permission on behalf of an element. A [consuming record](#consuming-a-record-through-a-generic-operation)
receives its field resources and storage implicitly.

### Generic destructor effects

Prove a generic function once, with the type parameter abstract. At an
explicit `drop(x)`, an overwrite or scope exit, prove the preconditions
of the selected function for the current value. For abstract `T` this is
[`mem::drop<T>`](library/index.md#memdropt). It consumes `T(x)` and
requires `Destruct::ready<T>(x)`. Possessing the resource alone proves
nothing about readiness. The [contract for `discard<T>`](https://github.com/clicklang/click/blob/master/design/charon-trial/destructor-effects/values.click)
states both `consumes T(x);` and `requires Destruct::ready<T>(x);`.

`ready` is a [predicate member](language/grammar.md#declared-bounds) of
the library's [`Destruct<T>` bound](https://github.com/clicklang/click/blob/master/library/rust/destruct.click).
Rust supplies this bound implicitly for a program type parameter. Its
predicate is opaque in the generic proof. Use an explicit type argument
to select the nominal Rust owner in a program contract. A Click theorem
in the same sidecar declares its own `T: Destruct` bound and can infer
the type argument from the value. Callers receive exactly the declared
contract specialized at the supplied types. A scalar or `Copy` type
needs no readiness proof. For a known owner the operation expands to
the value preconditions of its consuming contract, including those of
the active children described [above](#dropping-owned-elements).
Rust selects the consuming method while the receiver still has its
source type. Click checks the argument even when the method has no
value preconditions. For example, `Destruct::ready<u32>(false)` is a
type error. The predicate uses the same parsed clauses as a
[`requires(f)` binding](language/grammar.md#declared-bounds). The
predicate transfers no resources and grants no memory access. A consuming
method needing permissions beyond its receiver needs an explicit memory
contract. Rust supplies `Destruct` evidence in a sidecar. A pure Click
module can declare a [conditional instance](language/grammar.md#conditional-instances)
for a logical datatype and forward the payload's bound.

An imported `discard<T>` can use the same two clauses. At
`discard<Vec<Option<Cleanup<U>>>>` the caller supplies the actual type.
Click resolves the consuming contracts for the vector and `Cleanup<U>`
from the linked declarations. The generic interface need not name
`Cleanup` or duplicate either contract. Requesting `verify` for the
helper adds its own proof and leaves the caller's readiness obligation
in place.

The two clauses specialize independently. At `T = u32`, `consumes T(x)`
transfers nothing. At an enum with no owned fields but a guarded destructor,
it still transfers nothing and the caller must prove the guard for `x`.

In the [Rust source](https://github.com/clicklang/click/blob/master/design/charon-trial/destructor-effects/values.rs)
and [proof](https://github.com/clicklang/click/blob/master/design/charon-trial/destructor-effects/values.click),
`Cleanup<T>::Pending` panics on drop. For `Cleanup<T>::Ready(p)`,
the `Drop::drop` contract requires and preserves `Destruct::ready<T>(*p)`.
The consuming method uses that postcondition to destroy the boxed value.
A caller only needs readiness of the actual payload.

| Call | Caller obligation |
| --- | --- |
| `pass(v)` | Transfer the vector. The result owns it, even if it contains a pending value. |
| `swap(a, b)` | Provide the two initialized mutable places. Either can hold pending values. |
| `discard(v)` | Transfer the vector and establish the full consuming precondition at each live `Some(x)`. |
| `keep_first(b, a)` | Provide the consuming precondition for `a` alone. The result is `b`. |
| `choose(a, b, keep_b)` | If `keep_b` holds, prove readiness of `a`. Otherwise prove readiness of `b`. |

`clear` spells out the live-index and variant conditions for
`Vec<Option<Cleanup<T>>>`. `select` uses the equivalent
`Destruct::ready<Vec<Option<destructor_effects::Cleanup<T>>>>(a)`.
`Option::unwrap_or` and `Result::unwrap_or` likewise require readiness
of the fallback only on the branch that discards it. On `Err(e)`,
`Result::unwrap_or` requires readiness of `e` and returns the fallback.
Callers use the written preconditions even when the body is available.
Omitting one from `discard` fails when checking its own body. Adding
one to `pass` obligates its callers even though the body only moves `x`.

A by-value record combines the requirements of its fields. In
`clear_wrapper` the first `step()` enters the function before matching
`v.field`. The move into the argument slot copies the record. Separate
the slot from the live box and use the copy's footprint to show that
`*b == old(*b)`. This preserves the payload's readiness through the move.

## Borrow and proof boundary

rustc establishes source type and borrow legality, and Click trusts it: the
importer admits only safe Rust (it refuses `unsafe` functions, unsafe calls and
raw pointers other than a `Box`'s), so every imported function's borrows have
already been checked. Click checks the functional contract and the memory
access obligations of the extracted execution. Borrowing a slot gives no
permission to free its storage. A mutable borrower can replace the value
in the slot and drop what the old value owned.

A reference parameter's type grants access to its referent and any
[type resource](#type-resources) of the value it holds. An explicit resource
clause for the parameter replaces these [defaults](#signatures-in-rust-syntax).
At a call, the caller lends what the callee's contract names. The callee
cannot write to other storage the caller keeps.

Inside a body, a reference is the address of the place it borrows: `&mut x`
and `&x` are pointers to `x`'s storage, a reborrow `&mut *r` is the same
pointer, and reads and writes through any of them are reads and writes of that
storage. Writes through a child are observed through its parent. A reborrow
can stay live across a call
(`design/charon-trial/gate-fixtures/reference-across-call`).
Rustc checks when the parent may be reused. For a [vector element](#vec-values),
Click also tracks the last use on each path so the library's expiry
contract can return the slot to the vector. A [returned
element](#returning-a-borrowed-element) transfers this obligation to
the caller. A live loan cannot cross a loop header.

The trusted boundary includes the pinned compiler, exporter, semantic artifact,
and its translator. The lock detects stale or changed inputs; it is not an
attestation against somebody deliberately replacing the artifact and its lock.
Tests distinguish invalid Rust rejected by rustc from false functional claims
rejected by Click, and check the ordinary CLI and proof expansion path.

### Scalar recursion

A scalar recursive function can declare `decreases n;` for an integer
parameter. The measure is checked at each recursive call, using the value
of the argument even when checked Rust arithmetic introduces a MIR temporary.
The next measure must be nonnegative and strictly smaller. An unchanged
argument is refused. This uses the same call-ranked expression measure for
`i32` and `i64` parameters.

A call through a trait method's interface may execute any implementation of
it, and a call of a generic function's instance, `ping::<u32>(0)`, executes the
generic function. Recursion through either is refused, since no measure ranks
such a call: an implementation of `Shape::area` that calls `total(self)`, where
`total` calls `area` through its bound, has no termination evidence. The check
follows the interface and not the receiver, so an implementation that calls the
same interface on another type's value is refused too. A function pointer the
reached body calls may run any function whose address the crate takes, so
`fn run(x: i32) -> i32 { go(x, run, x) }` is refused when the generic `go`
calls its `f: fn(i32) -> i32`.

`tests/fixtures/rust-verification/recursive-countdown/r.click` verifies the
unchanged `countdown(n - 1)` functions at both widths;
`tests/rust_import.rs::rust_recursive_countdown_refuses_unchanged_argument`
keeps the negative control.

The importer profile retains historical opaque identity tags in its manifest
and existing project locks. Those tags are compatibility data. Renaming
verifier implementation types or documentation does not change the frontend semantic profile. Program
source files remain covered by their import-lock digests and require an
explicit lock refresh when changed.
