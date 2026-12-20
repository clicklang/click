# Running Click on untrusted projects

The design rule for every `click` command is **never execute code supplied by
the project**. Treat proofs, source files, configuration and captures as data.
A command may use trusted tools selected by the installation. A project must
never get to choose executable code through a setting, extension, compiler
argument or automatic refresh. No command-line flag can waive this rule.

## Trust boundary

The reviewer controls the Click installation, system tools, environment,
tool search directories and CI job. Keep all of them outside the submitted
checkout. An absolute path is only as trustworthy as its contents. Use
`CLICK_NO_VERSION_DISPATCH=1` to keep a CI job on the chosen binary. Otherwise
a project pin can select a version already installed beneath Click home.
Install only versions you trust.

- Explicit capture and automatic refresh use the same checks. C selects
  one of two system GCC profiles and a restricted environment. C and C++
  accept only the documented [compiler arguments](../reference/cli/capture.md).
  A separate option value or translation unit name cannot be an option or
  response file. C++ and Rust use installed frontends or absolute development
  overrides set by the reviewer.
- A Rust manifest unit requires a separate Cargo build. A missing or stale
  capture cannot cause Click to launch Cargo. Proof tactics operate on the
  proof state and have no command execution facility.
- Incremental commands read Git blobs and index data without asking Git to
  perform worktree conversions. Git and curl are selected only from absolute
  search directories. The installer ignores curl configuration files.

Click still parses untrusted data and can invoke trusted native tools.
Compiler defects, resource exhaustion and filesystem access remain concerns.
Click provides no general filesystem or network sandbox.

## Reviewing a contribution in CI

Use a trusted, pinned Click installation and a clean worker with no secrets.
Keep tool selection and the CI job definition under the reviewer's control.
Restrict filesystem and network access, impose resource limits and run
`click verify --locked` on the submitted sidecar. Require a missing or stale
capture to fail the job. Never fall back to a build in the same worker.

Check the [assumptions behind the proof](trust.md) separately. A capture
hash detects a changed input relative to the submitted lock. A contributor
can replace both. To establish that the captured program corresponds to the
change, reproduce the capture in an isolated build job or require provenance
from a trusted builder. Review imported contracts and the selected claims.

## Building a project

Commands that run project code belong to separate build tools. The separate
`cargo click capture` command has the trust requirements of a Cargo build.
Only invoke it where building that checkout is acceptable. A build script
or procedural macro may execute on the host. Any code it generates in the
verified crate is subject to the same checks as handwritten code when
reached. Installing a build tool grants no permission to invoke it during
verification.
