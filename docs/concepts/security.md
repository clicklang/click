# Running Click on untrusted projects

The design rule for every `click` command is **never execute code supplied by
the project**. Treat proofs, source files, configuration and captures as data.
A command may use trusted tools selected by the installation. A project must
never get to choose executable code through a setting, extension, compiler
argument or automatic refresh. No command-line flag can waive this rule.

## Current limits

This is a design requirement. Enforcement is incomplete. In particular,
compiler-backed C capture accepts a project compiler setting. Ordinary
verification can refresh missing or stale non-Cargo inputs. Click refuses
to start Cargo for manifest units, even during automatic refresh. Do not assume an arbitrary checkout is safe to run through
these paths. Parsing untrusted inputs also carries implementation and
resource risks. Click provides no general filesystem or network sandbox.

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
