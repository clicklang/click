# Keep project code out of every Click command

Soundness: not soundness. This concerns what runs on the reviewer's machine.
A valid proof alone does not establish safe handling of a submission.

## Violated invariant

Every `click` command must treat project code as data. See the
[security model](../docs/concepts/security.md). Project C compiler settings,
Cargo resolution and automatic refresh still need enforcement.

## Intended regression

In a temporary checkout, use a harmless build hook that writes a marker.
Exercise explicit capture and verification with a fresh, stale and missing
lock. Only a separately invoked build tool may create the marker.

## Acceptance criteria

- Move Cargo execution to `cargo-click`. Keep verification and other
  `click` commands independent of this tool, including after installation.
- Constrain compiler selection, flags, environment, frontend and version
  dispatch to trusted tools and data-only project settings in all languages.
  Cover direct and automatic capture and every CLI entry point.
- Keep tactics confined to proof operations. Test the boundary in CI and
  update the documented limits as each execution path is covered.
