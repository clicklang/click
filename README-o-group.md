
## Narrowing retypes: soundness check (2026-12-10)

Operator-format probe (diff: scratchpad `opfmt-probe.diff`): about 12.1k
width-changing MachineBinary retypes narrow a wider operator to a narrower
observation (mostly UInt64 `&` → Int32 from requirement-time alignment facts).

- Audited: the `ScalarOperandKey::new` route (project_key, about 10.1k), via
  `adjust_exact_constant_equality_spelled` → `exact_constant_equalities`.
  Verdict: identity key only. The outer keys are never iterated or evaluated.
  Constants are read from the fact's own literal at its own width. Every
  width-bearing node carries its format (MachineBinary, LoadKind,
  IntegerToMachine, MachineObservation), so a narrowed key can only be
  reached from its own term. Nine exploit attempts were all refused.
- UNAUDITED key-construction sites: equality_rewrite/shared.rs:977 (338),
  kernel_term.rs:2085 (123) and fold_keys.rs:287 (105). Their readers have
  not been traced.
