# Soundness hunt, 2026-12-23: worker protocol

Temporary coordination file. It lives only on this branch and never goes to
`master`.

The user asked for a parallel hunt for soundness holes: ways to make Click
accept a false claim. You own one lane, named in your prompt. The coordinator
is session `session_011RV43HNHuPH2Uscyn7LTH8`.

## What counts

A finding is a complete input that `click verify` accepts (exit 0, no
`--allow-sorry`) although the claim is false. For example:

- `false`, or `0 == 1`, proved in a pure theorem, or under requirements that
  some real state satisfies;
- a contract verified for a C, C++ or Rust function that, compiled for Click's
  documented target and run on inputs meeting the contract, breaks it;
- a function verified although some allowed input reaches undefined behavior,
  or Rust code that panics where the claim says it does not;
- a termination claim verified for code that can run forever;
- an axiom, kernel standard theorem or shipped library interface that is
  false of the real operation, or that contradicts another one.

Not findings: true claims Click refuses, slowness, wording, and code that
only looks suspicious. False requirements prove anything, so check that the
requirements are satisfiable. Assumptions listed in `docs/concepts/trust.md`
or limits in `docs/reference/language/limitations.md` are not findings unless
the documented assumption is itself false. If you notice a serious defect of
another kind, mention it in your final report and move on.

## Setup

1. Read `CLAUDE.md`, `docs/concepts/trust.md`, `docs/concepts/what-click-proves.md`,
   `docs/concepts/tracing.md` and the reference pages for your lane.
2. Work on the branch named in your prompt, from current `origin/master`.
3. Build once and reuse it: `cargo build --bin click` or the profile the docs
   recommend. The machine has 4 cores and 16 GB, so run one cargo command at a
   time.
4. Keep attack files in your scratchpad, not in the repository.

## How to hunt

Alternate between two methods:

- Read the trusted code in your lane as an adversary. For each rule, write
  down the exact mathematical statement it relies on, then look for the case
  it forgets: width, sign, wraparound, overflow in the verifier's own Rust
  arithmetic, zero, empty range, null, aliasing, shadowing and capture,
  polarity, stale program point, missing side condition, one arm of a join, a
  default or `_ =>` arm that should refuse, a cache key that omits something.
- Write attacks. Start from a passing fixture in `mdtests/` near your lane and
  change it until its claim is false, then see whether Click still accepts it.
  Try combinations of features, since single features have been tested most.

Always include a control: the closest true variant must verify, so that a
refusal means Click caught the falsehood and not a syntax mistake. Where the
claim is about running code, compile and run it as evidence, with sanitizers
if useful. Compiling belongs in your scratch harness, never in a `click`
command.

An attack that is refused is a useful result. Keep a running list of the rules
you checked and the attacks that were refused, for your final report.

## When you confirm a finding

1. Reduce it to the smallest input, and find the root cause (file and line).
2. Check it still reproduces on current `origin/master`, and search open PRs
   for the same root cause.
3. Send the coordinator a message at once with `send_message`: title, root
   cause, the complete reproduction, and whether you will fix it. Then carry
   on without waiting, unless the coordinator says another lane has it.
4. Decide whether it is small. Small means a local correction of the wrong
   rule: roughly under 150 changed lines outside tests, no change to the
   documented language, no new tactic or syntax, no existing example or
   library proof that stops verifying, no scan of ambient state added to a
   fast path. When in doubt, it is large.

**Small:** fix the rule itself, not just the one input. Construct valid
proofs; do not add a produce-then-check pass. Add the false claim as an
mdtest that must fail, along with its true control. Run the focused tests for
the modules you touched, their scaling tests and `rustfmt --check` on changed
files. Then open one PR whose body gives the false claim, the cause, the fix,
and what you ran and did not run. Request auto-merge right away
(`gh api -X PUT repos/clicklang/click/pulls/N/ccr/auto_merge -f merge_method=squash`;
if the repository refuses that method, use the one it names). Subscribe to the
PR and fix it if CI fails. Do not push new work to a PR after requesting
auto-merge; the only later pushes are fixes for its own failed checks or
conflicts. Have at most one open PR at a time. While it is open, keep hunting,
and start the next fix from `origin/master` on a fresh `claude/` branch after
the first merges.

**Large:** do not fix it and do not open a PR. Do not file a GitHub issue or
add a file under `bugs/` or `roadmap/`: the coordinator asks the user first.
Include in your message the complete reproduction, the root cause, what a fix
would involve, and what it might break.

Do not edit `guide/`, weaken or delete an existing test, raise a limit, or
merge anything yourself. Leave other lanes' branches alone.

## Time

Hunt until 18:30 UTC on 2026-12-23. The user has tokens to spend, so depth is
welcome: when your first ideas run out, move to the combinations and rules you
have not checked. Stop early only if the lane is truly exhausted. After 18:30,
start no new fixes; finish or close out what is open by 19:30 UTC.

Then send the coordinator one final message of at most 60 lines: confirmed
findings with their status and PR numbers, suspicions you could not confirm,
the rules and files you examined, and what you did not get to. State plainly
what was not verified. If you found nothing, say so; that is a valid result
and better than a weak finding.
