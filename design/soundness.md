# Long-term soundness

**Proposed, for the long term.** Our priority now is to verify Linux. We
want Click to work well on the C that Linux developers actually write and
compile with GCC. We can learn which guarantees matter by doing that work
before we know how to justify all of them formally.

This plan adds no work to the current verification path. We should keep
fixing false acceptances as we find them. We can defer formalizing C,
designing a certificate format, and proving a checker sound. See
[What Click trusts](../docs/concepts/trust.md) for what a verdict means today.

## A shared model of C

Eventually we want a formal semantics of C powerful enough to verify the
Linux kernel. It should define which executions a program can have and
when an operation has undefined behavior, independently of how Click
reasons about the program.

The model needs parameters for choices that vary with the target and build,
such as data layout, integer behavior, and compiler options. It also needs
to account for GNU extensions, inline assembly, and the memory ordering
guarantees Linux relies on. We can start with one concrete configuration.
We don't need to settle every question about portable ISO C first.

Consider [Linux's red-black trees](../integrations/linux-rbtree/README.md).
A node stores its parent pointer and color in one word. What has to be true
for code to mask off the low bits, convert the result back to a pointer,
and access the parent? Getting the same address back is only part of the
question. The model must also say when the resulting pointer can be used
to access the live object.

This example puts pressure on the model from both directions. If the model
forbids the idiom, we can't verify the existing code. If it promises more
than GCC preserves under optimization, a source proof may tell us too much
about the binary. We want to use the same model to state two independent
soundness results.

## From a Click certificate to a source guarantee

We need a formal meaning for Click specifications too. Given a C model,
a program, a specification, and explicit assumptions such as contracts for
external calls, we should be able to say what it means for the program to
satisfy the specification without running Click.

The goal is for Click to emit a certificate that a separate, verified
checker can accept. The theorem we want, for all inputs, is

```text
check(model, program, specification, assumptions, certificate) = true
    implies
satisfies(model, program, specification, assumptions)
```

For a partial correctness contract, this means that executions starting
in states satisfying the preconditions and respecting the assumptions
avoid undefined behavior and meet the postconditions whenever they return.
Termination would require a separate guarantee.

The checker must establish the claim about the program and specification
the user supplied. If Click accidentally drops a branch while lowering C
or weakens a postcondition, a valid proof of the resulting obligation
would be insufficient. The connection to the original inputs must itself
be checked, proved, or explicitly identified as trusted.

Click doesn't appear in the theorem. Its large Rust kernel can keep using
specialized algorithms to find proofs. A certificate could cite a rule
that a write preserves a fact, for example, and supply evidence that the
written bytes are disjoint from the bytes the fact depends on. We could
prove the rule sound once and leave the algorithm that finds this evidence
entirely up to Click.

Rattle might be a good language for the model, checker, and soundness
proof. This approach leaves us free to decide later whether rewriting any
of Click in Rattle would be worthwhile. Independent checking could run
separately from ordinary verification.

## From a source guarantee to a Linux binary

The second result we want is that GCC implements the chosen C model for
the target and build options in use. One route is a compiler correctness
proof. Another is *translation validation*. For a particular build, prove
that the machine code GCC produced refines the source program under that
model. This lets us tackle one compilation at a time, even if proving a
general theorem about GCC remains out of reach.

The proof has to relate machine states and observations to their C
counterparts. For example, a compiled access through the recovered parent
pointer must correspond to an access to the right object. The build must
also match the source inputs and configuration covered by the certificate.
The [pinned rbtree compilation](../integrations/linux-rbtree/README.md)
already records inputs that help identify such a build.

When both results hold under compatible assumptions, we can transfer
properties preserved by that refinement to the binary. Until then, we can
make progress on either result independently and say exactly which part
of the argument we still trust.
