---
name: spec
description: Design a spec in this repository — write one for a Go function or package API that has none, or improve an existing one (a Hoare triple, or the predicates and laws a package exports), including the vocabulary it is written in; or review one without changing it. Use when asked to write, design, improve, review, critique or fix a spec.
---

# Designing specs

**Goal:** the spec of the target is the best contract its clients can have: sound (true of the Go
code), complete (sufficient for every caller), local (about its function's footprint only), as
strong as the code allows, stated in abstract terms, with the laws its clients need. Start from
whatever exists, including nothing. How to get there is up to you.

**Read first**, before writing anything:

- `PRINCIPLES.md`: what makes a good spec here — the judgments the code and the proofs cannot decide
  for you, each pointing to where it was learned.
- `examples/README.md`: the index of specs the user reviewed, each from its first version through the
  user's critiques to the spec after them. They are the ground truth; open the ones whose kind or
  principles match your target (and those the principles you rely on point to), not all of them.

**Invariant first.** For every invariant, predicate or ghost protocol the spec introduces or
relies on (an object's representation, a lock's or a store's invariant, a handover between owners),
write first the one fact that is true in every phase of the object, then prove each step preserves
it. A design that reads "the object is in one of N states" and makes every client case-split on the
states is the wrong shape: the states usually record where an exclusive resource sits, not
different facts. Keep exclusive resources in one fixed owner, give code persistent handles and the
owner's laws, and justify any state that survives by the fact it alone makes true (`PRINCIPLES.md`, "Invariant first").
This applies to designs on paper as much as to Lean: a plan or a ledger entry proposing a cell with
arms is reviewed against it before any edit.

**A second opinion.** The author misses what it wrote (a vacuous disjunct the author had written
itself survived the author's own review). For an outside reading, spawn the `spec-reviewer` agent
(read-only) on the target, its Go code and its callers, without your conclusions. After a repair,
ask it again: repairs introduce defects.

**Iterating with the user:** keep the current candidate, in full (every premise, conjunct and new
definition, with a header listing its changes), in a scratch file outside the repository (never
committed), and point to it: no abbreviated sketch in chat.

**The user's feedback teaches the skill.** A critique of a spec becomes a principle in
`PRINCIPLES.md` (or sharpens one), stated so it reads without this conversation, with a pointer to
where it was learned; and a spec the user approves becomes an example in `examples/` (the first
version, each critique with what it changed, the approved spec; one sitting to read), with a row in
`examples/README.md`. Only specs the user reviewed go in `examples/`.

**Repository policy** (not a sequence; what must hold when you are done):

- **Ask before changing a trusted statement**: an exported or linked result (CLAUDE.md, "Trust
  base"), a premise of one, or anything that changes the trust base. Present the proposed statement
  and why.
- **A new premise or new client-owned ghost state on a spec that has clients is the user's
  decision**, even inside a candidate under review: present it on its own, the old and new statement
  side by side, with the alternatives; never only as a line in a round's summary (raft's
  `node.Propose`, 2026-10-29). Put to the user only what is theirs, and say which spec it changes
  and how: a request to another track is not a decision, and an alternative resting on a claim
  not checked in the code is not ready to offer (the etcd3 store, 2026-11-01: a "decision" that
  changed no spec; a revision bound "etcd can supply at the commit" that it could not).
- The trust base does not grow without that approval (no new axiom, `sorry`, or weaker check), and
  nothing verified becomes unverified (`etc/verified-code.py`).
- CLAUDE.md's rules hold: layout, modules, "Package APIs" (seal with `@[no_expose]` and add laws;
  don't unseal), generated files only through their scripts, issues found in the Go code go to
  `issues/`, no Perennial changes for one proof.
- A changed spec is done when `lake build`, `etc/tcb-report.py --check` (and the collections),
  and `etc/api-check.py` pass, and a note in `notes/decisions.md` says what the spec was and why it
  changed.
