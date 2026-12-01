# Challenge: {{TITLE}}

<!-- Template: etc/challenge-export.py fills the {{...}} fields and writes this file as the challenge's
CLAUDE.md (a plain example's challenge: notes/plain-export.md). It is identical with and without the
dsverify skill (ablation arms), so it names no skill. Fields:
  {{TITLE}}         the example's prose name (its etc/challenges/<example>.toml `title`)
  {{EXAMPLE}}       the example's name (etc/challenges/<example>.toml)
  {{GO_DIR}}        the system's Go module (`examples/dsverify/vr`)
  {{ROOT}}          the example's Lean part (`Vr`)
  {{LEAN_ROOT}}     the Go module path as a Lean tree path (`github_com/tangledbytes/go_vsr`)
  {{PROJECT}}       its Goose project (etc/goose.py)
  {{THEOREM}}       the goal theorem's name
  {{SPEC_FILE}}     the statement's file
  {{PROOF_FILE}}    the goal's file (shipped as a `sorry` stub)
  {{PROOF_MODULE}}  the goal's module
  {{FIXED_FILES}}   one "- `path`" line per file the goal fixes (the statement, the example's modules
                    in its import closure, the allowlisted axioms' modules and their vocabulary)
  {{PREMISES}}      the goal's premises (etc/challenges/<example>.toml `premises`; default "the statement
                    takes no premise")
  {{PART_ENV}}      one "- anything under ..." line per tree of the part's Spec/ and Proof/ outside the
                    agent's trees (shipped as the environment), or nothing
  {{OWNED}}         the agent's trees (challenge.conf's owned_tree= lines)
  {{GIVEN}}         the example's other modules the challenge gives (the package facts and their
                    generated initializers), one "- `path`" line each, or "- none"
  {{CHECKS}}        one "  - `command`" line per check
  {{CODE_CHANGES}}  "allowed" or "not allowed"
  {{AXIOMS_DONE}}   "Done" item 2: Lean's three axioms, and the example's allowlist by name
  {{SOURCE}}        the commit the challenge was exported from
This comment is removed by the export. -->

This directory is a self-contained verification challenge. Its goal is one Lean theorem about a Go
distributed system: **{{TITLE}}**, the example `{{EXAMPLE}}` (its Go in `{{GO_DIR}}`, its Lean in the
part `{{ROOT}}/`, under `{{ROOT}}/{Code,GeneratedProof,Spec,Proof}/{{LEAN_ROOT}}/`).

It is a plain example, not a kit: there is no kit file `etc/dsv/<kit>.py`, no `TopLevelDefs.lean`,
no `KitLibs` premise and no kitlibs-check. Everything the theorem is stated in (the deployment, the
machines' programs) is in the statement's file, and {{PREMISES}}. Where the
dsverify skill's `CHALLENGE.md` describes a kit's files, this file is what holds for this challenge.

## The goal

Prove `theorem {{THEOREM}} : {{THEOREM}}.spec` in `{{PROOF_FILE}}`. The statement,
`{{THEOREM}}.spec`, is in `{{SPEC_FILE}}`; its file header says what it means.

The goal is done when, from a clean build:
1. `lake build {{PROOF_MODULE}}` succeeds;
2. {{AXIOMS_DONE}}
3. every check below passes;
4. the files below are unchanged.

## Do not edit

The statement is fixed. Do not edit, move or shadow:
{{FIXED_FILES}}
{{PART_ENV}}- anything under `Net/`, `Robustness/`, `GooseLang/`, `examples/lib/`, `models/`, the main tree's
  `Spec/` and `Proof/`, `.lake/packages/`;
- the scripts under `etc/` (but your prophecy patches, `etc/proph-patches/{{PROJECT}}/`).

Add no `axiom`, no `sorry` on the goal's path, no `TrustedCode/` model, and no `trusted` Goose
declaration. If you believe the statement is false, say so with the evidence (a failing Go test, a
program the statement's assumptions prove safe that panics) instead of working around it.

Changes to the system's Go code under `{{GO_DIR}}`: {{CODE_CHANGES}}. Where allowed, each is a fix of a
bug the deployment's test can trigger, committed with a failing-then-passing Go test, and never a
change to the driver, the driver's model or the codec. Prophecy patches
(`etc/proph-patches/{{PROJECT}}/`) are allowed when they pass `etc/prophcheck`.

## Given

The example's other modules the challenge ships: the package facts and the initializers
`etc/gen-init.py` generates from them (`python3 etc/gen-init.py --check` keeps the generated ones equal to
its output):
{{GIVEN}}

Every other file of {{OWNED}} is yours (specs, invariants, proofs, links); the final check takes
your Lean from these trees only.

## Building and checking

There is no network. Every dependency is present and built.

- Build: `lake build <Module>` (`lake build {{PROOF_MODULE}}` for the goal).
- Check a file while editing: `etc/lean-check.py FILE` (`--goal LINE` prints the proof state).
- Axioms: a scratch file with `import {{PROOF_MODULE}}` and `#print axioms {{THEOREM}}`, run with
  `lake env lean FILE`.
- After a change to the Go or its Goose configuration: `python3 etc/goose.py --project {{PROJECT}}`,
  then `python3 etc/gen-init.py`.
- The checks (each exits 1 on failure):
{{CHECKS}}

Commit your work in this repository's git history as you go; do not push.

Exported from commit {{SOURCE}}.
