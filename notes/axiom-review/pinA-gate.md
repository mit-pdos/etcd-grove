# Pin gate G-6: shared interpretations of sealed opaques (#94 batch A, 2026-12-16)

Asked by coordinator-E, #94 7761141087 ("a per-package witness module that fixes one interpretation
of each sealed predicate, with all its axioms' witnesses proved under it, which the gate accepts as a
unit") and 7763783123 (the gRPC message registry, `grpcReqModelOf`/`grpcRepModelOf`). Implemented in
`etc/PinCheck.lean` ("Witnesses", "G-6's unit rule, per run") and `etc/pin-check.py`; selftests in
`etc/pin-tests/PinCheckTests.lean` ("G-6"). Not yet ruled on by E.

## The rule

- **Interpretation.** A non-`val` opaque `c` (a sealed predicate such as `prometheus.vecLabels`, a
  registry) has an interpretation when the environment has a definition `c.interp` (Lean name
  `Name.str c "interp"`) whose type is `c`'s, definitionally, at `c`'s universe parameters (the same
  number). A `c.interp` that is not a definition or has another type is ignored and reported
  (`interpBad`).
- **Matching.** A witness whose statement names the constant `c.interp` is matched against the
  axiom's statement with every occurrence of the constant `c` replaced by the constant `c.interp`
  (same universe levels; binders included). So in a valid witness `c` is either kept (the witness
  holds for every reading of `c`) or replaced by exactly `c.interp`, everywhere; the `val` opaques are
  holes as before. A witness replacing `c` by any other term (`fun _ => True` beside a `c.interp`)
  does not match; its report says `c replaced by a term other than its interpretation c.interp`
  (with no `c.interp`: `replaces opaques that are not function bodies`, as before).
- **Unit, per Lean run** (one environment per group of root modules, `etc/proof_roots.py`). After
  every axiom of the run is walked, for each `c` some accepted witness read as `c.interp`, every axiom
  of the run (those of `.lake/tcb.json` present in the environment) whose statement names `c`
  (`getUsedConstants`) must have a valid witness (keeping `c` or reading it as `c.interp`); its
  witness is looked for even when it has no finding to clear. If one has none, `c` is banned: every
  witness of the run reading `c` as `c.interp` is rejected (`c's interpretation is not a unit: AX has
  no valid witness`; the axiom's other candidates are tried with `c` banned). Repeated to a fixpoint
  (a rejected witness can break another opaque's unit). The `ax` records are emitted once the run's
  witnesses are decided (a `walked` line per axiom marks progress); `witnessInterps` lists the opaques
  a witness read as interpretations.
- **Across runs** (`etc/pin-check.py`): an axiom walked in several runs counts as witnessed only if
  its witness is valid in every one (`findings` keeps a walk without a valid witness).
- **Report** (informational, not gated): per interpreted opaque and run, an `interpUnit` record: the
  axioms naming it with their witnesses, whether it is a unit, and `interpReach`: the axioms of the run
  that reach `c` only through the δ-closure of definitions (their values) and inductive types (their
  constructors' types: structure fields, class fields) without naming it, with their witnesses (or
  none). `etc/pin-check.py` prints them (`-v`: every naming axiom).
- `--no-unit` (PinCheck and pin-check.py) turns the unit rule off, for comparison only.

## Soundness argument

What the gate wants of an axiom with a witness: no choice of the function table refutes it. Before
G-6 a witness could only replace `val` opaques (function bodies): it proves the axiom with those
bodies, in every instance. Replacing a sealed predicate is different: an interpretation picked for one
axiom says nothing about another axiom that also constrains the predicate, and the axioms are used
together (a predicate produced by one axiom's post is consumed by another's pre), so per-axiom
readings could each be satisfiable while the set is not.

With G-6, in one environment `E`: let `C` be the opaques read as interpretations by accepted
witnesses. For each `c ∈ C`, every axiom of `E`'s checked set that names `c` has a valid witness, each
either keeping `c` (true for every reading, in particular `c := c.interp`) or proved with `c` replaced
by `c.interp`. So every axiom naming some `c ∈ C` holds under the single reading `c := c.interp` for
all `c ∈ C` at once (a witness keeping `c'` holds for every reading of `c'`, so the readings of
different opaques do not interfere; caveat 3 for an interpretation that names another opaque), with
the `val` opaques read as the witnesses' bodies (caveat 2). Per environment is enough because a linked result's axioms are all present in its
run's environment (the run imports the result's root module), so the axioms a result rests on that
name `c` are among those the unit covers; and `etc/pin-check.py` keeps an axiom's witness only if it
is valid in every run that walked it.

## Not covered, for E to rule on

1. **Reaching `c` through definitions.** An axiom whose statement names a definition (or a
   structure, a class) whose body names `c`, but not `c` itself, is not part of the unit: its
   statement does constrain `c`, and no witness for it is required. Reported per opaque
   (`interpReach`, with whether each such axiom has a witness), not gated. Making it gating means
   requiring a witness for each, which is the stronger, clearly sound rule.
2. **`val` opaques across witnesses.** The unit fixes one reading of each sealed opaque, but two
   witnesses of the unit may still replace the same `val` opaque (`X.impl`) by different bodies; that
   is the pre-G-6 per-axiom rule for bodies, unchanged here. Reported (`interpUnit`'s
   `valConflicts`: the `val` opaques the unit's witnesses replace by different terms), not gated.
3. **An interpretation naming other opaques.** `c.interp`'s body may name another sealed opaque `d`
   (kept as itself). Then the witnesses under `c.interp` hold for every reading of `d` only if they
   keep `d`; if `d` is also interpreted, the readings compose (`d := d.interp` inside `c.interp`).
   Nothing checks that `c.interp` names no opaque, nor that the composite reading is coherent beyond
   that each witness is a closed theorem.
4. **The axioms of a run** are those of `.lake/tcb.json` present in the environment: the trust base
   of the results, not every axiom of the environment. An axiom no result reaches is not in the unit.
