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

## Follow-ups after E's review (#94 7776002453; batch B)

E approved batch A with rulings; two are implemented here (branch `p2-pinA-gate`, for batch B).

### Ruling 3: an interpretation that names another opaque

*Rule.* `interpDeps c` is the set of non-`val` opaques that `c.interp`'s value names: directly, or
through the values of definitions, transitively. The walk enters Perennial's definitions but not
Lean's, Std's, Batteries', Qq's or Iris's; it does not enter inductive types, theorems, axioms or
opaques. During the fixpoint, `c` (read as `c.interp` by some accepted witness) is banned, exactly
like a broken unit, in two cases:
- `c.interp` names an opaque `d` that is not itself read in the run as an interpretation forming a
  unit (`c.interp names the opaque d, which has no accepted interpretation`);
- the dependencies among the interpretations of the run have a cycle (`c.interp's reading is
  cyclic`): one member is banned, and the next round bans the rest through the first case.
`val` opaques (function bodies) are allowed. `interpUnit` records list `interpDeps`.

*Why this reading.* The model of a unit reads `c` as `c.interp`'s value. If that value names `d`, the
reading of `c` is only fixed once `d`'s is. Requiring `d` to be an accepted interpretation, with no
cycles, gives the composite model: read the opaques in dependency order, `d := d.interp` first. Every
axiom naming `d` holds under that reading (`d`'s unit). Every axiom naming `c` holds under
`c := c.interp[d := d.interp]`. The witnesses use no axiom about `d` (they rest only on Lean's three
axioms), so a proof about `c.interp` with `d` opaque holds for every value of `d`, `d.interp`
included. (That same parametricity argument means a dependency on an uninterpreted `d` does not
falsify `c`'s witnesses either. It only leaves `c`'s reading as undetermined as `d`'s, which is what E
asked to exclude: an interpretation leaning on an unwitnessed opaque.) A cycle (`c.interp` names `d`
and `d.interp` names `c`) has no such order, and the readings need not have a joint fixpoint
(`c := ¬d`, `d := c`), so it is refused.

*Refinement: the unit's vocabulary (for E to confirm; batch B, 2026-12-16).* The first full run with
ruling 3 rejected QuePaxa's registry table: `grpcReqModelOf.interp names the opaque
Perennial.raxos.msg.replicaMI` (likewise `grpcRepModelOf`), so 18 `dyn-cb` rows came back.
`replicaMI` (`QuePaxa/Proof/raxos/Msg.lean:232`, `opaque replicaMI : Nat → Loc`, an address tag of
protobuf's MessageInfo) is reached only through the records the table returns:
`pbProposerMessageT` → `ptPM` → `stateOk (replicaMI 0)`. The registration axioms' statements name those
same records (`grpcReqModelOf GF ProposerMessage.ty = some pbProposerMessageT`).

So `interpDeps` no longer enters a definition that occurs in the statement of some axiom of the run
naming `c`: the unit's vocabulary, per opaque, from the run's axioms. Opaques are still checked even
when the axioms name them. Why this is sound:
- The vocabulary occurs, unchanged, in the axioms' statements and so on both sides of every witness.
- A dependency of `c.interp` on `d` through such a definition `K` is a dependency the axioms
  themselves have, whatever `c` is read as. The reading adds no indeterminacy that the axioms'
  statements do not already contain.
- `c := c.interp` is then exactly as determined as the axioms' own vocabulary.
- The witnesses, being closed proofs that use no axiom about `d`, hold for every value of `d` (the
  parametricity argument above), so they hold in particular under whatever reading `d` gets.
- What stays refused:
  - an interpretation that names an uninterpreted opaque directly;
  - one that reaches it through a definition the unit's axioms do not name (`flag_Error_g6u_depdef`:
    `g6XDef` is named by no axiom naming `g6W2`);
  - cycles.

Measured with `etc/PinCheck.lean --interps` (vocabulary: every axiom of the environment naming the
opaque):
- over `QuePaxa.Proof.raxos.replica.src.PerTypeConsensus`, `grpcReqModelOf` and `grpcRepModelOf`
  without the refinement depend on `raxos.msg.replicaMI`, and with it on nothing (3 axioms name each);
- over `RegistryInterp` and both `ImplOkWitness` modules, all seven depend on nothing either way.

Selftest `clear_w3_g6vocab`, which mirrors QuePaxa: `g6Reg.interp` returns `g6Rec`, which the axiom
names; `g6Rec`'s body names `g6Tag`, which has no interpretation; accepted.

*Measured on the real interpretations* (`etc/PinCheck.lean --interps` over `RegistryInterp` and both
`ImplOkWitness` modules, 2026-12-16): all seven (`grpcReqModelOf`, `grpcRepModelOf`,
`streamReqModelOf`, `streamRepModelOf`, `prometheus.vecLabels`, `prometheus.metric.histogramOk`,
`metrics.latencyTrackerOk`) are valid, with empty `interpDeps`. No false positive.

*Selftests:*
- `flag_Error_g6u_dep`: the interpretation names `g6X`, which has no interpretation;
- `flag_Error_g6u_depdef`: the same, through a definition;
- `flag_Error_g6u_cyc1`/`cyc2`: a cycle; one of the two is rejected as cyclic;
- `clear_w3_g6dep`: names `g6Z`, whose interpretation is a unit (`clear_w3_g6z`); accepted.

### Ruling 1: axioms reaching `c` only through definitions

*Rule.* An axiom that, in a run where `c`'s interpretation is a unit, reaches `c` only through
definitions (`interpReach`) must have a valid witness in that run. Otherwise it is a finding
`interp-reach AXIOM c` of `etc/pin-check.py` (kind `interp-reach`), gated through
`etc/pin-baseline.txt` like the other kinds: shrink-only, stale lines removed by `--check --update`,
the same update guards. The Lean side only reports (`interpReach` entries with their witnesses).
Pairs come from every run's `interpUnit` records; a pair counts if any run lacks the witness.

*Why a witness, and what counts.* The witness is searched as for any axiom (`<ax>_witness`, or a
theorem of a neighbouring module). `c` does not occur syntactically in such an axiom's statement, so
a valid witness keeps `c`. It is a closed proof that uses no axiom about `c`, so it holds for every
reading of `c`, `c.interp` included. That makes it both of E's options at once: "a witness", and a
reading-independence proof (a separate `<ax>_anyReading` theorem would state the same thing). A
witness that reads `c` as `c.interp` *through* a definition is not supported: the matching would have
to δ-unfold the definitions down to `c` before substituting. This can be added if some axiom needs
it.

*No cheap syntactic check.* I found no sound syntactic or polarity check of reading-independence.
- A premise-side occurrence is not enough: `D c → Q` is refuted by a reading making `D c` true and
  `Q` false.
- A conclusion-side occurrence is not enough either.
- Only a statement in which `c` cancels out is independent, and deciding that is a proof.
So the gate requires a proof.

*Baseline.* Gating these now would fail on the known unwitnessed ones:
- `grpc.ClientConn.Invoke.wp_proof`, `grpc.Server.Serve.wp_proof` (the registries);
- `bootstrap.wp_proof{One,Restart,Unserved,_dist}`, `etcd_dist.Serve_dist.wp_proof`,
  `leasehttp.RenewHTTP.wp_proof` (`vecLabels`), as the lead lists them.

`etc/pin-check.py --seed-interp-reach` adds the current `interp-reach` findings to the baseline and
changes nothing else. It is for this rule's introduction only, with the same build guards as
`--update`, and the lead runs it on the full VM run. From then on a new one fails `--check`.

*Selftests:*
- `ireach_g6_reach`: reaches `g6P` through `g6PDef`, no witness; an `interp-reach` finding;
- `clear_g6_reachw`: the same with a witness; none.

*Opaques' types (2026-12-16, E #94 7786436695).* The reach walk (`constReach`) now also walks the
type of an `opaque` (and of an `axiom`) it meets that is not a target; before, it stopped at every
opaque. An opaque's type is all an importer knows of it, and it can carry a body:
`opaque hide : {p // p = D}` (the shape of `irreducible_def`) makes `hide.1` provably `D`, so a
statement reading `hide` constrains what `D` reaches as much as one naming `D`. The walk missed this
whenever the predicate `D` did not also appear in the reading term, e.g. a definition whose value reads
`hide` by a primitive projection (`Expr.proj`), which names neither `Subtype.val` nor its predicate.
An elaborated `hide.1` names the predicate as `Subtype.val`'s implicit argument and was already
caught. Not changed: an opaque's value (no proof unfolds it); a target opaque (an interpreted one),
still a target and not walked into; theorems (proved, so a statement holding a proof term assumes
nothing through it). An axiom's type is walked for the same reason as an opaque's (a data axiom is an
opaque without an inhabitant). Such an axiom is also in the run and checked on its own statement, but
the axiom whose statement reads it reaches `D` too. Selftest `ireach_g6_hide`: an axiom over
`g6HideP`, whose value is `Expr.proj Subtype 0 g6Hide` with `opaque g6Hide : {p // p = g6PDef}`. It
gives an `interp-reach` finding (and is in `g6P`'s `interpReach`) and failed (2 checks) before the
change.

## TODO

- Ruling 1, next steps: write witnesses for the baselined `interp-reach` axioms, or support witnesses
  that read `c` as `c.interp` through a definition (δ-unfolding in the match). Each baseline line
  goes when its axiom gets a witness or is proved.

## Not covered at batch A (E's rulings, #94 7776002453: 1 and 3 implemented above)

1. **Reaching `c` through definitions.** Gated since ruling 1 (above): `interp-reach` findings
   against the baseline.
2. **`val` opaques across witnesses.** The unit fixes one reading of each sealed opaque, but two
   witnesses of the unit may still replace the same `val` opaque (`X.impl`) by different bodies; that
   is the pre-G-6 per-axiom rule for bodies, unchanged here. Reported (`interpUnit`'s
   `valConflicts`: the `val` opaques the unit's witnesses replace by different terms), not gated.
3. **An interpretation naming other opaques.** Checked since ruling 3 (above). Before that: `c.interp`'s body may name another sealed opaque `d`
   (kept as itself). Then the witnesses under `c.interp` hold for every reading of `d` only if they
   keep `d`; if `d` is also interpreted, the readings compose (`d := d.interp` inside `c.interp`).
   Nothing checks that `c.interp` names no opaque, nor that the composite reading is coherent beyond
   that each witness is a closed theorem.
4. **The axioms of a run** are those of `.lake/tcb.json` present in the environment: the trust base
   of the results, not every axiom of the environment. An axiom no result reaches is not in the unit.
