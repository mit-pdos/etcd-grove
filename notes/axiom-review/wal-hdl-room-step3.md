# wal-hdl-room step 3: are the axioms that mention WalA / walHdl the same or weaker after the change?

Reviewer: a fresh, read-only reviewer for etcd-grove-03, 2026-12-06. Branch `wal-hdl-room/2026-12-06` (head 37fc13dde0),
compared with 13609ff3b3. No builds were run.

## What changed, after unfolding
- `WalA` gained `satM : Nonempty (FsStepSat (NoFileMax Sio) (S := ext))`. `WalH extends WalA`.
- `walHdl Sio …`'s covered arm: old `walOpenWFR … walFreshRoom i` (WFI plus a tail-room bound), new
  `⌜Nonempty (FsStepSat (NoFileMax Sio))⌝ ∗ walOpenWFI … i`.
- The axioms reach `walHdl` only through `storage.walOpen h q` (WalRecs.lean), defined as
  `letI := h.ext; … walOpenWS h.Sio … ∗ …`. That unfolds to `walShPers`, then to `inv walShN (walShInv …)`, then to
  `walHdl h.Sio …`. So `walHdl`'s pure `FsStepSat (NoFileMax h.Sio)` is at `h.ext`, which is exactly the semantics
  and `Sio` of `h.satM`. **Wherever `walHdl` occurs, a `WalH h` whose `satM` gives the new pure conjunct is in
  scope.** Given `h.satM`, the new `walHdl` is equivalent to `walOpenWFI` (the right arm is always available).
  The old one, under `walCov h.Sio` (`h.cov`), was equivalent to `walOpenWFR … walFreshRoom` (WFI plus room).
- `walHdl` sits inside an invariant, so it occurs in both polarities wherever `walOpen` occurs: whoever opens
  the invariant now gets less (no room), and whoever closes it now owes less (no room).

## Per axiom

### bootstrap.wp_proofOne (`bootstrap.specOne`), bootstrap.wp_proofUnserved, bootstrap.wp_proof_dist
- **WalA in the precondition**: `wal.bootRes cfg`, then `memberAreasFresh`, then `∃ a : WalA, walAreaFreshA a …`
  (`_dist`: `wal.bootResLeftD`, then `memberAreasLeft`, then `∃ a : WalA, …`). This is an existential in a pre, so
  the caller must now supply `a.satM`. **Weaker.**
- **WalA and walHdl in the postcondition**: `bootOk`'s `"Hwal" ∷ wal.bootOk`, which is
  `∃ h : WalH, walOpenedH h … (∋ storage.walOpen h 1) ∗ … ∗ ∃ qp, walAreaHeld h.toWalA qp`.
  - The newly claimed `h.satM`, and `walHdl`'s pure conjunct, can be derived from the pre. A faithful proof hands on
    the pre's area: `wal.Create.specSrv`'s post gives `h.toWalA = a` (CreateSrv.lean:78), so `h.satM = a.satM`.
  - The invariant content is now WFI instead of WFI plus room. A post that holds an invariant can be produced
    whenever `walOpenWS_alloc` can be applied. It now needs `walHdl`-new, which is easier to give: WFI from
    `Create`, the pure fact from `a.satM`. The invariant's consumers are the proved WAL methods
    (`Save`, `SaveSnapshot`, `Sync`, `Close`, `ReleaseLockTo`), now proved against the new content. No axiom
    consumes it (see below).
  - The room's disappearance from the post is a weaker claim.
- **Corroboration**: `bootstrap.specOne` is implied by `bootstrap.spec` (`bootstrap.specOne_of_spec`,
  BootOneDefs.lean). `bootstrap.spec` is proved: `wp_bootstrap`, server `Link.lean:4541`. That proof depends on
  the Link's pending hypotheses (`h_wal_Create_Srv`, `h_walReopenSrv`, …) and on `[HasExt reflectExt]`, and the
  branch built green with it. So this statement, under the change, is a theorem relative to those hypotheses.
- **Verdict: same or less** (all three).

### bootstrap.wp_proofRestart (`bootstrap.specRestart`)
- The post is `bootstrapRestartContract`, a persistent ∀-quantified triple (positive). Inside it, `(a : WalA)` is
  bound by the ∀ and used in the triple's pre (`srvFilesRTA … a`, `walAreaHeld a qp`). That position is negative,
  so the caller supplies `a.satM`. **Weaker.**
- The triple's post holds `bootOkR`, which contains `wal.restartOk`: `∃ h : WalH, storage.walOpen h 1 ∗ … ∗
  walAreaHeld h.toWalA qp`. As above, `h.satM` comes from the pre's `a` (the reopen law hands `a` on), and the
  invariant content is weaker.
- **Corroboration**: `bootstrap.specRestartContract` is literally `bootstrap.specRestart`, and the server Link proves
  it (`wp_bootstrapRestartContract`, Link.lean:4570), relative to the same pending hypotheses.
- **Note on the old text**: the old post claimed the room (`walFreshRoom`) for the reopened handle. The ledger entry's
  defect says that bound is false in the model: crash cycles between `SaveSnapshot`'s sync and its size check,
  followed by the restart's `RecordSnapshotDrop` append, grow the tail without bound, and `Robust` covers every
  step bound. So the old restart axiom claimed something unprovable, possibly false, and the change removes that
  claim. **Verdict: same or less** (and it fixes a latent over-claim).

### etcd_dist.NewPeerHandler_dist.wp_proof, etcd_dist.Serve_dist.wp_proof
- `WalA`/`WalH` occur only in the precondition: `srvNetMember`, `isServerReqM`, `srvPeerServeOk`, and for Serve
  `memberUpL`/`memberUpOnL`. These carry the server's names (`γ.wal.h : WalH`) and the storage contract
  `isWalStorage st h ss`, whose persistent method triples have pre `storage.walOpen h q`. The caller supplies all
  of it. A required `satM` makes these axioms weaker.
- `walHdl` is reached only through `storage.walOpen` inside caller-supplied facts: hypotheses the axiom may use,
  that is, invariants and proved method triples. The pre's invariant content changed from (WFI plus room) to
  (satM, WFI). These two are not ordered by entailment. Could the axiom now admit a Go run it previously excluded?
  - `NewPeerHandler` does not touch the WAL: it reads fields, allocates handlers and registers mux patterns.
  - `Serve`'s handlers do not write the WAL. Only the raft node's loop and the apply thread's `SaveSnap` do, and that
    is proved code started before `Serve`.
  - Even if the axiom's code wrote the WAL, it would get `NoFileMax h.Sio` at `h.ext` (from `h.satM` in its own pre,
    and from the invariant on opening). The proved `Save`/`Sync`/`cut` specs show that no covered write fails with
    `EFBIG` under that guarantee: such a write is the excluded stall.
  - So no Go execution panics or errors at `maxBytes` that the new axiom excludes, unless it violates `NoFileMax`,
    which every `WalA` now certifies.
- **Verdict: same or less in its pre's WalA part. The invariant content's change admits no new execution**: the
  closing obligation is weaker, and what opening loses is replaced by the area's `satM`.

## Is `NoFileMax` true at every instantiation?
- A `WalA` cannot exist unless `FsStepSat (NoFileMax a.Sio)` holds at `a.ext`, so no axiom gains anything at an
  instantiation where it fails: the pre is unsatisfiable there, and the post's `satM` is copied from the pre.
- The only builder is `etcdWalArea` (lib/etcdstart/WalAreas.lean), at `etcdFsSemStall`. It is fed `etcdFsExts_satM`,
  derived by `fsStepSat_and_right` from `fsSemStall_sat` over `Fs.fsSemStall (etcdSQ ∧ NoFileMax allIo) etcdCQ`. That
  is true by construction: an offending step is a stall.
- The trust added is the 12-05 environment assumption `NoFileMax allIo` (`etcdEnvAssumption`, Frans-approved,
  memory `maxbytes-stall`), already in the top-level statements. This change adds none.
- No instantiation where it fails was found: every `WalA`, and so every `walHdl` the axioms see, carries a proof of it.

## Overall
No unsound axiom.
- All six axioms (ten occurrences) claim the same or less: `WalA.satM` is either required in a pre, or claimed in a
  post where the same area's `satM` from the pre provides it.
- The room bound was removed from the posts (weaker), and from the pre-side invariants of the etcd_dist axioms,
  where `satM` replaces it.
- For `bootstrap.wp_proofRestart`, the change removes a room claim that the ledger shows unprovable in the model.
- Two of the statements (`specOne` through `bootstrap.spec`, and `specRestart`) are proved theorems in the server
  Link, relative to its pending hypotheses, under the change.

## Minor remarks (not soundness)
- Stale docstrings still name `walOpenWFR … walFreshRoom`: `etcdserver/WalReopenLaw.lean:13-19`,
  `OpenWalDefs.lean:19`, `Spec/.../wal/WAL__Save.lean:10,100` (already listed in the START HERE).
- `wal.bootOk`'s post does not tie `h.toWalA` to the pre's area: it ties only the directory and roots. So the post's
  `h.satM` is a fresh existential claim, discharged by the faithful witness. It is not contentful: `h.ext` and its
  resources are chosen together, as for the existing `sat`/`satL`. The same pattern predates this change.
