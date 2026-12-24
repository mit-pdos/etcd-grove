/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt's WAL3 helper; branch `robust-m4-bt-wal2/2026-12-09`, not for landing).**
`wal.ValidSnapshotEntries` reading the WAL through lent rows (`srvFilesLent`), as `RestartWalOpenLent.lean`'s
`.wp_filesLent` forms do for `Open`/`ReadAll`/`Repair`:

- `wal.ValidSnapshotEntries.wp_filesLent`: the generic lens (any `Ph`, `Wt`, `RowsT`, `RowsP`, a phase `o` whose rows
  hold the WAL, `walRowUnl`), code's `walFilesH` and the area's share: the spec's post verbatim (`vseOutL`: an error,
  the files' valid pairs, or the torn arm), the state read a WAL with `P`, the witness back at `o`. The update
  is `walRowUnl_auNcRepair`'s (committed unchanged).
- **Finding (round 2, (b))**: `bootRestartS.backend.law` (`specRestartAtM true (bootFwL …)`) is not provable as
  stated. (1) `bootFwL` ignores the files form's `id cid σ Hs`, which `specFilesAt`/`specRestartAtM` quantify: the
  success post `walNewestPair snaps = some (basePair σ)` would hold for every `σ`. (2) `nt = true` refutes
  `ValidSnapshotEntries`' torn arm, which needs `□ (walTornI a.dir iw -∗ False)`; the store's closed rows
  (`walClosedK`, from `walRepC`'s saved arm) do not carry it, and a crash can tear (`walFilesRT`).
- (lead's decision (1)) `bootFwL` (BootRestartG.lean) now pins the lens's `a id cid σ Hs`.
- (lead's decision (2), round 2b: `nt = false`) The store's closed rows may be torn (a crash tears the tail), so the
  files form is `nt = false`: `bootFwT` (the pinned files with `walTornI` of the phase's incarnation), `Ph` the
  snapshot directory's bare handle, the revival's token `snapSaved γd`.
  * `wal.ValidSnapshotEntries.tornLawL.law`: the lent analogue of the server's `?` law
    `wal.ValidSnapshotEntries.tornLaw` (OPEN: a hypothesis, SCAFFOLD.md "M4 Bt-WAL3").
  * `specFilesAt_lentT` (over the lens), `specFilesAt_storeR` (the store), `bootRestartG.backend_ofS`
    (`specRestartAtM false` at the store's forms; `recoverSnapshot.wp_proofAtM`/`bootstrapBackend.wp_proofRestartAtM`
    as hypotheses, composed by `backend_compose`).
  * `bootRestartG.tornTail_storeR`: CORE's `tornTail.law` at the store, PROVED (`openWALFromSnapshot.wp_storeR` and
    `walFilesFacts_base_read`: `bootstrapWALFromSnapshot` does not return at a pair other than the base).

Defs tier: callee specs are hypotheses.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartLens
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section vse
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

instance walSnapsAt_persistentR (ps : List Loc) (snaps : List (w64 × w64)) :
    Persistent (walSnapsAt (GF := GF) ps snaps) := by unfold walSnapsAt; infer_instance

/-- **`ValidSnapshotEntries`' result** (`wal.ValidSnapshotEntries.spec`'s post, word for word) at the state `o` read. -/
def vseOutL [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] (dir : GoString) (ic : Nat)
    (o : Option WalDur) (sl : GoSlice) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
        (walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨
         WalFs.walTornI dir ic ∗ ∃ (H0 : List (WalOpG WalEnt)) (os : WalHist), WalFs.walPreH dir H0 ∗
           ⌜(os = [] ∨ walNzH d.H <+: walNzH H0) ∧
             ∀ o ∈ os, TornOp o ∧ ∃ q ∈ (walNzH H0).drop (walNzH d.H).length, ∃ A B, H0 = A ++ q :: B ∧
               walNzH d.H <+: walNzH A ∧ walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM)⌝ ∗
           walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut)))

/-- `vseOutL` with `Er` of the error (`wal.ValidSnapshotEntries.specErr`'s post; p2-su-err). -/
def vseOutLErr (Er : GoInterface → IProp GF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] (dir : GoString) (ic : Nat)
    (o : Option WalDur) (sl : GoSlice) (err : GoInterface) : IProp GF :=
  iprop(Er err ∨ ⌜err = GoInterface.nil⌝ ∗ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
        (walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨
         WalFs.walTornI dir ic ∗ ∃ (H0 : List (WalOpG WalEnt)) (os : WalHist), WalFs.walPreH dir H0 ∗
           ⌜(os = [] ∨ walNzH d.H <+: walNzH H0) ∧
             ∀ o ∈ os, TornOp o ∧ ∃ q ∈ (walNzH H0).drop (walNzH d.H).length, ∃ A B, H0 = A ++ q :: B ∧
               walNzH d.H <+: walNzH A ∧ walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM)⌝ ∗
           walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut)))

theorem vseOutL_of_err [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] (dir : GoString) (ic : Nat)
    (o : Option WalDur) (sl : GoSlice) (err : GoInterface) :
    vseOutLErr (GF := GF) errNe dir ic o sl err ⊢ vseOutL dir ic o sl err := by
  unfold vseOutLErr vseOutL
  iintro (H | ⟨-, H⟩)
  · ileft; iexact H
  · iright; iexact H

/-- `wal.ValidSnapshotEntries.wp_filesLent` for any predicate of the error (p2-su-err). -/
theorem wal.ValidSnapshotEntries.wp_filesLentErr (Er : GoInterface → IProp GF)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := GF) walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (lg : Loc) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (qp : Qp) (o : Ph)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) (hpf : Fs.PathFits a.dir)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowUnl RowsT a iw P o) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walFilesH a ∗ walAreaHeld a qp ∗ Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walFilesH a ∗ walAreaHeld a qp ∗ Wt o ∗
        ∃ x : Option WalDur, ⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗ vseOutLErr Er a.dir iw x sl err }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Hfh, Harea, Hw, #Hlent⟩ HΦ
  iunfold walFilesH at Hfh
  icases Hfh with ⟨Htok, Hcp1⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  ihave Hau := walRowUnl_auNcRepair Nk Wt RowsT RowsP a iw P o hNk hrow $$ Hlent Hw
  wp_apply (hVSE lg a.R a.jr a.r a.dir go!"wal" qp
      (fun x => iprop(⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗ Wt o)) iw hia hnm hca hpf)
    $$ [Hpath Hres Hcp Htok Hau] as %sl %err ⟨Hpath, Hres, Hcp, Htok, %x, ⟨%hx, Hw⟩, Hr⟩
  · iframe; iframe #
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  iapply HΦ
  isplitl [Htok Hcp1]
  · iunfold walFilesH; iframe Htok Hcp1
  isplitl [Hpath Hres Hcp2]
  · iunfold walAreaHeld
    iframe; iframe #
    try (ipureintro; exact har)
  iframe Hw
  iexists x
  isplitr
  · ipureintro; exact hx
  iunfold vseOutLErr
  iexact Hr

/-- **`ValidSnapshotEntries(lg, a.dir)` through lent rows**: the plain pre with code's `walFilesH` and the area's share,
the witness at a phase `o` whose rows hold the WAL (`walRowUnl`) and `srvFilesLent`; the post: both back, the witness
at `o`, and the spec's result at the state read, a WAL with `P`. -/
theorem wal.ValidSnapshotEntries.wp_filesLent
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (lg : Loc) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (qp : Qp) (o : Ph)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) (hpf : Fs.PathFits a.dir)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask) (hrow : walRowUnl RowsT a iw P o) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walFilesH a ∗ walAreaHeld a qp ∗ Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walFilesH a ∗ walAreaHeld a qp ∗ Wt o ∗
        ∃ x : Option WalDur, ⌜∃ d : WalDur, x = some d ∧ P d⌝ ∗ vseOutL a.dir iw x sl err }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ Hpre HΦ
  wp_apply (wal.ValidSnapshotEntries.wp_filesLentErr errNe (by intros; exact wal.ValidSnapshotEntries.specErr_errNe hVSE)
    Nk Wt RowsT RowsP lg a iw P qp o hia hca hpf hNk hrow) $$ Hpre as %sl %err ⟨H1, H2, H3, %x, %hx, Hr⟩
  iapply HΦ
  iframe H1 H2 H3
  iexists x
  isplitr
  · ipureintro; exact hx
  iapply vseOutL_of_err $$ Hr

end vse

/-! ## The `nt = true` files form over the lens, pinned -/

/-! ## The torn law over lent rows and the `nt = false` files form, pinned -/

section pinned
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`ValidSnapshotEntries`' torn law over lent rows** (OPEN law: a hypothesis, never an axiom; SCAFFOLD.md
"M4 Bt-WAL3"). The lent analogue, clause for clause, of the server's `?` law `wal.ValidSnapshotEntries.tornLaw`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/ValidSnapshotEntriesTorn.lean`: a hypothesis of the server's `Link`,
reviewed in `notes/axiom-review/tornlaw-vse.md`), with the restart's files `walFilesRT a id cid σ Hs` replaced by the
same files held through a lens: code's `walFilesH a`, the witness `Wt o` and `srvFilesLent`, whose rows at `o` read a
WAL at the incarnation `iw` with `walFilesRT`'s facts (`walRowUnl … (walFilesFactsC id cid σ Hs ∧ d.cut = 0 ∧
d.pur = 0)`). The same claim: the newest valid snapshot pair is the base pair, or the incarnation is torn
(`walTornI a.dir iw`, `walFilesTorn`'s) and the newest pair `s` above the base has its `.snap.db` saved in the member's
snapshot directory (`snapSaved γd s.1`) or is at most the opened backend's index. Why it holds, as the main law's
docstring says: etcd's write order, rafthttp's `SaveDBFrom` (the `.snap.db`) before raft's `SaveSnap` (the WAL's
snapshot record), the apply thread's `KV().Commit()` before `CreateSnapshot`/`SaveSnap`, and `ReleaseSnapDBs` removing
only `.snap.db`s below a synced snapshot's index; its redesign is `notes/vse-torn-post.md`. -/
abbrev wal.ValidSnapshotEntries.tornLawL.law : Prop :=
  ∀ [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (o : Ph) (lg : Loc) (a : WalA GF) (iw : Nat) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (dd : GoString) (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
  a.dir = srvWalDirOf dd → WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  (↑Nk : CoPset) ⊆ WalFs.walAuMask →
  walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) o →
  (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      walFilesH a ∗ Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walAreaHeld a qp ∗ bootMetaAt γA γB P bl be ∗
      snapDirInvB (config.snapDirOf dd) γd img Rm }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗ walFilesH a ∗ Wt o ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗ ⌜snaps ≠ []⌝ ∗
         (⌜walNewestPair snaps = some (basePair σ)⌝ ∨
          ∃ s : w64 × w64, ⌜walNewestPair snaps = some s ∧ uint.Z σ.base.index' < uint.Z s.1⌝ ∗
            WalFs.walTornI a.dir iw ∗ (snapSaved γd s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }})

/-- **The torn files form over the lens, pinned** (`specRestartAtM`'s `FwT` at `nt = false`): `bootFwL`'s pinned
lent files with the incarnation `iw` torn (`walTornI`, persistent), as `walFilesTorn` is `walFilesRT` with it. -/
def bootFwT {Ph : Type} (Wt : Ph → IProp GF) (Sl : IProp GF) (o0 : Ph) (a0 : WalA GF) (id0 cid0 : w64)
    (σ0 : StorContents) (Hs0 : WalHist) (iw : Nat) :
    WalA GF → w64 → w64 → StorContents → WalHist → IProp GF :=
  fun a id cid σ Hs => letI := a0.ext; letI := a0.semOk; letI := a0.has; letI := a0.W
    iprop(bootFwL Wt Sl o0 a0 id0 cid0 σ0 Hs0 iprop(True) a id cid σ Hs ∗ WalFs.walTornI a0.dir iw)

/-- **`specFilesAt false` at the pinned `bootFwL`/`bootFwT` over the lens** (`specFilesAt_T`'s lent analogue): from
the lent torn law `hT`, the lens's `hlent` and its read fact `hrow` at `o0`; `Ph` the snapshot directory's bare handle,
the revival's token `snapSaved γd`. -/
theorem wal.ValidSnapshotEntries.specFilesAt_lentT
    (hT : wal.ValidSnapshotEntries.tornLawL.law (GF := GF) (hG := hG))
    {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF)
    [Persistent Sl] (o0 : Ph) (a0 : WalA GF) (id0 cid0 : w64) (σ0 : StorContents) (Hs0 : WalHist) (iw : Nat)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowUnl RowsT a0 iw (fun d => walFilesFactsC id0 cid0 σ0 Hs0 d ∧ d.cut = 0 ∧ d.pur = 0) o0)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) false
      (bootFwL Wt Sl o0 a0 id0 cid0 σ0 Hs0) (bootFwT Wt Sl o0 a0 id0 cid0 σ0 Hs0 iw)
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q hnt hia hca hpf
  obtain ⟨rfl, hdir⟩ := hnt rfl
  simp only [↓reduceIte]
  iintro %Φ ⟨#Hpkg, #Hzap, Hf, HQ, Harea, #Hph, #Hbm⟩ HΦ
  iunfold bootFwL at Hf
  icases Hf with ⟨%hp, Hw, #HSl, Hfh⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
  ihave #Hl := hlent $$ HSl
  wp_apply (hT Nk Wt RowsT RowsP o0 lg a iw id cid σ Hs qp dd γA γB P bl be γd img Rm hdir hia hca hpf hNk hrow)
    $$ [Hfh Harea Hw] as %sl %err ⟨Harea, Hfh, Hw, Hr⟩
  · iframe; iframe #
  iapply HΦ
  iframe Harea HQ
  ihave Hf : bootFwL Wt Sl o0 a id cid σ Hs Q a id cid σ Hs $$ [Hw Hfh]
  · iunfold bootFwL
    iframe Hw HSl Hfh
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  icases Hr with (%hne | ⟨%ps, %snaps, #Hsl, #Hsn, %hsne, Hr⟩)
  · ileft
    isplitr
    · ipureintro; exact hne
    iexact Hf
  iright
  iexists ps, snaps
  iframe Hsl Hsn
  isplitr
  · ipureintro; exact hsne
  icases Hr with (%hb | ⟨%s, %hs, #Ht, Htk⟩)
  · ileft
    isplitr
    · ipureintro; exact hb
    iexact Hf
  · iright
    iexists s
    isplitr
    · ipureintro; exact ⟨by trivial, hs.1, hs.2⟩
    isplitl [Hf]
    · iunfold bootFwT
      iunfold bootFwL
      iunfold bootFwL at Hf
      iframe Hf Ht
    iexact Htk

/-- **The restart store's instance** of `specFilesAt_lentT`: the lens of `bootRestartG.lens_storeR` (code's witness
with the run's keep slot's quarter, `walRWQ`: S0 reshape R3; the rows `walClosedRowsX a X`, `Sl :=` the store and the area's invariants), at the undropped phase `o` and
its history's read `σ`; the pins are `o.ic` and `o.Hs`, the torn incarnation `o.iw`. -/
theorem wal.ValidSnapshotEntries.specFilesAt_storeR
    (hT : wal.ValidSnapshotEntries.tornLawL.law (GF := GF) (hG := hG))
    (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) false
      (bootFwL (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs)
      (bootFwT (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) := by
  exact wal.ValidSnapshotEntries.specFilesAt_lentT (GF := GF) (hG := hG) hT walStoreN (walRWQ γw γk γhw)
    (walClosedRowsX a X) (fun _ => iprop(True))
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
      walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw
    (by iintro ⟨#Hst, -⟩; iapply walStoreR_lentQ a X γw γk γhw γnm γds tok $$ Hst)
    walStoreN_sub_walAuMask (walClosedRowsX_unlF a X o σ hdr hσ) γd img Rm

/-- `recoverSnapshot`'s and `bootstrapBackend`'s laws composed at a files form. -/
theorem bootRestartG.backend_compose [MemStorReg GF] (nt : Bool)
    {Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF}
    {FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF} {Phd : GoString → IProp GF}
    {Tk : w64 → IProp GF}
    (hRS : ∀ Fw FwT Phd Tk, wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) nt Fw FwT Phd Tk →
      recoverSnapshot.specAtM (GF := GF) (hG := hG) nt Fw FwT Phd Tk)
    (hBB : ∀ Fw FwT Phd Tk, recoverSnapshot.specAtM (GF := GF) (hG := hG) nt Fw FwT Phd Tk →
      bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt Fw FwT Phd Tk)
    (h : wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) nt Fw FwT Phd Tk) :
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt Fw FwT Phd Tk :=
  hBB _ _ _ _ (hRS _ _ _ _ h)

/-- **`bootstrapBackend`'s restart arm at the store's pinned files forms** (`bootRestartS.backend.law`'s instance,
`nt = false`): from the two callee laws as hypotheses (`hRS`: `recoverSnapshot.wp_proofAtM` at its callees; `hBB`:
`bootstrapBackend.wp_proofRestartAtM` at its callees) and the lent torn law. -/
theorem bootRestartG.backend_ofS [MemStorReg GF]
    (hT : wal.ValidSnapshotEntries.tornLawL.law (GF := GF) (hG := hG))
    (hRS : ∀ Fw FwT Phd Tk, wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) false Fw FwT Phd Tk →
      recoverSnapshot.specAtM (GF := GF) (hG := hG) false Fw FwT Phd Tk)
    (hBB : ∀ Fw FwT Phd Tk, recoverSnapshot.specAtM (GF := GF) (hG := hG) false Fw FwT Phd Tk →
      bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) false Fw FwT Phd Tk)
    (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) false
      (bootFwL (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs)
      (bootFwT (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) :=
  bootRestartG.backend_compose (GF := GF) (hG := hG) false
    (Fw := bootFwL (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs)
    (FwT := bootFwT (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
    (Phd := fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (Tk := snapSaved γd) hRS hBB
    (wal.ValidSnapshotEntries.specFilesAt_storeR (GF := GF) (hG := hG) hT a X γw γk γhw γnm γds tok o σ hdr hσ γd img Rm)

end pinned

/-! ## The torn tail at the store -/

section tail
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

include walpb_sem raftpb_sem os_sem ioutil_sem in
/-- **The torn tail at the store** (`bootRestartG.tornTail.law` at the store's pinned forms, proved): `bootFwT`
splits into `bootFwL` and `walTornI` (persistent); and `bootstrapWALFromSnapshot` at a pair other than the files'
base does not return: its `openWALFromSnapshot` over the store (`openWALFromSnapshot.wp_storeR`, the newest-or-torn
fact by `walTornI`) returns only with `ReadAll`'s fact at that pair, which makes it the base
(`walFilesFacts_base_read`), so the code `Fatal`s first (the lent `bootstrapWALFromSnapshot.specTorn`). -/
theorem bootRestartG.tornTail_storeR [MemStorReg GF] (hC : bootRestartG.callees (GF := GF) (hG := hG))
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (hX : walDropStable X) (γw γk γhw γnm γds : GName)
    (tok : IProp GF) [Timeless tok] (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false)
    (hσ : walRead o.Hs = some σ) (hrf : walReadFacts σ) :
    bootRestartG.tornTail.law (GF := GF) (hG := hG) (walRWQ γw γk γhw)
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
        walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs
      (bootFwT (walRWQ γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw) := by
  intro inj cfg bp bb so a' id cid σ' Hs qp hU hD hN hA hCa hP hs
  constructor
  · unfold bootFwT
    iintro ⟨Hf, #Ht⟩
    iframe Hf
    iintro Hf
    iframe Hf Ht
  wp_start as ⟨#Hlg, Hbp, Hsnap, HFT, Hheld⟩
  iunfold bootFwT at HFT
  icases HFT with ⟨Hf, #Ht⟩
  iunfold bootFwL at Hf
  icases Hf with ⟨%hp, Hw, ⟨#Hst, #Hai⟩, Hfh⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  wp_apply (openWALFromSnapshot.wp_storeR hStep hC.hWALDir hC.hFatal hC.hInfo hC.hErr hC.hGI hC.hGT hC.hOpen
      hC.hReadAll hC.hWClose hC.hRepair hC.hRepairH hC.hDrop hC.hUnm a' X γw γk γhw γnm γds tok o σ' md c H m ho hdr hσ hrf
      hX cfg bb.snapshot' (DFrac.own 1) so qp hU hD hN hA hCa hP)
    $$ [Hsnap Hfh Hw Hheld] as %w %hp %esl %sp' %mp ⟨%Hsp, Hsnap, Harea, Hmp, %σr, %esL, #Hhs, #Hesl, Hents, %hr, Hpost⟩
  · iframe Hlg Hsnap Hfh Hw Hheld
    iframe #
  exfalso
  obtain ⟨d, hf, hra⟩ := hr
  apply hs
  have hb := walFilesFacts_base_read hf.1 hra
  simp only [basePair, hb]

end tail
