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
- `bootFwLP`: `bootFwL` with the lens's pins (`a id cid σ Hs`) and the not-torn fact; at it
  `wal.ValidSnapshotEntries.specFilesAt_lent` (the `nt = true` files form over the lens) and
  `bootRestartG.backendP_of` (`specRestartAtM true` at `bootFwLP`, from the two callee laws
  `recoverSnapshot.wp_proofAtM`/`bootstrapBackend.wp_proofRestartAtM` take, as hypotheses).

Defs tier: callee specs are hypotheses.
-/
module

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
             ∀ o ∈ os, TornOp o ∧ ∃ o' ∈ (walNzH H0).drop (walNzH d.H).length, ∃ p,
               walOpVse o = walOpVse (normOp p o'.toM)⌝ ∗
           walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut)))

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
  iunfold vseOutL
  iexact Hr

end vse

/-! ## The `nt = true` files form over the lens, pinned -/

section pinned
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`bootFwL` pinned and not torn**: the files form at the lens's area, ids, read and history only (the pins), with
the not-torn fact at the lens's incarnation (which `nt = true` needs: `ValidSnapshotEntries`' torn arm refuted). -/
def bootFwLP {Ph : Type} (Wt : Ph → IProp GF) (Sl : IProp GF) (o0 : Ph) (a0 : WalA GF) (id0 cid0 : w64)
    (σ0 : StorContents) (Hs0 : WalHist) (iw : Nat) :
    IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF :=
  fun Q a id cid σ Hs => iprop(⌜a = a0 ∧ id = id0 ∧ cid = cid0 ∧ σ = σ0 ∧ Hs = Hs0⌝ ∗ bootFwL Wt Sl o0 Q a id cid σ Hs ∗
    (letI := a0.ext; letI := a0.semOk; letI := a0.has; letI := a0.W
     iprop(□ (WalFs.walTornI a0.dir iw -∗ False))))

/-- **`specFilesAt true` at `bootFwLP` over the lens**: from the lens's `hlent` and its read fact `hrow` at `o0` (the
files' facts at the pinned `id cid σ Hs`, nothing purged). The torn outcome is never given. -/
theorem wal.ValidSnapshotEntries.specFilesAt_lent
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF)
    [Persistent Sl] (o0 : Ph) (a0 : WalA GF) (id0 cid0 : w64) (σ0 : StorContents) (Hs0 : WalHist) (iw : Nat)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP) (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowUnl RowsT a0 iw (fun d => walFilesFactsC id0 cid0 σ0 Hs0 d ∧ d.cut = 0 ∧ d.pur = 0) o0)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Phd : GoString → IProp GF)
    (Tk : w64 → IProp GF) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) true
      (bootFwLP Wt Sl o0 a0 id0 cid0 σ0 Hs0 iw) FwT Phd Tk := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q _ hia hca hpf
  iintro %Φ ⟨#Hpkg, #Hzap, Hf, HQ, Harea, -, -⟩ HΦ
  iunfold bootFwLP at Hf
  icases Hf with ⟨%hp, Hf, #Hnt⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
  iunfold bootFwL at Hf
  icases Hf with ⟨Hw, #HSl, Hfh⟩
  ihave #Hl := hlent $$ HSl
  wp_apply (wal.ValidSnapshotEntries.wp_filesLent hVSE Nk Wt RowsT RowsP lg a iw _ qp o0 hia hca hpf hNk hrow)
    $$ [Hfh Harea Hw] as %sl %err ⟨Hfh, Harea, Hw, %x, %hx, Hr⟩
  · iframe; iframe #
  obtain ⟨d, rfl, hd⟩ := hx
  iapply HΦ
  iframe Harea HQ
  ihave Hf : bootFwLP Wt Sl o0 a id cid σ Hs iw Q a id cid σ Hs $$ [Hw Hfh]
  · iunfold bootFwLP
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    isplitl
    · iunfold bootFwL; iframe Hw HSl Hfh
    · iexact Hnt
  iunfold vseOutL at Hr
  icases Hr with (%hne | ⟨%d', %ps, %hd', #Hsl, Hs⟩)
  · ileft; iframe Hf; ipureintro; exact hne
  cases hd'
  icases Hs with (#Hsn | ⟨#Ht, -⟩)
  rotate_left
  · iexfalso; iapply Hnt $$ Ht
  have hnp := walClosed_newestPair hd
  iright
  iexists ps, walValidSnaps (d.H.map WalOpG.toM) d.cut
  iframe Hsl Hsn
  isplitr
  · ipureintro
    intro he
    rw [he] at hnp
    simp [walNewestPair_none.2 rfl] at hnp
  ileft
  iframe Hf
  ipureintro; exact hnp.symm

/-- **The restart store's instance** of `specFilesAt_lent`: the lens of `bootRestartG.lens_storeR` (code's witness
`walRW`, the rows `walClosedRowsX a X`, `Sl :=` the store with the area's invariants), at the undropped phase `o` and
its history's read `σ`; the pins are `o.ic` and `o.Hs`. The not-torn fact is the files form's (`bootFwLP`): the
store does not give it. -/
theorem wal.ValidSnapshotEntries.specFilesAt_storeR
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw : GName) (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Phd : GoString → IProp GF)
    (Tk : w64 → IProp GF) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) true
      (bootFwLP (walRW γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw) FwT Phd Tk :=
  wal.ValidSnapshotEntries.specFilesAt_lent hVSE walStoreN (walRW γw γk γhw) (walClosedRowsX a X)
    (fun _ => iprop(True)) _ o a o.ic.1 o.ic.2 σ o.Hs o.iw
    (by iintro ⟨#Hst, -⟩; iapply walStoreR_lent a X γw γk γhw tok $$ Hst) walStoreN_sub_walAuMask
    (walClosedRowsX_unlF a X o σ hdr hσ) FwT Phd Tk

/-- **`bootstrapBackend`'s restart arm at `bootFwLP`** (the shape of `bootRestartS.backend.law` that holds): from the
two callee laws as hypotheses (`hRS`: `recoverSnapshot.wp_proofAtM` at its callees; `hBB`:
`bootstrapBackend.wp_proofRestartAtM` at its callees) and `ValidSnapshotEntries`' spec. -/
theorem bootRestartG.backendP_of [MemStorReg GF]
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    (hRS : ∀ Fw FwT Phd Tk, wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) true Fw FwT Phd Tk →
      recoverSnapshot.specAtM (GF := GF) (hG := hG) true Fw FwT Phd Tk)
    (hBB : ∀ Fw FwT Phd Tk, recoverSnapshot.specAtM (GF := GF) (hG := hG) true Fw FwT Phd Tk →
      bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) true Fw FwT Phd Tk)
    (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw : GName) (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Phd : GoString → IProp GF)
    (Tk : w64 → IProp GF) :
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) true
      (bootFwLP (walRW γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) tok ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw) FwT Phd Tk :=
  hBB _ _ _ _ (hRS _ _ _ _
    (wal.ValidSnapshotEntries.specFilesAt_storeR hVSE a X γw γk γhw tok o σ hdr hσ FwT Phd Tk))

end pinned

end Robust
end EtcdGrove
end Perennial
