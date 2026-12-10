/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedWAL__catchUpWithBackend.lean` (bootstrap restart
S2, 2026-12-02): `schema.ReadConsistentIndex(be.ReadTx())` at the backend's view, whose index is at most the WAL's
commit, so the first `return nil`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedWAL__catchUpWithBackend
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndexRaftTerm
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.fmt.Errorf
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetTerm

@[expose] public section

set_option linter.unusedSectionVars false
set_option pp.deepTerms true -- TEMP
set_option pp.maxSteps 200000 -- TEMP

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- A hard state that may be `nil` is persistent (`hsRO`'s parts are). -/
private instance hsOpt_persistent' (p : Loc) (hs : HardStateM) : Persistent (hsOpt (GF := GF) p hs) := by
  unfold hsOpt hsRO; infer_instance

/-- `p.GetCommit()` of a hard state that may be `nil` (`hsOpt`): its commit. -/
private theorem getCommit_hsOpt (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetCommit")) (Val #()))
    {{ RET #hs.Commit'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGC.2 $$ Hpkg HΦ
  · iapply (hGC.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

set_option hygiene false in
/-- A refusal of `catchUpWithBackend` (`bootstrap.go:786-793`): `fmt.Errorf(…, cfg.BackendPath(), ci,
wal.st.GetCommit())`, returned with nothing written (post branch 2). -/
local macro "cu_refuse" : tactic => `(tactic| (
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [] as -
  · iframe DataDirF
    try iPkgInit
  (try wp_auto)
  wp_apply (getCommit_hsOpt hGC bw.st' hs) $$ []
  · iexact Hst
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply hEf _ _ _ _ $$ [Hasl] as %ef -
  · simp only [show sint.nat (W64 (0 + 1)) = 1 by rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 by rfl,
      List.set_cons_succ, List.set_cons_zero]
    iframe Hasl
    try fmt_args_ok
  (try wp_auto)
  ihave Hw : (w ↦ bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply HΦ
  iframe HRT
  iright; ileft
  isplitr
  · ipureintro; simp
  iframe Hw Hst Hkr
  iexists m
  iframe Hm
  ipureintro; exact hlt))

/-- `p.GetMetadata()` of a snapshot that may be `nil` (`snapOptCC`): its metadata pointer, lent. -/
private theorem wp_snapOptCC_GetMetadata (p : Loc) (dq : DFrac) (o : Option SnapC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ snapOptCC p dq o }}
      (App (Val (p @!! go.GoType.PointerType raftpb.Snapshot.ty @!! go!"GetMetadata")) (Val #()))
    {{ (pm : Loc), RET #pm; smOptCC pm dq (o.bind SnapC.metadata) ∗
        (smOptCC pm dq (o.bind SnapC.metadata) -∗ snapOptCC p dq o) }} := by
  rcases o with _ | s
  · simp only [snapOptCC]
    wp_start as %hp
    subst hp
    wp_auto
    iapply HΦ
    simp only [Option.bind_none]
    iunfold smOptCC
    isplitr
    · ipureintro; rfl
    iintro -
    ipureintro; simp
  · simp only [snapOptCC]
    wp_start as Hs
    iunfold ownSnapCC at Hs
    icases Hs with ⟨%ds, %pm, %Hnn, HD, Hd, HM, Hm, Hpb⟩
    wp_auto
    wp_if_destruct <;> (try (exfalso; simp_all; done))
    (try wp_auto)
    iapply HΦ
    simp only [Option.bind_some]
    iframe Hm
    iintro Hm
    iunfold ownSnapCC
    iexists ds, pm
    iframe
    ipureintro; exact Hnn

/-- The WAL read's entries (`walEntsIn walSrvP`) are as many as their pointers. -/
private theorem walEntsIn_length (esL : List Loc) (ents : List EntryM) :
    WalFs.walEntsIn (GF := GF) walSrvP esL ents ⊢
      WalFs.walEntsIn walSrvP esL ents ∗ ⌜esL.length = ents.length⌝ := by
  iintro Hin
  iunfold WalFs.walEntsIn at Hin
  ihave %h := BigSepL2.bigSepL2_length $$ Hin
  iunfold WalFs.walEntsIn
  iframe Hin
  ipureintro; exact h

/-- The `k`-th entry of the WAL read (`walEntsIn walSrvP`): a frozen entry with its index and term. -/
private theorem walEntsIn_get (esL : List Loc) (ents : List EntryM) (k : Nat) (l : Loc) (e : EntryM)
    (hl : esL[k]? = some l) (he : ents[k]? = some e) :
    WalFs.walEntsIn (GF := GF) walSrvP esL ents ⊢
      WalFs.walEntsIn walSrvP esL ents ∗ ∃ e' : EntryM, entRO l e' ∗ ⌜e'.Index' = e.Index' ∧ e'.Term' = e.Term'⌝ := by
  iintro Hin
  iunfold WalFs.walEntsIn at Hin
  icases (BigSepL2.bigSepL2_lookup_acc (Φ := fun _ l e => (walSrvP (GF := GF)).entIn l e) hl he) $$ Hin
    with ⟨He, Hback⟩
  have hP : (walSrvP (GF := GF)).entIn l e = walEntInW l e := rfl
  rw [hP]
  iunfold walEntInW at He
  icases He with ⟨%c, #Hc, %hc⟩
  ihave Hin := Hback $$ [Hc]
  · iunfold walEntInW; iexists c; iframe Hc; ipureintro; exact hc
  iunfold WalFs.walEntsIn
  iframe Hin
  iexists c.model
  ihave #Hro := entRoC_entRO l c $$ Hc
  iframe Hro
  ipureintro
  obtain ⟨rfl, -⟩ := hc
  exact ⟨rfl, rfl⟩

theorem bootstrappedWAL.catchUpWithBackend.wp_proof
    (hR : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hRT : schema.ReadConsistentIndexRaftTerm.spec (GF := GF) (hG := hG))
    (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hEf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (hGIc : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hEGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hEGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG)) :
    bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG) := by
  intro cfg w bw hs be E View RT BL ViewR CIf a inj γ sdq so esL ents Kr Qsv Qsn Qcl KB
  wp_start as ⟨Hw, #Hst, #Hbe, HRT, #Hci, #Hdd, Hkr, Hkit⟩
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_auto
  ihave #Hbe' := Hbe
  iunfold isMetaBackend at Hbe'
  icases Hbe' with ⟨%bi, %Hbi, #HReadTx⟩
  subst Hbi
  dsimp only
  wp_apply HReadTx as %rt ⟨#Hrt, -⟩
  (try wp_auto)
  wp_apply_core (hR rt E View RT) $$ [HRT] [HΦ Hw Hkr Hkit wal cfg be lg «$res0»]
  · iframe Hsch HRT
    iapply metaReadTx_monoR rt E View RT ViewR (fun _ => iprop(True)) $$ [] Hrt
    iintro !> %_ _
    itrivial
  iapply readCIAU_wand $$ Hci
  iintro %m #Hm HRT
  (try wp_auto)
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
  iStructNamedPrefix Hw "W"
  (try wp_auto)
  wp_apply (getCommit_hsOpt hGC bw.st' hs) $$ []
  · iexact Hst
  (try wp_auto)
  by_cases hle : uint.Z m.1 ≤ uint.Z hs.Commit'
  · -- branch 1: the backend is not ahead
    rw [decide_eq_true hle]
    (try wp_auto)
    ihave Hw : (w ↦ bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iapply typedPointsto_combine _ _ _ Hwnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe HRT
    ileft
    isplitr
    · ipureintro; rfl
    iframe Hw Hst Hkr
    iexists m
    iframe Hm
    ipureintro; word
  · rw [decide_eq_false hle]
    (try wp_auto)
    -- the backend is ahead: `cfg.DataDir`'s bound, the caller's (ledger 2026-12-10, E #84 7594156391)
    have hlt : uint.nat hs.Commit' < uint.nat m.1 := by word
    ihave %hdd := Hdd $$ %m Hm %hlt
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamedSuffix Hcf "F"
    ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    by_cases hct : m.2 = W64 0
    · -- refusal 1: no term saved with the index
      rw [decide_eq_true hct]
      (try wp_auto)
      cu_refuse
    rw [decide_eq_false hct]
    (try wp_auto)
    -- `schema.ReadConsistentIndexRaftTerm(be.ReadTx())`
    wp_apply HReadTx as %rt2 ⟨#Hrt2, -⟩
    (try wp_auto)
    wp_apply_core (hRT rt2 E View RT ViewR) $$ [HRT]
      [HΦ Hkr Hkit «$res0» wal be lg ci ciTerm Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iframe Hsch HRT Hrt2
    iintro %x HvR HRT
    (try wp_auto)
    rcases x with _ | ⟨ri, rtm⟩ <;> simp only [raftTermRet]
    · -- refusal 2: no raft term saved
      (try wp_auto)
      cu_refuse
    by_cases hri : ri = m.1
    rotate_left
    · -- refusal 2: the raft term saved at another index
      (try wp_auto)
      (try rw [decide_eq_false hri])
      (try wp_auto)
      cu_refuse
    subst hri
    -- the write kit, at the read values
    rcases m with ⟨c0, t0⟩
    simp only at hlt hct hle
    have hpre : uint.nat hs.Commit' < uint.nat c0 ∧ t0 ≠ W64 0 := ⟨hlt, hct⟩
    ihave Hk := Hkit $$ Hkr %c0 %t0 %rtm Hm HvR %hpre
    imod Hk
    iunfold catchUpKit at Hk
    icases Hk with ⟨#Hzap, Hsnap, #Hents, HentsIn, %hcont, Hsh, Hcases⟩
    (try wp_auto)
    -- `snapi := wal.snapshot.GetMetadata().GetIndex()`
    wp_apply (wp_snapOptCC_GetMetadata bw.snapshot' sdq so) $$ [Hsnap] as %pm ⟨Hpm, Hpmback⟩
    · iframe Hsnap
    wp_apply (hGIc pm sdq (so.bind SnapC.metadata)) $$ [Hpm] as Hpm
    · iframe Hpm
    ihave Hsnap := Hpmback $$ Hpm
    (try wp_auto)
    have hsn : (((so.bind SnapC.metadata).map SnapMetaC.model).getD metaZero).Index' =
        (snapPairOf (so.map SnapC.model)).1 := by rcases so with _ | s <;> rfl
    rw [hsn]
    try simp only
    ihave %hL := ownSlice_len _ _ _ $$ Hents
    ihave ⟨HentsIn, %hLE⟩ := walEntsIn_length esL ents $$ HentsIn
    -- `inLog` (`bootstrap.go:803-806`): Go's `inLog` is `catchUpInLog`
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ b : Bool, inLog_ptr ↦ b ∗
        ⌜b = true ↔ catchUpInLog so ents c0 t0⌝ ∗ WalFs.walEntsIn walSrvP esL ents ∗
        ci_ptr ↦ c0 ∗ ciTerm_ptr ↦ t0 ∗ snapi_ptr ↦ (snapPairOf (so.map SnapC.model)).1 ∗ n_ptr ↦ bw.ents'.len ∗
        wal_ptr ↦ w ∗ w.[bootstrappedWAL, go!"ents"] ↦ bw.ents')))
      $$ [inLog HentsIn ci ciTerm snapi n wal Wents]
    · sorry
    iintro %v ⟨%hv, %bL, inLog, %hbL, HentsIn, ci, ciTerm, snapi, n, wal, Wents⟩
    subst hv
    (try wp_auto)
    sorry -- WIP (M5 bootfix step 3): the write path, cases A and B (share form, Round 9)

end proof

end EtcdGrove
end Perennial
