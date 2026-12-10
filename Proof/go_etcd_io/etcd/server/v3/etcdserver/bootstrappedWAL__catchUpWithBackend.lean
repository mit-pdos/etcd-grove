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
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetVote
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Bool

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

/-- `p.GetTerm()` of a hard state that may be `nil` (`hsOpt`): its term. -/
private theorem getTerm_hsOpt (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetTerm")) (Val #()))
    {{ RET #hs.Term'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGT.2 $$ Hpkg HΦ
  · iapply (hGT.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- `p.GetVote()` of a hard state that may be `nil` (`hsOpt`): its vote. -/
private theorem getVote_hsOpt (hGV : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetVote")) (Val #()))
    {{ RET #hs.Vote'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGV.2 $$ Hpkg HΦ
  · iapply (hGV.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- The builtin `max` of two `uint64`s (`catchUpHS`'s `t`). -/
private theorem wp_max_u64 (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [go.uint64, go.uint64])) (Val #x)) (Val #y))
    {{ RET #(if uint.nat x < uint.nat y then y else x); True }} := by
  wp_start
  wp_if_destruct
  · rw [show (if uint.nat x < uint.nat y then y else x) = x by split <;> first | rfl | word]
    iapply HΦ; ipureintro; trivial
  · rw [show (if uint.nat x < uint.nat y then y else x) = y by split <;> first | rfl | word]
    iapply HΦ; ipureintro; trivial

private theorem catchUpHS_lt (hs : HardStateM) (c t r : w64)
    (h : uint.Z hs.Term' < uint.Z (if uint.nat t < uint.nat r then r else t)) :
    catchUpHS hs c t r = HardStateM.mk (if uint.nat t < uint.nat r then r else t) (W64 0) c := by
  unfold catchUpHS
  generalize (if uint.nat t < uint.nat r then r else t) = T at h ⊢
  rw [if_pos (by word)]

private theorem catchUpHS_ge (hs : HardStateM) (c t r : w64)
    (h : ¬ uint.Z hs.Term' < uint.Z (if uint.nat t < uint.nat r then r else t)) :
    catchUpHS hs c t r = HardStateM.mk hs.Term' hs.Vote' c := by
  unfold catchUpHS
  generalize (if uint.nat t < uint.nat r then r else t) = T at h ⊢
  rw [if_neg (by word)]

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

/-- `n - 1` of a positive `int`, in range. -/
private theorem sint_sub_one_bounds (x : w64) (h0 : sint.Z (W64 0) < sint.Z x) :
    0 ≤ sint.Z (x - W64 1) ∧ sint.Z (x - W64 1) < sint.Z x := by
  constructor <;> word

private theorem sint_sub_one_toNat (x : w64) (h0 : sint.Z (W64 0) < sint.Z x) :
    (sint.Z (x - W64 1)).toNat = sint.nat x - 1 := by
  word

/-- `ci - snapi - 1` as an index of the WAL's entries (contiguous above `snapi`, the last at or above `ci`). -/
private theorem idx_bounds (c s len : w64) (L : Nat) (hs : uint.Z s < uint.Z c)
    (hle : uint.nat c ≤ uint.nat s + L) (hL : L = sint.nat len) (h0 : 0 ≤ sint.Z len) :
    (0 ≤ sint.Z (c - s - W64 1) ∧ sint.Z (c - s - W64 1) < sint.Z len) ∧
      (sint.Z (c - s - W64 1)).toNat = uint.nat c - uint.nat s - 1 := by
  subst hL
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> word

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
    (hEGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hGV : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hBool : zap.Bool.spec (GF := GF) (hG := hG)) :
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
    · by_cases hpos : 0 < ents.length
      · have hpz : sint.Z (W64 0) < sint.Z bw.ents'.len := by word
        rw [decide_eq_true hpz]
        wp_auto
        wp_if_destruct
        · -- `ci > snapi`: `ci <= wal.ents[n-1].GetIndex()`
          have hsi := Hif
          have hb := sint_sub_one_bounds bw.ents'.len hpz
          rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          obtain ⟨lL, hlL⟩ : ∃ l, esL[ents.length - 1]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨eL, heL⟩ : ∃ e, ents[ents.length - 1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hix : (sint.Z (bw.ents'.len - W64 1)).toNat = ents.length - 1 := by
            rw [sint_sub_one_toNat bw.ents'.len hpz, ← hL.1, hLE]
          wp_apply wp_load_slice_index bw.ents' (sint.Z (bw.ents'.len - W64 1)) esL DFrac.discard lL hb.1 $$ [] as -
          · iframe Hents; ipureintro; rw [hix]; exact hlL
          ihave ⟨HentsIn, %eL', #HeL, %heL'⟩ := walEntsIn_get esL ents _ lL eL hlL heL $$ HentsIn
          wp_apply (hEGI.1 lL DFrac.discard eL') $$ [] as -
          · iframe HeL
          rw [heL'.1]
          have hlast : ents.getLast? = some eL := by rw [List.getLast?_eq_getElem?]; exact heL
          have hcL := hcont _ _ heL
          (try wp_auto)
          wp_if_destruct
          · -- in range: `wal.ents[ci-snapi-1].GetTerm() == ciTerm`
            have hle : uint.nat c0 ≤ uint.nat (snapPairOf (Option.map SnapC.model so)).fst + ents.length := by
              have := hcL; word
            obtain ⟨hb2, hix2⟩ := idx_bounds c0 _ bw.ents'.len ents.length hsi hle
              (by rw [← hLE]; exact hL.1) hL.2
            rw [ite_eq_left_of_eq_true _ _ (eq_true hb2)]
            have hkl : uint.nat c0 - uint.nat (snapPairOf (Option.map SnapC.model so)).fst - 1 < ents.length := by
              have := hsi; omega
            obtain ⟨lK, hlK⟩ : ∃ l, esL[uint.nat c0 - uint.nat (snapPairOf (Option.map SnapC.model so)).fst - 1]? =
                some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
            obtain ⟨eK, heK⟩ : ∃ e, ents[uint.nat c0 - uint.nat (snapPairOf (Option.map SnapC.model so)).fst - 1]? =
                some e := ⟨_, List.getElem?_eq_getElem hkl⟩
            wp_apply wp_load_slice_index bw.ents' _ esL DFrac.discard lK hb2.1 $$ [] as -
            · iframe Hents; ipureintro; rw [hix2]; exact hlK
            ihave ⟨HentsIn, %eK', #HeK, %heK'⟩ := walEntsIn_get esL ents _ lK eK hlK heK $$ HentsIn
            wp_apply (hEGT.1 lK DFrac.discard eK') $$ [] as -
            · iframe HeK
            rw [heK'.2]
            (try wp_auto)
            isplitr
            · ipureintro; trivial
            iexists _
            iframe
            ipureintro
            simp only [decide_eq_true_eq]
            constructor
            · intro ht
              exact ⟨eL, hlast, by word, by word, by rw [heK]; simp [ht]⟩
            · rintro ⟨e, -, -, -, hm⟩
              rw [heK] at hm
              simpa using hm
          · isplitr
            · ipureintro; trivial
            iexists false
            iframe
            ipureintro
            simp only [Bool.false_eq_true, false_iff]
            rintro ⟨e, he, -, hle', -⟩
            rw [hlast] at he
            cases he
            word
        · isplitr
          · ipureintro; trivial
          iexists false
          iframe
          ipureintro
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨e, -, hlt', -⟩
          word
      · have hpz : ¬ (sint.Z (W64 0) < sint.Z bw.ents'.len) := by word
        have he0 : ents = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [decide_eq_false hpz]
        wp_auto
        isplitr
        · ipureintro; trivial
        iexists false
        iframe
        ipureintro
        simp [catchUpInLog, he0]
    iintro %v ⟨%hv, %bL, inLog, %hbL, HentsIn, ci, ciTerm, snapi, n, wal, Wents⟩
    subst hv
    (try wp_auto)
    -- `st := &raftpb.HardState{Term: new(wal.st.GetTerm()), Vote: new(wal.st.GetVote()), Commit: new(ci)}`
    wp_apply (getTerm_hsOpt hGT bw.st' hs) $$ []
    · iframe Hst
    (try wp_auto)
    wp_apply (getVote_hsOpt hGV bw.st' hs) $$ []
    · iframe Hst
    (try wp_auto)
    wp_apply wp_max_u64
    (try wp_auto)
    -- `if wal.st.GetTerm() < term { st.Term, st.Vote = new(term), new(0) }`: `catchUpHS`
    obtain ⟨mk, hmk⟩ : ∃ mk : Loc → Loc → raftpb.HardState, mk = fun tv vv =>
        { state' := zeroValDef, Term' := tv, Vote' := vv, Commit' := «$v2_ptr», unknownFields' := slice.nil,
          sizeCache' := 0 } := ⟨_, rfl⟩
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ term_ptr ↦ (if uint.nat t0 < uint.nat rtm then rtm else t0) ∗
        st_ptr ↦ «$r0_ptr» ∗ ∃ tv vv : Loc, «$r0_ptr» ↦ mk tv vv ∗
        tv ↦ (catchUpHS hs c0 t0 rtm).Term' ∗ vv ↦ (catchUpHS hs c0 t0 rtm).Vote')))
      $$ [term st «$r0» «$v0» «$v1»]
    · wp_apply (getTerm_hsOpt hGT bw.st' hs) $$ []
      · iframe Hst
      (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        isplitr
        · ipureintro; trivial
        iframe
        iexists «$r0_ptr», «$r1_ptr»
        rw [catchUpHS_lt hs c0 t0 rtm Hif, hmk]
        iframe
      · (try wp_auto)
        isplitr
        · ipureintro; trivial
        iframe
        iexists «$v0_ptr», «$v1_ptr»
        rw [catchUpHS_ge hs c0 t0 rtm Hif, hmk]
        iframe
    iintro %v ⟨%hv, term, st, %tv, %vv, Hhs, Htv, Hvv⟩
    subst hv
    (try wp_auto)
    -- `lg.Info(…)`: seven fields
    wp_apply hU64 as %f0 -
    try (· iframe #)
    (try wp_auto)
    wp_apply hU64 as %f1 -
    try (· iframe #)
    (try wp_auto)
    wp_apply hU64 as %f2 -
    try (· iframe #)
    (try wp_auto)
    wp_apply (getCommit_hsOpt hGC bw.st' hs) $$ []
    · iframe Hst
    (try wp_auto)
    wp_apply hU64 as %f3 -
    try (· iframe #)
    (try wp_auto)
    wp_apply hU64 as %f4 -
    try (· iframe #)
    (try wp_auto)
    wp_apply hInt as %f5 -
    try (· iframe #)
    (try wp_auto)
    wp_apply hBool as %f6 -
    try (· iframe #)
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    (try wp_auto)
    wp_apply hInfo
    try (· iframe #)
    (try wp_auto)
    sorry -- WIP (M5 bootfix step 3): the write path, cases A and B (share form, Round 9)

end proof

end EtcdGrove
end Perennial
