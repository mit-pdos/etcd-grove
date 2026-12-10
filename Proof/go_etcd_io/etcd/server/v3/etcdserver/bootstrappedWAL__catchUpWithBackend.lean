/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedWAL__catchUpWithBackend.lean` (bootstrap restart
S2, 2026-12-02; the write path, M5 bootfix step 3, 2026-12-10): `schema.ReadConsistentIndex(be.ReadTx())` at the
backend's view; at most the WAL's commit, the first `return nil`; above it, the refusals (`fmt.Errorf` of
`cfg.BackendPath()`), or the caller's kit: `inLog` (`catchUpInLog`), the new hard state (`catchUpHS`), then case (A)
`Save`/`Sync` at the share, or case (B) `buildConfStateFromV3store`, `SaveSnapshot`/`Save`/`Sync`/`Close` and the
reopen (`reopenK`). Lean-first.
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
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Save
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Sync
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__SaveSnapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Close
public import Proof.go_etcd_io.etcd.server.v3.storage.StorageRep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 WalEnc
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

private theorem catchUpHS_commit (hs : HardStateM) (c t r : w64) : (catchUpHS hs c t r).Commit' = c := by
  unfold catchUpHS
  generalize (if uint.nat t < uint.nat r then r else t) = T
  by_cases h : uint.nat hs.Term' < uint.nat T
  · rw [if_pos h]
  · rw [if_neg h]

/-- The members' keys of a backend holding a member are not empty. -/
private theorem catchUp_keys_ne (bk : GMap GoString backend.BktData) (keys : List w64)
    (hk : ∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome = true)
    (hne : (membership.membersOfBk bk).1 ≠ ∅) : keys ≠ [] := by
  intro h0
  apply hne
  refine (GMap.mapEmpty _).2 (fun k => ?_)
  cases hx : (membership.membersOfBk bk).1 !! k with
  | none => rfl
  | some v =>
    have hm := (hk k).2 (by simp [hx])
    rw [h0] at hm; simp at hm

/-- A conf state split from a non-empty key list is not the zero one. -/
private theorem catchUp_cs_ne (keys : List w64) (p : w64 → Bool) (h : keys ≠ []) :
    ConfStateM.mk (keys.filter (fun k => !p k)) (keys.filter p) [] [] false ≠ walCsZero := by
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil keys h
  intro heq
  unfold walCsZero at heq
  injection heq with h1 h2
  cases hp : p k
  · have hm : k ∈ keys.filter (fun k => !p k) := List.mem_filter.mpr ⟨hk, by simp [hp]⟩
    rw [h1] at hm; simp at hm
  · have hm : k ∈ keys.filter p := List.mem_filter.mpr ⟨hk, hp⟩
    rw [h2] at hm; simp at hm

/-- **The snapshot record's bytes** (`walpb.Snapshot{Index, Term, ConfState: &cs}`, `cs` not the zero conf state, no
`AutoLeave`): the server marshaller's at `al := false` (ledger 2026-12-10, Round 8). -/
private theorem catchUp_henc (V L : List w64) (ci t : w64) (hne : ConfStateM.mk V L [] [] false ≠ walCsZero) :
    snapEnc (storage.metaWalC ⟨some ⟨V, L, [], [], none, []⟩, some ci, some t, []⟩) =
      walSrvMr.encSnap (SnapshotMetadataM.mk (ConfStateM.mk V L [] [] false) ci t) false := by
  show _ = snapEnc (walSnapCanon _ false)
  unfold walSnapCanon
  rw [if_neg hne]
  rfl

/-- **The conf state `buildConfStateFromV3store` returns, stored in a fresh variable, frozen** (only `Voters` and
`Learners` set): read-only at its content, no unknown fields. -/
private theorem csRoC_of_built (p : Loc) (v : raftpb.ConfState) (V L : List w64) (E : CoPset)
    (hv : v = { (zero_val raftpb.ConfState) with Voters' := v.Voters', Learners' := v.Learners' }) :
    (p ↦ v ∗ v.Voters' ↦* V ∗ v.Learners' ↦* L : IProp GF) ⊢
      |={E}=> csRoC p ⟨V, L, [], [], none, []⟩ := by
  iintro ⟨Hp, HV, HL⟩
  ihave %Hnn := typedPointsto_not_null $$ Hp
  imod ownSlice_persist _ _ _ $$ HV with #HV
  imod ownSlice_persist _ _ _ $$ HL with #HL
  have hz : v.VotersOutgoing' = slice.nil ∧ v.LearnersNext' = slice.nil ∧ v.AutoLeave' = null ∧
      v.unknownFields' = slice.nil := by
    rw [hv]; exact ⟨rfl, rfl, rfl, rfl⟩
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨state, Vo, Le, VO, LN, AL, unknownFields, sizeCache, -⟩
  rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.ConfState p v.state' v.sizeCache' slice.nil [] E (ufWire_nil _) $$
    [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ v.Voters').dfractional_persist _ $$ Vo with #Vo
  imod (typedPointsto_dfractional (GF := GF) _ v.Learners').dfractional_persist _ $$ Le with #Le
  imod (typedPointsto_dfractional (GF := GF) _ slice.nil).dfractional_persist _ $$ VO with #VO
  imod (typedPointsto_dfractional (GF := GF) _ slice.nil).dfractional_persist _ $$ LN with #LN
  imod (typedPointsto_dfractional (GF := GF) _ null).dfractional_persist _ $$ AL with #AL
  ihave #Hn2 : (slice.nil ↦*□ ([] : List w64) : IProp GF) $$ []
  · iapply ownSlice_nil
  imodintro
  iunfold csRoC
  iexists v.Voters', v.Learners', slice.nil, slice.nil, null
  isplitr
  · ipureintro; exact Hnn
  iframe Vo HV Le HL VO Hn2 LN AL Hpb
  iunfold optCell
  ipureintro; rfl

/-- A frozen conf state is one at `DFrac.discard`, `AutoLeave` not forced. -/
private theorem csRoC_csPtsCC (p : Loc) (c : CSC) : csRoC (GF := GF) p c ⊢ csPtsCC p DFrac.discard c false := by
  iintro H
  iunfold csRoC at H
  icases H with ⟨%sv, %sl, %so, %sn, %pa, %Hn, #HV, #Hv, #HL, #Hl, #HO, #Ho, #HN, #Hn', #HA, #Hc, #Hpb⟩
  iunfold csPtsCC
  iexists sv, sl, so, sn, pa
  isplitr
  · ipureintro; exact Hn
  iframe HV Hv HL Hl HO Ho HN Hn' HA Hc Hpb
  ipureintro
  simp

/-- **The reopen's snapshot** (`bootstrap.go:832-837`): `&raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index:
new(ci), Term: new(t), ConfState: pc}}`, `pc` a frozen conf state: frozen at its content. -/
private theorem snapLit_snapOptCC (sp pm pc pi pt : Loc) (vs : raftpb.Snapshot) (vm : raftpb.SnapshotMetadata)
    (c : CSC) (ci t : w64) (E : CoPset)
    (hsD : vs.Data' = slice.nil) (hsM : vs.Metadata' = pm) (hsU : vs.unknownFields' = slice.nil)
    (hmC : vm.ConfState' = pc) (hmI : vm.Index' = pi) (hmT : vm.Term' = pt) (hmU : vm.unknownFields' = slice.nil) :
    (sp ↦ vs ∗ pm ↦ vm ∗ pi ↦ ci ∗ pt ↦ t ∗ csRoC pc c : IProp GF) ⊢
      |={E}=> snapOptCC sp DFrac.discard (some ⟨none, some ⟨some c, some ci, some t, []⟩, []⟩) := by
  iintro ⟨Hs, Hm, Hi, Ht, #Hc⟩
  ihave %Hsn := typedPointsto_not_null $$ Hs
  ihave %Hmn := typedPointsto_not_null $$ Hm
  imod (typedPointsto_dfractional (GF := GF) _ ci).dfractional_persist _ $$ Hi with #Hi
  imod (typedPointsto_dfractional (GF := GF) _ t).dfractional_persist _ $$ Ht with #Ht
  icases typedPointsto_split _ _ _ $$ Hs with Hs
  icases typedPointsto_split _ _ _ $$ Hm with Hm
  simp only [TypedPointsto.typedPointstoDef]
  icases Hs with ⟨sstate, sData, sMeta, sUF, sSC, -⟩
  icases Hm with ⟨mstate, mCS, mI, mT, mUF, mSC, -⟩
  rw [hsD, hsM, hsU, hmC, hmI, hmT, hmU]
  ihave Hnil1 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hnil2 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.Snapshot sp vs.state' vs.sizeCache' slice.nil [] E (ufWire_nil _) $$
    [sstate sSC sUF Hnil1] with #Hpbs
  · iframe
  imod pbMsg_alloc raftpb.SnapshotMetadata pm vm.state' vm.sizeCache' slice.nil [] E (ufWire_nil _) $$
    [mstate mSC mUF Hnil2] with #Hpbm
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ slice.nil).dfractional_persist _ $$ sData with #sData
  imod (typedPointsto_dfractional (GF := GF) _ pm).dfractional_persist _ $$ sMeta with #sMeta
  imod (typedPointsto_dfractional (GF := GF) _ pc).dfractional_persist _ $$ mCS with #mCS
  imod (typedPointsto_dfractional (GF := GF) _ pi).dfractional_persist _ $$ mI with #mI
  imod (typedPointsto_dfractional (GF := GF) _ pt).dfractional_persist _ $$ mT with #mT
  imodintro
  simp only [snapOptCC]
  iunfold ownSnapCC
  iexists slice.nil, pm
  isplitr
  · ipureintro; exact Hsn
  iframe sData sMeta Hpbs
  isplitr
  · iunfold bytesCC; ipureintro; rfl
  simp only [smOptCC]
  iunfold smPtsCC
  iexists pc, pi, pt
  isplitr
  · ipureintro; exact Hmn
  iframe mCS mI mT Hpbm
  isplitr
  · simp only [csOptCC]; ileft; iapply csRoC_csPtsCC; iexact Hc
  iunfold optCell
  iframe Hi Ht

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
    (hBool : zap.Bool.spec (GF := GF) (hG := hG))
    (hSave : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)] [Fs.FsStepSat (Fs.NoMapLockErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Save.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hSync : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Sync.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hSS : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)] [Fs.FsStepSat (Fs.NoMapLockErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG)) :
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
    subst hmk
    have hcm : (catchUpHS hs c0 t0 rtm).Commit' = c0 := catchUpHS_commit hs c0 t0 rtm
    obtain ⟨hv0, hvq⟩ : ∃ v : raftpb.HardState,
        v = raftpb.HardState.mk zeroValDef tv vv «$v2_ptr» slice.nil 0 := ⟨_, rfl⟩
    imod (hsROC_of_struct «$r0_ptr» hv0 (catchUpHS hs c0 t0 rtm) ⊤ (by rw [hvq])) $$ [Hhs Htv Hvv «$v2»] with #Hcs
    · subst hvq; rw [hcm]; iframe
    ihave #HsIn : walHsIn «$r0_ptr» (catchUpHS hs c0 t0 rtm) $$ []
    · iapply walHsIn_of_hsOptC; iapply hsROC_hsOptC; iexact Hcs
    iunfold catchUpShare at Hsh
    icases Hsh with ⟨Hws, Hpur, #Harea, Hcp⟩
    wp_if_destruct
    · -- case (B), not `inLog`: the snapshot record, the hard state, `Sync`, `Close`, the reopen
      have hnin : ¬ catchUpInLog so ents c0 t0 := fun h => by simpa using hbL.mpr h
      icases Hcases with ⟨-, HB⟩
      ihave HB := HB $$ %hnin
      icases HB with ⟨%hci, %kb, %Wb, %Pk, %bk, ⟨%hbe, %hdec, %hne, %hm1, %hm2⟩, HisB, Hpool, Htok, Hnc, Hown, Hkeys⟩
      (try wp_auto)
      rw [hbe]
      ihave %hlg := zapLoggerOk_ne_null $$ Hzap
      wp_apply (hBCS cfg.Logger' kb Wb Pk bk hdec hm1 hm2) $$ [HisB Hpool Htok Hnc Hown] as
        %csv ⟨Hpool, Htok, Hown, %keys, %hkeys, HV, HL⟩
      · iframe; iframe #; ipureintro; exact hlg
      (try wp_auto)
      -- `SaveSnapshot(&walpb.Snapshot{Index: new(ci), Term: new(ciTerm), ConfState: &cs})`
      have hkne := catchUp_keys_ne bk keys hkeys.1 hne
      have hcsne := catchUp_cs_ne keys (membership.learnerOfBk bk) hkne
      imod (csRoC_of_built cs_ptr csv _ _ ⊤ hkeys.2.2) $$ [cs HV HL] with #Hcs
      · iframe
      imod (typedPointsto_dfractional (GF := GF) _ c0).dfractional_persist _ $$ «$v0» with #Hv0
      imod (typedPointsto_dfractional (GF := GF) _ t0).dfractional_persist _ $$ «$v1» with #Hv1
      have hk2 : (∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome = true) ∧ keys.Nodup :=
        ⟨hkeys.1, hkeys.2.1⟩
      ihave Hk := Hkeys $$ %keys %hk2
      icases Hk with ⟨Hsz, HSSau, HSv, HCl, Hreopen⟩
      ihave %hsz := Hsz $$ %false
      ihave HSSau := HSSau $$ %false
      icases HSSau with ⟨%sz1, HAU1⟩
      ihave HW : (|={⊤}=> walSnapAt (GF := GF) walSrvMr «$a0_ptr» (SnapshotMetadataM.mk (ConfStateM.mk
          (keys.filter (fun k => !(membership.learnerOfBk bk k))) (keys.filter (membership.learnerOfBk bk)) [] []
          false) c0 t0) false true) $$ [«$a0»]
      · iapply (show (⊢ _ -∗ _ -∗ _ -∗ _ ={⊤}=∗ walSnapAt (GF := GF) walSrvMr «$a0_ptr» (SnapshotMetadataM.mk (ConfStateM.mk
            (keys.filter (fun k => !(membership.learnerOfBk bk k))) (keys.filter (membership.learnerOfBk bk)) [] []
            false) c0 t0) false true) from
          storage.walSnapAt_storageLit walSrvMr ⟨some ⟨keys.filter (fun k => !(membership.learnerOfBk bk k)),
          keys.filter (membership.learnerOfBk bk), [], [], none, []⟩, some c0, some t0, []⟩ «$a0_ptr» «$v0_ptr»
          «$v1_ptr» cs_ptr c0 t0 zeroValDef 0 rfl rfl false (catchUp_henc _ _ _ _ hcsne)) $$ «$a0» Hv0 Hv1 [Hcs]
        simp only [csOptC]; iexact Hcs
      imod HW with HW
      have hSn := @hSS a.ext a.semOk a.has a.W inj a.Sio a.sat a.satL a.R a.jr a.r bw.w' a.dir (.shared γ 1)
        «$a0_ptr» (SnapshotMetadataM.mk (ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
          (keys.filter (membership.learnerOfBk bk)) [] [] false) c0 t0) false true sz1
        (Qsn (SnapshotMetadataM.mk (ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
          (keys.filter (membership.learnerOfBk bk)) [] [] false) c0 t0))
      wp_apply hSn $$ [Hws HW HAU1] as %err1 Hsn
      · dsimp only
        iframe Harea Hws HW HAU1
        ipureintro
        exact ⟨Or.inr rfl, fun _ => ⟨a.fits, a.covP⟩, Or.inr rfl, hci, hsz⟩
      icases Hsn with (⟨%he1, Hws, %d1, HQ1, -, -⟩ | ⟨⟨%-, %hnc⟩, -⟩)
      rotate_left
      · exfalso; exact hnc a.cov
      subst he1
      (try wp_auto)
      -- `Save(st, nil)`
      ihave HSv := HSv $$ %d1 HQ1
      icases HSv with ⟨%sz2, HAU2⟩
      have hS := @hSave a.ext a.semOk a.has a.W inj a.Sio a.sat a.satL a.R a.jr a.r bw.w' a.dir γ 1 «$r0_ptr»
        (catchUpHS hs c0 t0 rtm) slice.nil [] [] sz2 (Qsv (catchUpHS hs c0 t0 rtm)) (fun _ => ⟨a.fits, a.covP⟩)
      wp_apply hS $$ [Hws HAU2] as %err Hsv
      · have hP2 : (walSrvP (GF := GF)).hsIn «$r0_ptr» (catchUpHS hs c0 t0 rtm) =
            walHsIn «$r0_ptr» (catchUpHS hs c0 t0 rtm) := rfl
        rw [hP2]
        iframe Harea Hws HsIn
        isplitr
        · ipureintro; exact Or.inr rfl
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iunfold WalFs.walEntsIn; iempintro
        isplitr
        · ipureintro; simp
        isplitr
        · ipureintro; simp
        iintro %-
        iexact HAU2
      icases Hsv with (⟨%he, Hws, %d2, HQ2, #Hlen, -⟩ | ⟨⟨%-, %hnc⟩, -⟩ | ⟨⟨%-, %hbig⟩, -⟩)
      rotate_left
      · exfalso; exact hnc a.cov
      · exfalso; simp [saveBatchBytes, maxSaveBatch] at hbig
      subst he
      (try wp_auto)
      have hY := @hSync a.ext a.semOk a.has a.W inj a.Sio a.sat a.R a.jr a.r bw.w' a.dir γ 1 (d2.H.length + 1)
      wp_apply hY $$ [Hws] as %err2 Hsy
      · iframe Harea Hws Hlen
        ipureintro; exact Or.inr rfl
      icases Hsy with (⟨%he2, Hws, -⟩ | %hbad)
      rotate_left
      · exfalso; exact hbad.2 a.cov
      subst he2
      (try wp_auto)
      -- `Close()`
      ihave HCl := HCl $$ %d2 HQ2
      have hC := @hClose a.ext a.semOk a.has a.W inj a.Sio a.sat a.R a.jr a.r bw.w' a.dir (.shared γ) Qcl
      wp_apply hC $$ [Hws Hpur HCl] as %err3 Hcl
      · dsimp only
        iframe Harea Hws Hpur HCl
      icases Hcl with (⟨%he3, %d3, HQ3, #Hsyn3, Hunl, Hcpd⟩ | %hbad3)
      rotate_left
      · exfalso; exact hbad3.2 a.cov
      have he3' := he3 a.cov
      subst he3'
      (try wp_auto)
      -- `sn := &raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index: &ci, Term: &ciTerm, ConfState: &cs}}`
      rename_i pIdx
      irename : (pIdx ↦ c0) => HIdx
      imod (snapLit_snapOptCC «$r0_ptr» «$v0_ptr» cs_ptr pIdx «$v1_ptr»
        (raftpb.Snapshot.mk zeroValDef slice.nil «$v0_ptr» slice.nil 0)
        (raftpb.SnapshotMetadata.mk zeroValDef cs_ptr pIdx «$v1_ptr» slice.nil 0)
        ⟨keys.filter (fun k => !(membership.learnerOfBk bk k)), keys.filter (membership.learnerOfBk bk), [], [], none,
          []⟩ c0 t0 ⊤ rfl rfl rfl rfl rfl rfl rfl) $$ [«$r0» «$v0» HIdx «$v1»] with HSn
      · iframe; iexact Hcs
      -- the reopen (the caller's `reopenK`)
      ihave Hwp := Hreopen $$ %«$r0_ptr» %DFrac.discard
        %(⟨none, some ⟨some ⟨keys.filter (fun k => !(membership.learnerOfBk bk k)),
          keys.filter (membership.learnerOfBk bk), [], [], none, []⟩, some c0, some t0, []⟩, []⟩ : SnapC)
        %d3 %rfl HSn HQ3 Hsyn3 Hunl Hcpd Hcp Harea Hpool Htok Hown
      wp_bind (App (App (Val #(functions openWALFromSnapshot [])) _) _)
      iapply (wp_wand (Φ := fun v => iprop(∃ (wN hpN : Loc) (eslN : GoSlice) (spN mpN : Loc),
          ⌜v = PairV (PairV (PairV (PairV #wN #hpN) #eslN) #spN) #mpN⌝ ∗ KB wN hpN eslN spN mpN))) $$ [Hwp]
      · iexact Hwp
      iintro %v ⟨%wN, %hpN, %eslN, %spN, %mpN, %hv, HKB⟩
      subst hv
      (try wp_auto)
      ihave Hw : (w ↦ { bw with w' := wN, st' := hpN, ents' := eslN, snapshot' := spN, meta' := mpN } : IProp GF)
        $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
      · iapply typedPointsto_combine _ _ _ Hwnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iapply HΦ
      iframe HRT
      iright; iright
      isplitr
      · ipureintro; rfl
      iexists c0, t0, rtm
      iframe Hm Hsnap
      isplitr
      · ipureintro; exact ⟨hlt, hct⟩
      iright
      isplitr
      · ipureintro; exact hnin
      iexists wN, hpN, eslN, spN, mpN
      iframe Hw HKB
    · -- case (A), `inLog`: `Save(st, nil)`, `Sync()`, `wal.st = st`
      have hin : catchUpInLog so ents c0 t0 := hbL.mp rfl
      icases Hcases with ⟨HA, -⟩
      ihave HA := HA $$ %hin
      icases HA with ⟨%sz, HAU⟩
      (try wp_auto)
      have hS := @hSave a.ext a.semOk a.has a.W inj a.Sio a.sat a.satL a.R a.jr a.r bw.w' a.dir γ 1 «$r0_ptr»
        (catchUpHS hs c0 t0 rtm) slice.nil [] [] sz (Qsv (catchUpHS hs c0 t0 rtm)) (fun _ => ⟨a.fits, a.covP⟩)
      wp_apply hS $$ [Hws HAU] as %err Hsv
      · have hP2 : (walSrvP (GF := GF)).hsIn «$r0_ptr» (catchUpHS hs c0 t0 rtm) =
            walHsIn «$r0_ptr» (catchUpHS hs c0 t0 rtm) := rfl
        rw [hP2]
        iframe Harea Hws HsIn
        isplitr
        · ipureintro; exact Or.inr rfl
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iunfold WalFs.walEntsIn; iempintro
        isplitr
        · ipureintro; simp
        isplitr
        · ipureintro; simp
        iintro %-
        iexact HAU
      icases Hsv with (⟨%he, Hws, %d, HQ, #Hlen, -⟩ | ⟨⟨%-, %hnc⟩, -⟩ | ⟨⟨%-, %hbig⟩, -⟩)
      rotate_left
      · exfalso; exact hnc a.cov
      · exfalso; simp [saveBatchBytes, maxSaveBatch] at hbig
      subst he
      (try wp_auto)
      have hY := @hSync a.ext a.semOk a.has a.W inj a.Sio a.sat a.R a.jr a.r bw.w' a.dir γ 1 (d.H.length + 1)
      wp_apply hY $$ [Hws] as %err2 Hsy
      · iframe Harea Hws Hlen
        ipureintro; exact Or.inr rfl
      icases Hsy with (⟨%he2, Hws, #Hsyn⟩ | %hbad)
      rotate_left
      · exfalso; exact hbad.2 a.cov
      subst he2
      (try wp_auto)
      ihave Hw : (w ↦ { bw with st' := «$r0_ptr» } : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
      · iapply typedPointsto_combine _ _ _ Hwnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iapply HΦ
      iframe HRT
      iright; iright
      isplitr
      · ipureintro; rfl
      iexists c0, t0, rtm
      iframe Hm Hsnap
      isplitr
      · ipureintro; exact ⟨hlt, hct⟩
      ileft
      isplitr
      · ipureintro; exact hin
      iexists «$r0_ptr», d
      iframe Hw HQ Hlen Hsyn
      isplitr
      · iunfold hsOpt; iright; iapply hsROC_hsRO; iexact Hcs
      iunfold catchUpShare
      iframe Hws Hpur Harea Hcp

end proof

end EtcdGrove
end Perennial
