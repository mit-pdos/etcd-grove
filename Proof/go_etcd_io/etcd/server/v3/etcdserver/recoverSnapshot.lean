/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/recoverSnapshot.lean` (bootstrap restart S4-A, claim #34,
2026-12-02): `recoverSnapshot` over its callees' specs, three of them PROPOSED (`proto.CloneWalCs.spec`,
`proto.SizeSnapshot.spec`, `raftpb.ConfState.String.spec`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newestSnapshotEntry
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCallees
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String
public import Spec.google_golang_org.protobuf.proto.CloneWalCs
public import Spec.google_golang_org.protobuf.proto.SizeSnapshot
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

private instance rs_walSnapsAt_persistent (ps : List Loc) (snaps : List (w64 × w64)) :
    Persistent (walSnapsAt (GF := GF) ps snaps) := by unfold walSnapsAt; infer_instance

/-- A record's getter fact, from the records' list (as `newestSnapshotEntry.lean`'s). -/
private theorem rs_walSnapsAt_lookup (ps : List Loc) (snaps : List (w64 × w64)) (k : Nat) (p : Loc)
    (hp : ps[k]? = some p) :
    walSnapsAt (GF := GF) ps snaps ⊢ walSnapIdTerm p (snaps.getD k (W64 0, W64 0)) := by
  unfold walSnapsAt
  iintro #H
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  have hk : k < snaps.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hp).1
  ihave Hk := BigSepL2.bigSepL2_lookup hp (List.getElem?_eq_getElem hk) $$ H
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  iexact Hk

/-- **`ci.SetBackend(be)` at a boot-window state**: the index reset to `0` (`ci_reset_au`), the backend `be`
the consistent index's. -/
private theorem rs_wp_ci_reset (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (CP : w64 → w64 → w64 → IProp GF) (s : ApplyState) (b be : GoInterface)
    (rt : w64) (hs : bootWinSt γ s) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ) ∗ applyThread γ s ∗ ciOwner ci b ∗ ciRaftTerm γ.ci rt) -∗
      (applyThread γ { s with k := W64 0 } ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hown, Hrt⟩ HΦ
  iapply (hSB ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hst]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_reset_au γ s hs (iprop(ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())) $$ Hinv Hst
  iintro Hst Hown Hrt
  iapply HΦ
  iframe

set_option maxRecDepth 100000 in
theorem recoverSnapshot.wp_proof
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specFilesR (GF := GF) (hG := hG))
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG)) :
    recoverSnapshot.spec (GF := GF) (hG := hG) := by
  intro _ _ _inj cfg bo hk cil beExist a id cid σ Hs qp CP γA s rt γo Po P0 W0 Pk0 X Y t cl π0 Pn D W γd R' Kr Rh
    hdd hdir hdne hia hca hpf hws hbe hsok hπ0
  wp_start as ⟨#Hzlg, Hfiles, Harea, #HisCI, #Hinv, Hst, Hown, Hrt, Htok, #HW0, #Hsup, Hslot, HRh, Hwand⟩
  -- the old backend's reader slot apart from its meta reads (persistent)
  ihave ⟨Hslot, #HbM⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗
      □ (if beExist then bootMetaAt γA γo Po bo (rsbBe bo) else iprop(True))) $$ [Hslot]
  · cases beExist
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl
      · itrivial
      · imodintro; itrivial
    · simp only [↓reduceIte]
      icases Hslot with ⟨Hsl, #Hb⟩
      iframe Hsl
      imodintro; iexact Hb
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  -- `wal.ValidSnapshotEntries(cfg.Logger, cfg.WALDir())`
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' (by rw [← hdir]; exact hdne))
    $$ [$Hcfgpkg $DedicatedWALDirF] as -
  rw [← hdir]
  wp_apply (hVSE cfg.Logger' a id cid σ Hs qp hia hca hpf) $$ [$Hwpkg $Hzlg $Hfiles $Harea]
    as %sl %err ⟨Harea, Hfiles, Hr⟩
  cases err with
  | ok ti =>
    -- `ValidSnapshotEntries`' error: `nil, be, err`
    wp_auto
    iapply HΦ
    iframe Harea Hfiles Htok
    ileft
    iframe Hst Hown Hrt Hslot HRh Hwand
    ipureintro
    exact ⟨nofun, rfl, rfl⟩
  | nil =>
  icases Hr with (%hne | ⟨%ps, %snaps, #Hsl, #Hsn, %hsn⟩)
  · exact absurd rfl hne
  obtain ⟨hsne, hsnp⟩ := hsn
  ihave %hl : ⌜ps.length = snaps.length⌝ $$ []
  · unfold walSnapsAt; iapply BigSepL2.bigSepL2_length $$ Hsn
  ihave %Hsll := ownSlice_len $$ Hsl
  have hlpos : 0 < ps.length := by rw [hl]; exact List.length_pos_iff.2 hsne
  try wp_auto
  wp_if_destruct
  rotate_left
  · exfalso; apply Hif; word
  wp_apply (hNSE sl ps snaps) $$ [Hsl Hsn]
  · iframe #
  try wp_auto
  -- the newest record, at the files' base pair
  have hmx := newestSnapIdx_max snaps hsne
  have hpair := newestSnapIdx_pair snaps hsne
  rw [hsnp] at hpair
  injection hpair with hpair
  generalize hf : newestSnapIdx snaps = f at hmx hpair ⊢
  have hfl : f < ps.length := by omega
  obtain ⟨y, hy⟩ : ∃ y, ps[f]? = some y := ⟨_, List.getElem?_eq_getElem hfl⟩
  ihave #Hy : walSnapIdTerm (GF := GF) y (basePair σ) $$ []
  · rw [hpair]; iapply rs_walSnapsAt_lookup ps snaps f y hy $$ Hsn
  have hf0 : 0 ≤ sint.Z (W64 (f : Int)) := by word
  have hfs : (sint.Z (W64 (f : Int))).toNat = f := by word
  have hfb : 0 ≤ sint.Z (W64 (f : Int)) ∧ sint.Z (W64 (f : Int)) < sint.Z sl.len := by
    obtain ⟨h1, h2⟩ := Hsll; constructor <;> word
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGT y (basePair σ)) $$ [Hy]
  · iexact Hy
  try wp_auto
  irename «$v0» => HTc
  generalize «$v0_ptr» = ptT
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGI y (basePair σ)) $$ [Hy]
  · iexact Hy
  try wp_auto
  irename «$v1» => HIc
  generalize «$v1_ptr» = ptI
  irename «$v0» => Hmd
  generalize «$v0_ptr» = pm
  irename «$r0» => Hsnp
  generalize «$r0_ptr» = sn
  ipersist HTc
  ipersist HIc
  -- the metadata and the snapshot, by fields
  ihave %Hpmn := typedPointsto_not_null $$ Hmd
  ihave %Hsnn := typedPointsto_not_null $$ Hsnp
  icases typedPointsto_split _ _ _ $$ Hmd with Hmd
  icases typedPointsto_split _ _ _ $$ Hsnp with Hsnp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hmd with ⟨mstate, mCS, mIdx, mTerm, muf, msc, -⟩
  icases Hsnp with ⟨sstate, sData, sMeta, suf, ssc, -⟩
  -- the record's conf state
  ihave #Hy' := Hy
  iunfold walSnapIdTerm at Hy'
  icases Hy' with ⟨%c, #Hroc, %hc⟩
  iunfold walSnapRoC at Hroc
  icases Hroc with ⟨%rpi, %rpt, %rpc, %hyn, #HyI, #HyIc, #HyT, #HyTc, #HyC, #HyCc, #Hyh⟩
  ihave %hpcn := walCsOptRoC_null rpc c.confState $$ HyCc
  try wp_auto
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  try wp_auto
  -- `if walSnaps[idx].ConfState != nil`: the clone, stored into the metadata
  -- (bootstrap restart S4-A, 2026-12-02) at its wire content: the clone keeps the record's unknown fields
  wp_join iprop(∃ (pcs : Loc) (co : Option CSC),
      pm.[raftpb.SnapshotMetadata, go!"ConfState"] ↦ pcs ∗ csOptCC pcs (DFrac.own 1) co ∗
      walSnaps_ptr ↦ sl ∗ idx_ptr ↦ W64 (f : Int) ∗ snapshot_ptr ↦ sn ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦ pm) with [mCS walSnaps idx snapshot sMeta]
    as ⟨%pcs, %co, mCS, Hcs, walSnaps, idx, snapshot, sMeta⟩
  · iexists null, none
    iframe
    simp only [csOptCC]
    try (ipureintro; trivial)
  · try wp_auto
    try simp only [hfb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
      sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
    · iframe #; ipureintro; rw [hfs]; exact hy
    try wp_auto
    obtain ⟨cs0, hcs0⟩ : ∃ cs0, c.confState = some cs0 := by
      cases h : c.confState with
      | none => exact absurd (hpcn.2 h) Hif
      | some cs0 => exact ⟨cs0, rfl⟩
    ihave #Hcs0 : walCsRoC (GF := GF) rpc cs0 $$ []
    · have e : walCsOptRoC (GF := GF) rpc (some cs0) = walCsRoC rpc cs0 := rfl
      rw [← e, ← hcs0]; iexact HyCc
    wp_apply (hClone rpc cs0) $$ [Hcs0] as %p' Hp'
    · iframe #
    try wp_auto
    wp_join_done
    iexists p', some cs0.csc
    iframe
    simp only [csOptCC]
    ileft; iexact Hp'
  -- the metadata and the snapshot made whole
  ihave Hnil1 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.SnapshotMetadata pm _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [mstate msc muf Hnil1] with #Hpbm
  · iframe
  ihave Hsm : smOptCC (GF := GF) pm (DFrac.own 1) (some (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC)) $$ [mCS Hcs mIdx mTerm]
  · simp only [smOptCC, smPtsCC, optCell]
    iexists pcs, ptI, ptT
    isplitr
    · ipureintro; exact Hpmn
    iframe
    iframe #
  ihave Hnil2 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.Snapshot sn _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [sstate ssc suf Hnil2] with #Hpbs
  · iframe
  -- `cfg.Logger.Info("constructed a snapshot from WAL record", ...)`
  wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
  wp_apply hU64 as %f1 -
  try (· iframe #)
  ihave Hsa : ownSnapCC (GF := GF) sn (DFrac.own 1) (⟨none, some (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC), []⟩ : SnapC) $$ [sData sMeta Hsm]
  · simp only [ownSnapCC, bytesCC, smOptCC]
    iexists slice.nil, pm
    isplitr
    · ipureintro; exact Hsnn
    iframe; iframe #
    try (ipureintro; rfl)
  try wp_auto
  wp_apply hSize $$ [$Hppkg $Hsa] as %n Hsa
  wp_apply hInt as %f2 -
  try (· iframe #)
  isimp only [ownSnapCC, bytesCC, smOptCC, smPtsCC] at Hsa
  icases Hsa with ⟨%ds', %pm', %-, sData, %Hds', sMeta, ⟨%pc', %pi', %pt', %Hpmn', HC', Hc', HI', #cI', HT', #cT', #Hpb'⟩, -⟩
  try wp_auto
  wp_apply hCSS $$ [$Hrpb $Hc'] as %str Hc'
  wp_apply hStr as %f3 -
  try (· iframe #)
  try wp_auto
  wp_apply hInt as %f4 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  -- `if snapshot != nil`: taken
  wp_if_destruct
  · exfalso; simp_all
  -- `RecoverSnapshotBackend(cfg, be, snapshot, beExist, beHooks)`
  ihave Hsm : smOptCC (GF := GF) pm' (DFrac.own 1) (some (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC)) $$ [HC' Hc' HI' HT']
  · simp only [smOptCC, smPtsCC]
    iexists pc', pi', pt'
    isplitr
    · ipureintro; exact Hpmn'
    iframe
    iframe #

  ihave #Hview := pureMeta_open_eq (GF := GF) γA.m0 (⊤ \ ↑applyN)
  ihave ⟨HRpre, HstF⟩ : iprop((if beExist then
        iprop(isMetaBackend (rsbBe bo) (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot γo Po bo ∗ applyThread γA s)
            iprop(iprop(token γA.pend ∗ metaSlot γo Po bo) ∗ applyThread γA s) ∗
          iprop(metaSlot γo Po bo ∗ applyThread γA s) ∗
          □ (|={⊤, ⊤ \ ↑applyN}=> ∃ m : MetaCI, pureMeta γA.m0 m ∗ ⌜m.1 = γA.m0.1⌝ ∗
            (pureMeta γA.m0 m ={⊤ \ ↑applyN, ⊤}=∗ True)))
       else iprop(⌜γA.m0.1 = W64 0⌝)) ∗
      (if beExist then iprop(True) else applyThread γA s)) $$ [Hslot Hst]
  · cases beExist
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hst
      ipureintro; exact hbe rfl
    · simp only [↓reduceIte]
      ihave #Hg := bootMetaAt_gate γA γo Po bo (rsbBe bo) s hws $$ Hinv HbM
      iframe Hg Hslot Hst Hview
  wp_apply (hRSB cfg bo sn pm' hk (DFrac.own 1) (DFrac.own 1)
      (SnapMetaC.model (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC)) (some (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC)) beExist γA.m0.1 (⊤ \ ↑applyN) (pureMeta γA.m0)
      iprop(metaSlot γo Po bo ∗ applyThread γA s)
      iprop(iprop(token γA.pend ∗ metaSlot γo Po bo) ∗ applyThread γA s)
      γo P0 W0 Pk0 X Y t Pn D W
      (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn))
      (snapOpenK cl γA π0 Pn) γd R'
      iprop((ghostVar π0.mt (1 : Qp).half π0.m0.1 ∗ dghostVar π0.wr (DFrac.own 1) false ∗
          □ (bootIdx γA.reg γA.dn π0.m0.1 -∗ ⌜π0.m0.1 = W64 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt) ∗ Kr) ∗
        (if beExist then applyThread γA s else iprop(True))) Rh hdd rfl)
    $$ [sMeta Hsm HRpre HRh Hwand] as %be' %err' ⟨sMeta, Hsm, Hr⟩
  · iframe sMeta Hsm HRpre HRh; iframe #
    iintro %hlt HRT HRh
    ihave ⟨HsB, HstB⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗
        (if beExist then applyThread γA s else iprop(True))) $$ [HRT]
    · cases beExist
      · simp only [Bool.false_eq_true, ↓reduceIte]
        isplitl
        · itrivial
        · itrivial
      · simp only [↓reduceIte]; iexact HRT
    ihave Hp := Hwand $$ %hlt HsB HRh %(SnapMetaC.model (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC)) %rfl
    iunfold recSnapPre at Hp
    icases Hp with ⟨Hrec, Hmt, Hwr, #Hsp, HKr⟩
    iframe Hrec Hmt Hwr HKr HstB Hsp
  try dsimp only at *
  ihave #Hsup' : iprop(⌜W64 0 = W64 0 → γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) $$ []
  · icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  icases Hr with (⟨%hsk, HRT, HRh⟩ | ⟨%hlt, HY, ⟨⟨Hmt, Hwr, #Hsp, HKr⟩, HstB⟩, ⟨%D0, Hsv, Hcl⟩, Hres⟩)
  · -- the skip: the old backend kept
    obtain ⟨hle, rfl, rfl⟩ := hsk
    ihave ⟨Hslot, Hst⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗ applyThread γA s)
      $$ [HRT HstF]
    · cases beExist
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe HstF
      · simp only [↓reduceIte]
        iexact HRT
    try wp_auto
    wp_apply (rs_wp_ci_reset hSB γA cil CP s (rsbBe bo) (rsbBe bo) rt hws) $$ [Hst Hown Hrt]
      as ⟨Hst, Hown, Hrt⟩
    · iframe Hst Hown Hrt; iframe #
    cases beExist
    · -- no backend file: no load; the index the backend was opened with is `0`
      have h0 : γA.m0.1 = W64 0 := hbe rfl
      try wp_auto
      iapply HΦ
      iframe Harea Hfiles Htok
      iright
      isplitr
      · ipureintro; rfl
      isplitl [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      ileft
      rw [h0]
      iframe Hst Hown Hrt Hslot HRh
      ipureintro
      rw [← h0]; exact ⟨hle, rfl⟩
    · -- `kvindex := ci.ConsistentIndex()`: the old backend's index, reloaded at its meta view
      simp only [↓reduceIte]
      ihave Hat := applyMetaAt_of_boot γA γo Po bo (rsbBe bo) $$ [Hslot HbM]
      · iframe Hslot HbM
      try wp_auto
      wp_apply (wp_ci_getAt hCIg CP γA cil γo Po bo (rsbBe bo) rt { s with k := W64 0 } hws.1)
        $$ [Hst Hown Hat Hrt] as ⟨Hst, Hown, Hat, Hrt⟩
      · iframe Hst Hown Hat Hrt; iframe #
        icases Hsup with (%h | #h)
        · ileft; ipureintro; intro _; exact h
        · iright; iexact h
      try wp_auto
      wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
      try rw [show ((Option.map SnapMetaC.model (some (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC))).getD metaZero).Index' = σ.base.index' from rfl]
      try wp_auto
      -- `kvindex < snapshot.Metadata.GetIndex()`: no, the backend's index is at least the snapshot's
      have hc : ¬ (uint.Z (ciEff γA (W64 0)) < uint.Z σ.base.index') := by
        simp only [ciEff, ↓reduceIte]; word
      rw [show decide (uint.Z (ciEff γA (W64 0)) < uint.Z σ.base.index') = false from decide_eq_false hc]
      try wp_auto
      have hsl : stLoaded γA { k := W64 0, p := s.p, eff := s.eff, pending := s.pending } =
          { s with k := γA.m0.1 } := by simp [stLoaded]
      rw [hsl]
      iunfold applyMetaAt at Hat
      icases Hat with ⟨-, Hslot, -⟩
      iapply HΦ
      iframe Harea Hfiles Htok
      iright
      isplitr
      · ipureintro; rfl
      isplitl [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      ileft
      iframe Hst Hown Hrt Hslot HRh
      ipureintro
      exact ⟨hle, rfl⟩
  · -- the recovery: the new backend over the snapshot's database
    have hsok := hsok (by simpa [SnapMetaC.model] using hlt)
    ihave Hst : applyThread γA s $$ [HstB HstF]
    · cases beExist
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HstF
      · simp only [↓reduceIte]; iexact HstB
    icases Hcl with (Hcl | %hcl)
    rotate_left
    · exact absurd hsok.2.2 hcl
    icases Hres with (⟨%herr, %b, %γB, %hbe', Hnew, #HhkAt, Hpath, HR', #Hbfile, Hren⟩ | ⟨%herr, -, -⟩)
    rotate_left
    · obtain ⟨-, -, ss, hss⟩ := herr
      exact absurd ⟨hsok.1 ss, hsok.2.1 _ _⟩ hss
    subst herr hbe'
    try wp_auto
    iunfold newPostK at Hnew
    iunfold newPostKM at Hnew
    icases Hnew with ⟨#HnB, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok⟩
    iunfold snapOpenK at HnK
    icases HnK with ⟨HnCls, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
    -- `ci.SetBackend(be)`: the protocol moves to the new backend's names
    have hok : stOk (γA.withPh (futPhys π0 γB)) ⟨W64 0, π0.m0.1, W64 0, false⟩ := by
      refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
    have hle' : uint.Z (ciEff γA s.k) ≤ uint.Z (futPhys π0 γB).m0.1 := by
      rw [bootWinSt_ciEff hws]
      show uint.Z γA.m0.1 ≤ uint.Z π0.m0.1
      rw [hπ0]; word
    -- (bootstrap restart S4-A) a boot swap: the closed backend's batch-lock mirror half, out of its stopped
    -- view, makes the old names dead
    iunfold bStopView at Hsv
    icases Hsv with ⟨HWv, HPk0v, Hsv⟩
    ihave Hsv : bStopView (GF := GF) γo P0 W0 iprop(True) D0 $$ [HWv Hsv]
    · iunfold bStopView; iframe HWv Hsv
    ihave ⟨%x, Hx⟩ := HW0 $$ HPk0v
    wp_apply (wp_ci_swapBoot hSB γA cil s ⟨W64 0, π0.m0.1, W64 0, false⟩ (futPhys π0 γB) jf γcf
        (rsbBe bo) (rsbBe b) rt x rfl rfl hok hle')
      $$ [Hst Hown Hrt Hmt Hwr Htcf Htok Hx] as ⟨Hst, #Hreg', Hfs, Htok, Hown, Hrt⟩
    · iframe Hst Hown Hrt Hmt Hwr Htcf Htok Hx; iframe #
    -- the open token and the write-back tokens back from the futures; a reader slot borrowed for the meta reads
    iunfold futStash at Hfs
    icases Hfs with ⟨Hnwb, Hnop⟩
    ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
    · iunfold backend.bOpen; iframe Hnop HnCls
    icases (backend.bOpen_one_pool γB).1 $$ Hnop1 with ⟨Hoh, Hop, Hos⟩
    have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
    icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
    icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
    ihave Hsl : metaSlot (GF := GF) γB Pn b $$ [HrdM HoM]
    · iunfold metaSlot; iframe HrdM HoM
    ihave HmB := HmetaN $$ HnB Hsl
    cases beExist
    · -- no backend file: no load
      try wp_auto
      iunfold applyMetaAt at HmB
      icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
      iunfold metaSlot at Hsl
      icases Hsl with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hnop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply HΦ
      iframe Harea Hfiles Htok
      iright
      isplitr
      · ipureintro; rfl
      isplitl [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      iright
      iframe HY HKr
      isplitr
      · ipureintro; exact hlt
      isplitl [Hsv Hcl]
      · iexists D0; iframe Hsv Hcl
      iexists b, γB
      isplitr
      · ipureintro; rfl
      iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
      iunfold recSnapNew
      isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok Hnop1 Hnwb]
      · iunfold newPostK
        iunfold newPostKM
        dsimp only
        iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok Hnop1 Hnwb
      iunfold bootMetaAt
      isplitr
      · ipureintro; exact Hbq
      iexact Hmeta
    · -- `kvindex := ci.ConsistentIndex()`: the new backend's index, the snapshot's
      simp only [↓reduceIte]
      try wp_auto
      -- (bootstrap restart S4-A) the new names' opened index, minted as the boot's index: the supply
      ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB))) $$ []
      · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γB)) = consInv γA from rfl]; iexact Hinv
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok (γA.withPh (futPhys π0 γB)) from rfl]
      imod boot_mint (Rw := TRow.triv) (γA.withPh (futPhys π0 γB)) $$ Hinv' Htok Hcu
        with ⟨Htok, Hcu, #Hbi⟩
      ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π0 γB)) ⟨W64 0, π0.m0.1, W64 0, false⟩
        $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      ihave #Hsp' : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt) $$ []
      · iapply Hsp; iexact Hbi
      wp_apply (wp_ci_getAt hCIg CP (γA.withPh (futPhys π0 γB)) cil γB Pn b (rsbBe b) rt
          ⟨W64 0, π0.m0.1, W64 0, false⟩ rfl)
        $$ [Hst Hown HmB Hrt] as ⟨Hst, Hown, HmB, Hrt⟩
      · iframe Hst Hown HmB Hrt
        isplitr
        · iexact HisCI
        isplitr
        · iexact Hinv'
        icases Hsp' with (%h | #h)
        · ileft; ipureintro; intro _; exact h
        · iright; iexact h
      try wp_auto
      wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
      try rw [show ((Option.map SnapMetaC.model (some (⟨co, some σ.base.index', some σ.base.term', []⟩ : SnapMetaC))).getD metaZero).Index' = σ.base.index' from rfl]
      try wp_auto
      have hc : ¬ (uint.Z (ciEff (γA.withPh (futPhys π0 γB)) (W64 0)) < uint.Z σ.base.index') := by
        simp only [ciEff, ↓reduceIte]
        show ¬ (uint.Z π0.m0.1 < uint.Z σ.base.index')
        rw [hπ0]; word
      rw [show decide (uint.Z (ciEff (γA.withPh (futPhys π0 γB)) (W64 0)) < uint.Z σ.base.index') = false
        from decide_eq_false hc]
      try wp_auto
      have hsl : stLoaded (γA.withPh (futPhys π0 γB)) ⟨W64 0, π0.m0.1, W64 0, false⟩ =
          ⟨π0.m0.1, π0.m0.1, W64 0, false⟩ := by simp [stLoaded]
      rw [hsl]
      iunfold applyMetaAt at HmB
      icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
      iunfold metaSlot at Hsl
      icases Hsl with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hnop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      iapply HΦ
      iframe Harea Hfiles Htok
      iright
      isplitr
      · ipureintro; rfl
      isplitl [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      iright
      iframe HY HKr
      isplitr
      · ipureintro; exact hlt
      isplitl [Hsv Hcl]
      · iexists D0; iframe Hsv Hcl
      iexists b, γB
      isplitr
      · ipureintro; rfl
      iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
      iunfold recSnapNew
      isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok Hnop1 Hnwb]
      · iunfold newPostK
        iunfold newPostKM
        dsimp only
        iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok Hnop1 Hnwb
      iunfold bootMetaAt
      isplitr
      · ipureintro; exact Hbq
      iexact Hmeta
end proof

end EtcdGrove
end Perennial
