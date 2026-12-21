/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/recoverSnapshot.lean` (bootstrap restart S4-A, claim #34,
2026-12-02): `recoverSnapshot` over its callees' specs, three of them PROPOSED (`proto.CloneWalCs.spec`,
`proto.SizeSnapshot.spec`, `raftpb.ConfState.String.spec`). Lean-first. (Bootstrap restart S6, 2026-12-03, P2) One proof
for every files form (`recoverSnapshot.wp_proofAtM`, over `wal.ValidSnapshotEntries.specFilesAt`): the canonical spec
at the files not torn (`recoverSnapshot.wp_proof`, over `specFilesR`) and the crash contract's files maybe torn
(`recoverSnapshot.wp_proofT`, over the server's `?` law `wal.ValidSnapshotEntries.tornLaw`).
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.ValidSnapshotEntriesTorn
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

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -8% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 2.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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
    (rt : w64) (hs : bootWinSt γ s) (Lk : TLink GF := TLink.triv) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ applyThread γ s ∗ ciOwner ci b ∗
        ciRaftTerm γ.ci rt ∗ bootTok γ) -∗
      (applyThread γ { s with k := W64 0 } ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ bootTok γ -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hown, Hrt, Hbt⟩ HΦ
  iapply (hSB ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hst Hbt]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_reset_au γ s hs (iprop(ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())) Lk $$ Hinv Hst Hbt
  iintro Hst Hbt Hown Hrt
  iapply HΦ
  iframe

/-- (S6, P2) **The files not torn: `specFilesR`'s instance of `specFilesAt`** (the torn case never given). -/
theorem wal.ValidSnapshotEntries.specFilesAt_R (h : wal.ValidSnapshotEntries.specFilesR (GF := GF) (hG := hG)) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) true (fun _ => walFilesR) walFilesTorn
      (fun _ => iprop(True)) (fun _ => iprop(False)) := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q _ hia hca hpf
  iintro %Φ ⟨#Hpkg, Hzap, Hfiles, HQ, Harea, -, -⟩ HΦ
  wp_apply (h lg a id cid σ Hs qp hia hca hpf) $$ [$Hpkg $Hzap $Hfiles $Harea]
    as %sl %err ⟨Harea, Hfiles, Hr⟩
  iapply HΦ
  iframe Harea HQ
  icases Hr with (%hne | ⟨%ps, %snaps, #Hsl, #Hsn, %hs⟩)
  · ileft; iframe Hfiles; ipureintro; exact hne
  · iright
    iexists ps, snaps
    iframe Hsl Hsn
    isplitr
    · ipureintro; exact hs.1
    ileft
    iframe Hfiles
    ipureintro; exact hs.2

/-- (S6, P2) **The torn law's instance of `specFilesAt`**: the files maybe torn, the member's snapshot directory's
handle, the revival's token `snapSaved γd` (`wal.ValidSnapshotEntries.tornLaw`, the server's `?` law). -/
theorem wal.ValidSnapshotEntries.specFilesAt_T (hT : wal.ValidSnapshotEntries.tornLaw (GF := GF) (hG := hG))
    (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) false (fun _ => walFilesRT) walFilesTorn
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q hnt hia hca hpf
  obtain ⟨rfl, hdir⟩ := hnt rfl
  simp only [↓reduceIte]
  iintro %Φ ⟨#Hpkg, Hzap, Hfiles, HQ, Harea, #Hph, #Hbm⟩ HΦ
  -- (F12 (D1e)) the law is per incarnation: the files' `i`
  iunfold walFilesRT at Hfiles
  icases Hfiles with ⟨%i, Hfiles⟩
  ihave Hfiles : walFilesRTI a i id cid σ Hs $$ [Hfiles]
  · iunfold walFilesRTI; iexact Hfiles
  wp_apply (hT lg a id cid σ Hs qp dd γA γB P bl be γd img Rm i hdir hia hca hpf)
    $$ [$Hpkg $Hzap $Hfiles $Harea $Hbm $Hph] as %sl %err ⟨Harea, Hr⟩
  iapply HΦ
  iframe Harea HQ
  icases Hr with (⟨%hne, Hf⟩ | ⟨%ps, %snaps, #Hsl, #Hsn, %hsne, Hr⟩)
  · ileft
    isplitr
    · ipureintro; exact hne
    iunfold walFilesRT; iexists i; iunfold walFilesRTI at Hf; iexact Hf
  iright
  iexists ps, snaps
  iframe Hsl Hsn
  isplitr
  · ipureintro; exact hsne
  icases Hr with (⟨%hb, Hf⟩ | ⟨%s, %hs, Hf, Ht⟩)
  · ileft
    isplitr
    · ipureintro; exact hb
    iunfold walFilesRT; iexists i; iunfold walFilesRTI at Hf; iexact Hf
  · iright
    iexists s
    isplitr
    · ipureintro; exact ⟨by trivial, hs.1, hs.2⟩
    iframe Hf Ht

/-- (F12 (D1e)) **The torn law's instance at the torn files** (`specFilesAt_T` at the form `walFilesTorn`): the law is
per incarnation (`walFilesRTI`), so the torn witness `walTornI a.dir i` the caller holds stays with the files the base
arm gives back. -/
theorem wal.ValidSnapshotEntries.specFilesAt_TT (hT : wal.ValidSnapshotEntries.tornLaw (GF := GF) (hG := hG))
    (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) false (fun _ => walFilesTorn) walFilesTorn
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q hnt hia hca hpf
  obtain ⟨rfl, hdir⟩ := hnt rfl
  simp only [↓reduceIte]
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hzap, Hfiles, HQ, Harea, #Hph, #Hbm⟩ HΦ
  iunfold walFilesTorn at Hfiles
  icases Hfiles with ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, #Hti⟩
  ihave Hfiles : walFilesRTI a i id cid σ Hs $$ [Hd Hn Hu Hc]
  · iunfold walFilesRTI; iexists d; iframe Hd Hn Hu Hc; ipureintro; exact hf
  wp_apply (hT lg a id cid σ Hs qp dd γA γB P bl be γd img Rm i hdir hia hca hpf)
    $$ [$Hpkg $Hzap $Hfiles $Harea $Hbm $Hph] as %sl %err ⟨Harea, Hr⟩
  iapply HΦ
  iframe Harea HQ
  icases Hr with (⟨%hne, Hf⟩ | ⟨%ps, %snaps, #Hsl, #Hsn, %hsne, Hr⟩)
  · ileft
    isplitr
    · ipureintro; exact hne
    iunfold walFilesRTI at Hf
    icases Hf with ⟨%d', Hd, Hn, Hu, Hc, %hf'⟩
    iunfold walFilesTorn; iexists i, d'; iframe Hd Hn Hu Hc Hti; ipureintro; exact hf'
  iright
  iexists ps, snaps
  iframe Hsl Hsn
  isplitr
  · ipureintro; exact hsne
  icases Hr with (⟨%hb, Hf⟩ | ⟨%s, %hs, Hf, Ht⟩)
  · ileft
    isplitr
    · ipureintro; exact hb
    iunfold walFilesRTI at Hf
    icases Hf with ⟨%d', Hd, Hn, Hu, Hc, %hf'⟩
    iunfold walFilesTorn; iexists i, d'; iframe Hd Hn Hu Hc Hti; ipureintro; exact hf'
  · iright
    iexists s
    isplitr
    · ipureintro; exact ⟨by trivial, hs.1, hs.2⟩
    iframe Hf Ht

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- (S6, P2; B4-R R4 task 4, the recovery's open in any mode, `specAtM`) **`recoverSnapshot` at every files form**
(`recoverSnapshot.specAtM nt Fw Ph Tk`), over
`ValidSnapshotEntries` at that form (`specFilesAt`): the newest pair `p` is the files' base pair (the files back, the
caller's recovery names) or, the files torn, a pair above the base; in the latter case, when `p.1` is above the old
backend's index, the caller's revival wand makes the recovery's names before `RecoverSnapshotBackend` (with the crash
token, `wp_ncfupd`, and a later credit). -/
theorem recoverSnapshot.wp_proofAtM (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) nt Fw FwT Ph Tk)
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
    recoverSnapshot.specAtM (GF := GF) (hG := hG) nt Fw FwT Ph Tk := by
  intro _ _ _inj cfg bo hk cil beExist a id cid σ Hs qp CP γA s rt γo Po P0 W0 Pk0 X Y t cl π0 Pn D W γd R' Kr Rh Lk Ir
    Qm Q c1 s1 F c2 s2 bm Qc Qo Qr bmR QcR QoR QrR Tie hdd hdir hdne hia hca hpf hws hbe hsok hntb hπ0 hc1 hc2
  wp_start as ⟨#Hzlg, Hfiles, Harea, #HisCI, #Hinv, Hst, Hown, Hrt, Htok, #HW0, #Hsup, Hslot, HRh, HQl, Hwand, #HPh,
    Hrev, #Htie⟩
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
  -- (S6) a later credit, for the revival's take
  wp_auto_lc 1
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  -- `wal.ValidSnapshotEntries(cfg.Logger, cfg.WALDir())`
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' (by rw [← hdir]; exact hdne))
    $$ [$Hcfgpkg $DedicatedWALDirF] as -
  rw [← hdir]
  -- (R14) the frame the files are read through, lent by `Rh` for the call
  ihave ⟨HQ, HRhb⟩ := HQl $$ HRh
  wp_apply (hVSE cfg.Logger' a id cid σ Hs qp cfg.DataDir' beExist γA γo Po bo (rsbBe bo) Q
      (fun h => ⟨(hntb h).1, (hntb h).2.1⟩) hia hca hpf) $$ [Hfiles HQ Harea]
    as %sl %err ⟨Harea, HQ, Hr⟩
  · iframe Hfiles HQ Harea
    iframe #
  ihave HRh := HRhb $$ HQ
  cases err with
  | ok ti =>
    -- `ValidSnapshotEntries`' error: `nil, be, err`
    wp_auto
    ihave Hfe : iprop(Fw Q a id cid σ Hs ∨ ⌜nt = false⌝ ∗ FwT a id cid σ Hs) $$ [Hr]
    · icases Hr with (⟨-, Hf⟩ | ⟨%ps, %snaps, -, -, -, Hr⟩)
      · ileft; iexact Hf
      icases Hr with (⟨-, Hf⟩ | ⟨%p, %hp, Hf, -⟩)
      · ileft; iexact Hf
      · iright
        isplitr
        · ipureintro; exact hp.1
        iexact Hf
    iapply HΦ
    iframe Harea Htok
    ileft
    iframe Hfe Hst Hown Hrt Hslot HRh Hwand
    ipureintro
    exact ⟨nofun, rfl, rfl⟩
  | nil =>
  icases Hr with (⟨%hne, -⟩ | ⟨%ps, %snaps, #Hsl, #Hsn, %hsne, Hr⟩)
  · exact absurd rfl hne
  -- (S6) the newest pair `p`: the files' base pair with the files back, or (the files torn) above the base
  ihave ⟨%p, %hsnp, Hfin⟩ : iprop(∃ p : w64 × w64, ⌜walNewestPair snaps = some p⌝ ∗
      ((⌜p = basePair σ⌝ ∗ Fw Q a id cid σ Hs) ∨
       (⌜nt = false ∧ uint.Z σ.base.index' < uint.Z p.1⌝ ∗ FwT a id cid σ Hs ∗
         (Tk p.1 ∨ ⌜uint.Z p.1 ≤ uint.Z γA.m0.1⌝)))) $$ [Hr]
  · icases Hr with (⟨%hb, Hf⟩ | ⟨%p, %hp, Hf, HT⟩)
    · iexists basePair σ
      isplitr
      · ipureintro; exact hb
      ileft
      isplitr
      · ipureintro; rfl
      iexact Hf
    · iexists p
      isplitr
      · ipureintro; exact hp.2.1
      iright
      isplitr
      · ipureintro; exact ⟨hp.1, hp.2.2⟩
      iframe Hf HT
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
  -- the newest record, at the pair `p`
  have hmx := newestSnapIdx_max snaps hsne
  have hpair := newestSnapIdx_pair snaps hsne
  rw [hsnp] at hpair
  injection hpair with hpair
  generalize hf : newestSnapIdx snaps = f at hmx hpair ⊢
  have hfl : f < ps.length := by omega
  obtain ⟨y, hy⟩ : ∃ y, ps[f]? = some y := ⟨_, List.getElem?_eq_getElem hfl⟩
  ihave #Hy : walSnapIdTerm (GF := GF) y p $$ []
  · rw [hpair]; iapply rs_walSnapsAt_lookup ps snaps f y hy $$ Hsn
  have hf0 : 0 ≤ sint.Z (W64 (f : Int)) := by word
  have hfs : (sint.Z (W64 (f : Int))).toNat = f := by word
  have hfb : 0 ≤ sint.Z (W64 (f : Int)) ∧ sint.Z (W64 (f : Int)) < sint.Z sl.len := by
    obtain ⟨h1, h2⟩ := Hsll; constructor <;> word
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGT y p) $$ [Hy]
  · iexact Hy
  try wp_auto
  irename «$v0» => HTc
  generalize «$v0_ptr» = ptT
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGI y p) $$ [Hy]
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
  ihave Hsm : smOptCC (GF := GF) pm (DFrac.own 1) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) $$ [mCS Hcs mIdx mTerm]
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
  ihave Hsa : ownSnapCC (GF := GF) sn (DFrac.own 1) (⟨none, some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC), []⟩ : SnapC) $$ [sData sMeta Hsm]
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
  ihave Hsm : smOptCC (GF := GF) pm' (DFrac.own 1) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) $$ [HC' Hc' HI' HT']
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
            iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗ applyThread γA s) ∗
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
      ihave #Hg := bootMetaAt_gate γA γo Po bo (rsbBe bo) s hws (Lk := Lk) $$ Hinv HbM
      iframe Hg Hslot Hst Hview
  -- (S6) the recovery's names and resources: the caller's (the files' base pair), or, the files torn, the
  -- revival's (above the old backend's index: its update, with the crash token, made here), or none needed (at or
  -- below it: the skip)
  ihave Hrd : iprop(|NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF)
      (γd1 : VDB) (R1 K1 Rh1 : IProp GF) (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
      (bm1 : Fs.Ino → BModeF HasLC.hasLC GF) (Qc1 Qo1 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr1 : Fs.Ino → IProp GF)
      (c1' : Qp) (s1' : Option Qp) (F1 : Fs.Ino → IProp GF),
      ⌜(uint.Z γA.m0.1 < uint.Z p.1 → π1.m0.1 = p.1) ∧ (p = basePair σ ∨ nt = false)⌝ ∗ ⌜fracRest c1' s1'⌝ ∗
      ((⌜p = basePair σ ∧ π1 = π0 ∧ D1 = D ∧ W1 = W ∧ γd1 = γd ∧ R1 = R' ∧ K1 = Kr ∧ Rh1 = Rh ∧ Ir1 = Ir ∧
            Qm1 = Qm ∧ bm1 = bm ∧ Qc1 = Qc ∧ Qo1 = Qo ∧ Qr1 = Qr⌝ ∗
          Fw Q a id cid σ Hs) ∨
        (⌜nt = false ∧ uint.Z σ.base.index' < uint.Z p.1 ∧ (uint.Z p.1 ≤ uint.Z γA.m0.1 → Rh1 = Rh) ∧
            (Ir1 = fun _ => iprop(True)) ∧ (Qm1 = fun _ _ => iprop(True)) ∧ bm1 = bmR p D1 ∧ Qc1 = QcR p ∧
            Qo1 = QoR p ∧ Qr1 = QrR p D1⌝ ∗
          FwT a id cid σ Hs)) ∗
      Rh1 ∗
      (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ -∗ (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh1 -∗
        recSnapPreM cfg bo hk (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) γo P0 W0 Pk0 X Y t
          cl γA π1 Pn D1 W1 γd1 R1 CP rt K1 c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1 Ir1 Qm1
          (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index'))) $$ [Hfin HRh Hwand Hrev Hlc1]
  · icases Hfin with (⟨%hp, Hf⟩ | ⟨%hp, Hf, HT⟩)
    · subst hp
      iintro Hnc
      imodintro
      iframe Hnc
      iexists π0, D, W, γd, R', Kr, Rh, Ir, Qm, bm, Qc, Qo, Qr, c1, s1, F
      isplitr
      · ipureintro
        exact ⟨fun _ => hπ0, Or.inl rfl⟩
      isplitr
      · ipureintro; exact hc1
      isplitl [Hf]
      · ileft
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        iexact Hf
      isplitl [HRh]
      · iexact HRh
      iintro %hlt Hsl HRh
      ihave Hp := Hwand $$ %hlt Hsl HRh
        %(SnapMetaC.model (⟨co, some (basePair σ).1, some (basePair σ).2, []⟩ : SnapMetaC)) %rfl
      iexact Hp
    · by_cases hltp : uint.Z γA.m0.1 < uint.Z p.1
      · icases HT with (HT | %hle)
        rotate_left
        · exfalso; omega
        have hmdI : (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' = p.1 := rfl
        iintro Hnc
        imod Hrev $$ %p %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) %(⟨hmdI, hltp, hp.2⟩ : _ ∧ _ ∧ _)
          HT HRh Hlc1 Hnc with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %c1R, %s1R, %FR, %hπ1, HW⟩
        imodintro
        iframe Hnc
        iexists π1, D1, W1, γd1, R1, K1, iprop(True), (fun _ => iprop(True)), (fun _ _ => iprop(True)), bmR p D1,
          QcR p, QoR p, QrR p D1, c1R, s1R, FR
        isplitr
        · ipureintro; exact ⟨fun _ => hπ1.1, Or.inr hp.1⟩
        isplitr
        · ipureintro; exact hπ1.2
        isplitl [Hf]
        · iright
          isplitr
          · ipureintro; exact ⟨hp.1, hp.2, fun h => absurd h (by omega), rfl, rfl, rfl, rfl, rfl, rfl⟩
          iexact Hf
        isplitr
        · itrivial
        iintro %hlt' Hsl -
        iapply HW $$ Hsl
      · iintro Hnc
        imodintro
        iframe Hnc
        iexists π0, D, W, γd, R', Kr, Rh, (fun _ => iprop(True)), (fun _ _ => iprop(True)), bmR p D, QcR p, QoR p,
          QrR p D, (1 : Qp), (none : Option Qp), (fun _ => iprop(True))
        isplitr
        · ipureintro; exact ⟨fun h => absurd h hltp, Or.inr hp.1⟩
        isplitr
        · ipureintro; rfl
        isplitl [Hf]
        · iright
          isplitr
          · ipureintro; exact ⟨hp.1, hp.2, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          iexact Hf
        isplitl [HRh]
        · iexact HRh
        iintro %h
        exfalso; exact hltp h
  iapply (wp_ncfupd _ _ rfl)
  iintro Hnc
  imod Hrd $$ Hnc with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %Rh1, %Ir1, %Qm1, %bm1, %Qc1, %Qo1, %Qr1, %c1', %s1', %F1,
    %hπ1i, %hfr1, Hfs, HRh1, Hwand1⟩
  imodintro
  iframe Hnc
  wp_apply (hRSB cfg bo sn pm' hk (DFrac.own 1) (DFrac.own 1)
      (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) beExist γA.m0.1 (⊤ \ ↑applyN) (pureMeta γA.m0)
      iprop(metaSlot γo Po bo ∗ applyThread γA s)
      iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗ applyThread γA s)
      γo P0 W0 Pk0 X Y t Pn D1 W1
      (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
      (snapOpenK cl γA π1 Pn D1 Ir1 Qm1) γd1 R1
      -- (T+B1) the apply thread's state in the recovery's frame in both cases (the tie law lends it)
      iprop((ghostVar π1.mt (1 : Qp).half π1.m0.1 ∗ dghostVar π1.wr (DFrac.own 1) false ∗ lsOwn π1 ∗
          □ (bootIdx γA.reg γA.dn π1.m0.1 -∗ ⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) ∗ K1) ∗
        applyThread γA s)
      iprop(Rh1 ∗ (if beExist then iprop(True) else applyThread γA s))
      c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1 (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index')
      hdd rfl hfr1 hc2)
    $$ [sMeta Hsm HRpre HRh1 HstF Hwand1] as %be' %err' ⟨sMeta, Hsm, Hr⟩
  · iframe sMeta Hsm HRpre HRh1 HstF; iframe #
    isplitl [Hwand1]
    · iintro %hlt HRT ⟨HRh, HstF⟩
      ihave ⟨HsB, HstB⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗ applyThread γA s)
        $$ [HRT HstF]
      · cases beExist
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · itrivial
          · iexact HstF
        · simp only [↓reduceIte]; iexact HRT
      ihave Hp := Hwand1 $$ %hlt HsB HRh
      iunfold recSnapPreM at Hp
      icases Hp with ⟨Hrec, Hmt, Hwr, Hls, #Hsp, HKr⟩
      iframe Hrec Hmt Hwr Hls HKr HstB Hsp
    -- (T+B1) RecoverSnapshotBackend's tie law, from the caller's, the apply thread's state lent from the frame
    iintro !> %D0 %hlt ⟨Hsv, HK, HstK⟩
    imod Htie $$ %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' %D0 %hlt [Hsv HstK]
      with ⟨Hsv, HstK, %ht⟩
    · iframe Hsv HstK
    imodintro
    iframe Hsv HK HstK
    ipureintro; exact ht
  try dsimp only at *
  ihave #Hsup' : iprop(⌜W64 0 = W64 0 → γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) $$ []
  · icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  icases Hr with (⟨%hsk, HRT, HRh1, HstF⟩ | ⟨%hlt, HY, ⟨⟨Hmt, Hwr, Hls, #Hsp, HK1⟩, Hst⟩, ⟨%D0, Hsv, Hcl⟩, Hres⟩)
  · -- the skip: the old backend kept
    obtain ⟨hle, rfl, rfl⟩ := hsk
    have hlep : uint.Z p.1 ≤ uint.Z γA.m0.1 := by simpa [SnapMetaC.model] using hle
    ihave ⟨Hslot, Hst⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗ applyThread γA s)
      $$ [HRT HstF]
    · cases beExist
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe HstF
      · simp only [↓reduceIte]
        iexact HRT
    try wp_auto
    wp_apply (rs_wp_ci_reset hSB γA cil CP s (rsbBe bo) (rsbBe bo) rt hws Lk) $$ [Hst Hown Hrt Htok]
      as ⟨Hst, Hown, Hrt, Htok⟩
    · iframe Hst Hown Hrt Htok; iframe #
    cases beExist
    · -- no backend file: no load; the index the backend was opened with is `0`
      have h0 : γA.m0.1 = W64 0 := hbe rfl
      try wp_auto
      ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
          ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, -⟩)
      rotate_left
      · cases (hntb hnt.1).1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      iapply HΦ
      iframe Harea Htok
      iright; ileft
      isplitr
      · ipureintro; rfl
      iframe Hfiles
      isplitl [Hsnap]
      · iexact Hsnap
      ileft
      rw [h0]
      iframe Hst Hown Hrt Hslot HRh1
      ipureintro
      rw [← h0]; exact ⟨hle, rfl⟩
    · -- `kvindex := ci.ConsistentIndex()`: the old backend's index, reloaded at its meta view
      simp only [↓reduceIte]
      ihave Hat := applyMetaAt_of_boot γA γo Po bo (rsbBe bo) $$ [Hslot HbM]
      · iframe Hslot HbM
      try wp_auto
      wp_apply (wp_ci_getAt hCIg CP γA cil γo Po bo (rsbBe bo) rt { s with k := W64 0 } hws.1 Lk
          (bootTok γA) (lkMoveK_boot γA Lk))
        $$ [Hst Hown Hat Hrt Htok] as ⟨Hst, Hown, Hat, Hrt, Htok⟩
      · iframe Hst Hown Hat Hrt Htok; iframe #
        icases Hsup with (%h | #h)
        · ileft; ipureintro; intro _; exact h
        · iright; iexact h
      try wp_auto
      wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
      try rw [show ((Option.map SnapMetaC.model (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))).getD metaZero).Index' = p.1 from rfl]
      try wp_auto
      -- `kvindex < snapshot.Metadata.GetIndex()`: no, the backend's index is at least the snapshot's
      have hc : ¬ (uint.Z (ciEff γA (W64 0)) < uint.Z p.1) := by
        simp only [ciEff, ↓reduceIte]; word
      rw [show decide (uint.Z (ciEff γA (W64 0)) < uint.Z p.1) = false from decide_eq_false hc]
      try wp_auto
      have hsl : stLoaded γA { k := W64 0, p := s.p, eff := s.eff, pending := s.pending } =
          { s with k := γA.m0.1 } := by simp [stLoaded]
      rw [hsl]
      iunfold applyMetaAt at Hat
      icases Hat with ⟨-, Hslot, -⟩
      ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
          ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, Hft⟩)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        iapply HΦ
        iframe Harea Htok
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe Hfiles
        isplitl [Hsnap]
        · iexact Hsnap
        ileft
        iframe Hst Hown Hrt Hslot HRh1
        ipureintro
        exact ⟨hle, rfl⟩
      · obtain rfl := hnt.2.2.1 hlep
        iapply HΦ
        iframe Harea Htok
        iright; iright
        isplitr
        · ipureintro; exact ⟨rfl, hnt.1⟩
        iframe Hft
        iexists p
        isplitr
        · ipureintro; exact hnt.2.1
        isplitl [Hsnap]
        · iexact Hsnap
        ileft
        iframe Hst Hown Hrt Hslot HRh1
        ipureintro
        exact ⟨hlep, rfl⟩
  · -- the recovery: the new backend over the snapshot's database
    have hltp : uint.Z γA.m0.1 < uint.Z p.1 := by simpa [SnapMetaC.model] using hlt
    have hπ1 : π1.m0.1 = p.1 := hπ1i.1 hltp
    have hsok' : storage.snapOpensOk := by
      rcases hπ1i.2 with h | h
      · subst h; exact hsok hltp
      · exact (hntb h).2.2
    icases Hcl with (Hcl | %hcl)
    rotate_left
    · exact absurd hsok'.2.2 hcl
    icases Hres with (⟨%herr, %is, %b, %γB, %i0, %hbe', Hnew, #HhkAt, Hpath, HR', #Hbfile, Hren⟩ | ⟨%herr, -, -⟩)
    rotate_left
    · obtain ⟨-, -, ss, hss⟩ := herr
      exact absurd ⟨hsok'.1 ss, hsok'.2.1 _ _⟩ hss
    subst herr hbe'
    try wp_auto
    iunfold newPostKM at Hnew
    icases Hnew with ⟨#HnB, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
    iunfold snapOpenK at HnK
    icases HnK with ⟨HnCls, HnCk, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
    -- `ci.SetBackend(be)`: the protocol moves to the new backend's names
    have hok : stOk (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩ := by
      refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
    have hle' : uint.Z (ciEff γA s.k) ≤ uint.Z (futPhys π1 γB).m0.1 := by
      rw [bootWinSt_ciEff hws]
      show uint.Z γA.m0.1 ≤ uint.Z π1.m0.1
      rw [hπ1]; word
    -- (bootstrap restart S4-A) a boot swap: the closed backend's batch-lock mirror half, out of its stopped
    -- view, makes the old names dead
    iunfold bStopView at Hsv
    icases Hsv with ⟨HWv, HPk0v, Hsv⟩
    ihave Hsv : bStopView (GF := GF) γo P0 W0 iprop(True) D0 $$ [HWv Hsv]
    · iunfold bStopView; iframe HWv Hsv
    ihave ⟨%x, Hx⟩ := HW0 $$ HPk0v
    ihave Hls : lsOwn (GF := GF) (futPhys π1 γB) $$ [Hls]
    · iunfold lsOwn; iunfold lsOwn at Hls; iexact Hls
    wp_apply (wp_ci_swapBoot hSB γA cil s ⟨W64 0, π1.m0.1, W64 0, false⟩ (futPhys π1 γB) jf γcf
        (rsbBe bo) (rsbBe b) rt x rfl rfl hok hle' (by first | rfl | simp [futPhys]) Lk)
      $$ [Hst Hown Hrt Hmt Hwr Hls Htcf Htok Hx] as ⟨Hst, #Hreg', Hfs', Htok, Hown, Hrt⟩
    · iframe Hst Hown Hrt Hmt Hwr Hls Htcf Htok Hx; iframe #
    -- the open token and the write-back tokens back from the futures; a reader slot borrowed for the meta reads
    iunfold futStash at Hfs'
    icases Hfs' with ⟨Hnwb, Hnop⟩
    ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
    · iunfold backend.bOpen; iframe Hnop HnCls
    icases (backend.bOpen_one_pool γB).1 $$ Hnop1 with ⟨Hoh, Hop, Hos⟩
    have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
    icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
    icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
    ihave Hsl : metaSlot (GF := GF) γB Pn b $$ [HrdM HoM]
    · iunfold metaSlot; iframe HrdM HoM
    ihave #HnBi := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HnB
    ihave HmB := HmetaN $$ HnBi Hsl
    cases beExist
    · -- no backend file: no load
      try wp_auto
      ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
          ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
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
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, -⟩)
      rotate_left
      · cases (hntb hnt.1).1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply HΦ
      iframe Harea Htok
      iright; ileft
      isplitr
      · ipureintro; rfl
      iframe Hfiles
      isplitl [Hsnap]
      · iexact Hsnap
      iright
      iframe HY HK1
      isplitr
      · ipureintro; exact hlt
      isplitl [Hsv Hcl]
      · iexists D0; iframe Hsv Hcl
      iexists is, b, γB, i0
      isplitr
      · ipureintro; rfl
      iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
      iunfold recSnapNewM
      isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
      · iunfold newPostKM
        dsimp only
        iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
      isplitr [HnCk]
      · iunfold bootMetaAt
        isplitr
        · ipureintro; exact Hbq
        iexact Hmeta
      iexact HnCk
    · -- `kvindex := ci.ConsistentIndex()`: the new backend's index, the snapshot's
      simp only [↓reduceIte]
      try wp_auto
      -- (bootstrap restart S4-A) the new names' opened index, minted as the boot's index: the supply
      ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π1 γB)) TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) (γA.withPh (futPhys π1 γB)) TRow.triv Lk = consInv γA TRow.triv Lk
          from rfl]; iexact Hinv
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok (γA.withPh (futPhys π1 γB)) from rfl]
      imod boot_mint (Rw := TRow.triv) (γA.withPh (futPhys π1 γB)) Lk $$ Hinv' Htok Hcu
        with ⟨Htok, Hcu, #Hbi⟩
      ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩
        $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      ihave #Hsp' : iprop(⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) $$ []
      · iapply Hsp; iexact Hbi
      wp_apply (wp_ci_getAt hCIg CP (γA.withPh (futPhys π1 γB)) cil γB Pn b (rsbBe b) rt
          ⟨W64 0, π1.m0.1, W64 0, false⟩ rfl Lk (bootTok (γA.withPh (futPhys π1 γB)))
          (lkMoveK_boot (γA.withPh (futPhys π1 γB)) Lk))
        $$ [Hst Hown HmB Hrt Htok] as ⟨Hst, Hown, HmB, Hrt, Htok⟩
      · iframe Hst Hown HmB Hrt Htok
        isplitr
        · iexact HisCI
        isplitr
        · iexact Hinv'
        icases Hsp' with (%h | #h)
        · ileft; ipureintro; intro _; exact h
        · iright; iexact h
      try wp_auto
      wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
      try rw [show ((Option.map SnapMetaC.model (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))).getD metaZero).Index' = p.1 from rfl]
      try wp_auto
      have hc : ¬ (uint.Z (ciEff (γA.withPh (futPhys π1 γB)) (W64 0)) < uint.Z p.1) := by
        simp only [ciEff, ↓reduceIte]
        show ¬ (uint.Z π1.m0.1 < uint.Z p.1)
        rw [hπ1]; word
      rw [show decide (uint.Z (ciEff (γA.withPh (futPhys π1 γB)) (W64 0)) < uint.Z p.1) = false
        from decide_eq_false hc]
      try wp_auto
      have hsl : stLoaded (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩ =
          ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ := by simp [stLoaded]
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
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, Hft⟩)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        iapply HΦ
        iframe Harea Htok
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe Hfiles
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
        iframe HY HK1
        isplitr
        · ipureintro; exact hlt
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr
        · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewM
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKM
          dsimp only
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr
          · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hnt.2.2.2
        iapply HΦ
        iframe Harea Htok
        iright; iright
        isplitr
        · ipureintro; exact ⟨rfl, hnt.1⟩
        iframe Hft
        iexists p
        isplitr
        · ipureintro; exact hnt.2.1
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
        isplitr
        · ipureintro; exact hltp
        iexists π1, D1, W1, γd1, R1, K1
        isplitr
        · ipureintro; exact hπ1
        iframe HY HK1
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr
        · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewM
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKM
          dsimp only
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr
          · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk

/-- (B4-R R4 task 4) **The plain caller's recovery bundle in the mode form**: `recSnapPre`'s, at the plain modes
(`rsbRecPre_M`). -/
theorem recSnapPre_M (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF)
    (γd : VDB) (R' : IProp GF) (CP : w64 → w64 → w64 → IProp GF) (rt : w64) (Kr : IProp GF)
    (Ir : BNames → IProp GF) (Qm : BNames → w64 → IProp GF) :
    recSnapPre (GF := GF) cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr Ir Qm ⊢
      recSnapPreM cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr
        1 none (fun i => onFs (bbolt.fileHoldsMDurS i D)) 1 none (fun _ => .plain)
        (fun _ => iprop(True)) (fun _ => iprop(True)) (fun i => onFs (bbolt.fileHoldsMDurS i D)) Ir Qm := by
  unfold recSnapPre recSnapPreM
  iintro ⟨Hp, Hmt, Hwr, Hls, #Hsp, HKr⟩
  iframe Hmt Hwr Hls Hsp HKr
  iapply rsbRecPreM_Q
  iapply rsbRecPre_M $$ Hp

/-- (B4-R R4 task 4) **Back from the mode form at the plain modes**: the backend path's claim whole (`bPath_bPathQ`),
`openPre` at any inode, the update and continuation dropped. -/
theorem recSnapPreM_plain (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF)
    (γd : VDB) (R' : IProp GF) (CP : w64 → w64 → w64 → IProp GF) (rt : w64) (Kr : IProp GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr : Fs.Ino → IProp GF) (Ir : BNames → IProp GF)
    (Qm : BNames → w64 → IProp GF) :
    recSnapPreM (GF := GF) cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr
        1 none (fun i => onFs (bbolt.fileHoldsMDurS i D)) 1 none (fun _ => .plain)
        Qc Qo Qr Ir Qm ⊢
      recSnapPre cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr Ir Qm := by
  unfold recSnapPre recSnapPreM rsbRecPre rsbRecPreMQ
  iintro ⟨⟨%Pkh0, %Sv0, %HkC0, #HB, HSC, Hopen, HX, Hreq, Hopre, %js, Hheld, %J, Hpath, -, -⟩, Hmt, Hwr, Hls, #Hsp, HKr⟩
  ihave Hheld := (snapHeldQ_one _ _ _).1 $$ [Hheld]
  · iexists js; iexact Hheld
  iframe Hmt Hwr Hls Hsp HKr
  iexists Pkh0, Sv0, HkC0
  iframe HB HSC Hopen HX Hreq Hheld
  isplitl [Hpath]
  · iapply (bPath_bPathQ _ _).2
    iexists J
    iexact Hpath
  · ispecialize Hopre $$ %J
    iexact Hopre

/-- (B4-R R4 task 4) **`recoverSnapshot.specAt` is `specAtM`'s plain instance**: the modes plain (`1 none`, `fun _ =>
.plain`), the recovery and revival wands through `recSnapPre_M`, the error post's wand back through
`recSnapPreM_plain`, the recovery posts' `openOutM … .plain` the claim `bPath γB.db` (its `dbOpts` part dropped) and
`recSnapNewM … none` `recSnapNew` (`recSnapNew_eq`). -/
theorem recoverSnapshot.specAt_of_M (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (h : recoverSnapshot.specAtM (GF := GF) (hG := hG) nt (fun _ => Fw) walFilesTorn Ph Tk) :
    recoverSnapshot.specAt (GF := GF) (hG := hG) nt Fw Ph Tk := by
  intro _ _ _inj cfg bo hk cil beExist a id cid σ Hs qp CP γA s rt γo Po P0 W0 Pk0 X Y t cl π0 Pn D W γd R' Kr Rh Lk Ir
    Qm hdd hdir hdne hia hca hpf hws hbe hsok hntb hπ0
  have h' := h cfg bo hk cil beExist a id cid σ Hs qp CP γA s rt γo Po P0 W0 Pk0 X Y t cl π0 Pn D W γd R' Kr Rh Lk Ir
    Qm iprop(True) 1 none (fun i => onFs (bbolt.fileHoldsMDurS i D)) 1 none (fun _ => .plain) (fun _ => iprop(True))
    (fun _ => iprop(True))
    (fun i => onFs (bbolt.fileHoldsMDurS i D))
    (fun _ _ _ => .plain) (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ D1 i => onFs (bbolt.fileHoldsMDurS i D1))
    (fun _ _ => True)
    hdd hdir hdne hia hca hpf hws hbe hsok hntb hπ0 rfl rfl
  simp only [openOutM, BModeF.at, BMode.tagOf] at h'
  iintro %Φ ⟨Hpkg, Hzlg, Hfiles, Harea, HisCI, Hinv, Hst, Hown, Hrt, Htok, HW0, Hsup, Hslot, HRh, Hwand, HPh, Hrev⟩ HΦ
  iapply h' $$ [Hpkg Hzlg Hfiles Harea HisCI Hinv Hst Hown Hrt Htok HW0 Hsup Hslot HRh Hwand HPh Hrev]
  · iframe Hpkg Hzlg Hfiles Harea HisCI Hinv Hst Hown Hrt Htok HW0 Hsup Hslot HRh HPh
    isplitr
    · iintro HRh
      isplitr
      · itrivial
      iintro -
      iexact HRh
    isplitl [Hwand]
    · iintro %hlt Hsl HRh %md %hmd
      iapply recSnapPre_M
      iapply Hwand $$ %hlt Hsl HRh %md %hmd
    isplitl [Hrev]
    · iintro %p %md %hp HT HRh Hlc Hnc
      imod Hrev $$ %p %md %hp HT HRh Hlc Hnc with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %hπ1, HW⟩
      imodintro
      iframe Hnc
      iexists π1, D1, W1, γd1, R1, K1, 1, none, (fun i => onFs (bbolt.fileHoldsMDurS i D1))
      isplitr
      · ipureintro; exact ⟨hπ1, rfl⟩
      iintro Hsl
      iapply recSnapPre_M
      iapply HW $$ Hsl
    -- (T+B1) the plain caller's tie is `True`
    iintro !> %j %D0 %_ ⟨Hsv, Hst⟩
    imodintro
    isplitl [Hsv]
    · iexact Hsv
    isplitl [Hst]
    · iexact Hst
    ipureintro; trivial
  inext
  iintro %sn %be %err ⟨Harea, Htok, Hr⟩
  iapply HΦ
  iframe Harea Htok
  icases Hr with (⟨%he, Hf, Hst, Hown, Hrt, Hsl, HRh, Hw⟩ | ⟨%he, Hf, Hsn, Hres⟩ | ⟨%he, Hft, %p, %hp, Hsn, Hres⟩)
  · ileft
    iframe Hf Hst Hown Hrt Hsl HRh
    isplitr
    · ipureintro; exact he
    iintro %hlt Hsl HRh %md %hmd
    iapply recSnapPreM_plain
    iapply Hw $$ %hlt Hsl HRh %md %hmd
  · iright; ileft
    iframe Hf Hsn
    isplitr
    · ipureintro; exact he
    icases Hres with (Hskip | ⟨%hlt, HY, HKr, Hstop, %is, %b, %γB, %i0, %hbe, Hst, Hreg, Hown, Hrt, Hnew, Hhk, ⟨Hpo, -⟩,
      HR', Hbf, Hren⟩)
    · ileft; iexact Hskip
    · iright
      iframe HY HKr Hstop
      isplitr
      · ipureintro; exact hlt
      iexists b, γB
      rw [recSnapNew_eq]
      iframe Hst Hreg Hown Hrt Hnew Hhk Hpo HR' Hbf Hren
      ipureintro; exact hbe
  · iright; iright
    iframe Hft
    isplitr
    · ipureintro; exact he
    iexists p
    iframe Hsn
    isplitr
    · ipureintro; exact hp
    icases Hres with (Hskip | ⟨%hlt, %π1, %D1, %W1, %γd1, %R1, %K1, %hπ1, HY, HK1, Hstop, %is, %b, %γB, %i0, %hbe, Hst, Hreg,
      Hown, Hrt, Hnew, Hhk, ⟨Hpo, -⟩, HR', Hbf, Hren⟩)
    · ileft; iexact Hskip
    · iright
      isplitr
      · ipureintro; exact hlt
      iexists π1, D1, W1, γd1, R1, K1
      iframe HY HK1 Hstop
      isplitr
      · ipureintro; exact hπ1
      iexists b, γB
      rw [recSnapNew_eq]
      iframe Hst Hreg Hown Hrt Hnew Hhk Hpo HR' Hbf Hren
      ipureintro; exact hbe

/-- (S6, P2) **`recoverSnapshot` at every files form**: `wp_proofAtM`'s plain instance (`specAt_of_M`). -/
theorem recoverSnapshot.wp_proofAt (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) nt (fun _ => Fw) walFilesTorn Ph Tk)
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
    recoverSnapshot.specAt (GF := GF) (hG := hG) nt Fw Ph Tk :=
  recoverSnapshot.specAt_of_M nt Fw Ph Tk (recoverSnapshot.wp_proofAtM nt (fun _ => Fw) walFilesTorn Ph Tk hWALDir hVSE hNSE hGT hGI hClone
    hMGI hSize hCSS hU64 hInt hStr hInfo hRSB hSB hCIg)

/-- **`recoverSnapshot` at the files not torn** (the canonical spec; B4-R R6, 2026-12-06: the recovery's open in any
mode): `wp_proofAtM`'s instance, over `specFilesR`. -/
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
    recoverSnapshot.spec (GF := GF) (hG := hG) :=
  recoverSnapshot.wp_proofAtM true (fun _ => walFilesR) walFilesTorn (fun _ => iprop(True)) (fun _ => iprop(False)) hWALDir (wal.ValidSnapshotEntries.specFilesAt_R hVSE) hNSE hGT hGI
    hClone hMGI hSize hCSS hU64 hInt hStr hInfo hRSB hSB hCIg

/-- (S6, P2) **`recoverSnapshot` at the crash contract's files, maybe torn** (B4-R R6, 2026-12-06: the recovery's open
in any mode): `wp_proofAtM`'s instance, over the server's `?` law `wal.ValidSnapshotEntries.tornLaw`. -/
theorem recoverSnapshot.wp_proofT
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hT : wal.ValidSnapshotEntries.tornLaw (GF := GF) (hG := hG))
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
    recoverSnapshot.specT (GF := GF) (hG := hG) := fun γd img Rm =>
  recoverSnapshot.wp_proofAtM false (fun _ => walFilesRT) walFilesTorn
    (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) hWALDir (wal.ValidSnapshotEntries.specFilesAt_T hT γd img Rm) hNSE
    hGT hGI hClone hMGI hSize hCSS hU64 hInt hStr hInfo hRSB hSB hCIg

/-! ### Proof of `recoverSnapshot.specAtMPr` (Track (ii), 2026-12-13) -/

/-- (Track (ii)) **`specFilesR`'s instance of `specFilesAtB`** (the non-torn case). -/
theorem wal.ValidSnapshotEntries.specFilesAtB_R (h : wal.ValidSnapshotEntries.specFilesR (GF := GF) (hG := hG)) :
    wal.ValidSnapshotEntries.specFilesAtB (GF := GF) (hG := hG) true (fun _ => walFilesR) walFilesTorn
      (fun _ => iprop(True)) (fun _ => iprop(False)) := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q _ hia hca hpf
  iintro %Φ ⟨#Hpkg, Hzap, Hfiles, HQ, Harea, -, -⟩ HΦ
  wp_apply (h lg a id cid σ Hs qp hia hca hpf) $$ [$Hpkg $Hzap $Hfiles $Harea]
    as %sl %err ⟨Harea, Hfiles, Hr⟩
  iapply HΦ
  iframe Harea HQ
  icases Hr with (%hne | ⟨%ps, %snaps, #Hsl, #Hsn, %hs⟩)
  · ileft; iframe Hfiles; ipureintro; exact hne
  · iright
    iexists ps, snaps
    iframe Hsl Hsn
    isplitr
    · ipureintro; exact hs.1
    ileft
    iframe Hfiles
    ipureintro; exact hs.2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- (I-B, I-L, Track (ii), 2026-12-13) **`recoverSnapshot` at caller's `(Pr0, PrR, HkR)` and without `nt = false →
beExist = true`**, proved over `wal.ValidSnapshotEntries.specFilesAtB` and `storage.RecoverSnapshotBackend.specPr`. -/
theorem recoverSnapshot.wp_proofAtMPr (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specFilesAtB (GF := GF) (hG := hG) nt Fw FwT Ph Tk)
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
    (hRSB : storage.RecoverSnapshotBackend.specPr (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG)) :
    recoverSnapshot.specAtMPr (GF := GF) (hG := hG) nt Fw FwT Ph Tk := by
  intro _ _ _inj cfg bo hk cil beExist a id cid σ Hs qp CP γA s rt γo Po P0 W0 Pk0 X Y t cl π0 Pn D W γd R' Kr Rh Lk Ir
    Qm Q c1 s1 F c2 s2 bm Qc Qo Qr bmR QcR QoR QrR Tie Pr0 PrR HkR RevOk hdd hdir hdne hia hca hpf hws hbe hsok hntb hπ0 hc1 hc2
  wp_start as ⟨#Hzlg, Hfiles, Harea, #HisCI, #Hinv, Hst, Hown, Hrt, Htok, #HW0, #Hsup, Hslot, HRh, HQl, Hwand, #HPh,
    Hrev, #Htie⟩
  ihave ⟨Hslot, #HbM⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗
      □ (if beExist then bootMetaAt γA γo Po bo (rsbBe bo) else iprop(⌜γA.m0.1 = W64 0⌝))) $$ [Hslot]
  · cases beExist
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl
      · itrivial
      · imodintro; ipureintro; exact hbe rfl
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
  wp_auto_lc 1
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' (by rw [← hdir]; exact hdne))
    $$ [$Hcfgpkg $DedicatedWALDirF] as -
  rw [← hdir]
  ihave ⟨HQ, HRhb⟩ := HQl $$ HRh
  wp_apply (hVSE cfg.Logger' a id cid σ Hs qp cfg.DataDir' beExist γA γo Po bo (rsbBe bo) Q
      (fun h => (hntb h).1) hia hca hpf) $$ [Hfiles HQ Harea]
    as %sl %err ⟨Harea, HQ, Hr⟩
  · iframe Hfiles HQ Harea
    iframe #
  ihave HRh := HRhb $$ HQ
  cases err with
  | ok ti =>
    wp_auto
    ihave Hfe : iprop(Fw Q a id cid σ Hs ∨ ⌜nt = false⌝ ∗ FwT a id cid σ Hs) $$ [Hr]
    · icases Hr with (⟨-, Hf⟩ | ⟨%ps, %snaps, -, -, -, Hr⟩)
      · ileft; iexact Hf
      icases Hr with (⟨-, Hf⟩ | ⟨%p, %hp, Hf, -⟩)
      · ileft; iexact Hf
      · iright
        isplitr
        · ipureintro; exact hp.1
        iexact Hf
    iapply HΦ
    iframe Harea Htok
    ileft
    iframe Hfe Hst Hown Hrt Hslot HRh Hwand
    ipureintro
    exact ⟨nofun, rfl, rfl⟩
  | nil =>
  icases Hr with (⟨%hne, -⟩ | ⟨%ps, %snaps, #Hsl, #Hsn, %hsne, Hr⟩)
  · exact absurd rfl hne
  ihave ⟨%p, %hsnp, Hfin⟩ : iprop(∃ p : w64 × w64, ⌜walNewestPair snaps = some p⌝ ∗
      ((⌜p = basePair σ⌝ ∗ Fw Q a id cid σ Hs) ∨
       (⌜nt = false ∧ uint.Z σ.base.index' < uint.Z p.1⌝ ∗ FwT a id cid σ Hs ∗
         (Tk p.1 ∨ ⌜uint.Z p.1 ≤ uint.Z γA.m0.1⌝)))) $$ [Hr]
  · icases Hr with (⟨%hb, Hf⟩ | ⟨%p, %hp, Hf, HT⟩)
    · iexists basePair σ
      isplitr
      · ipureintro; exact hb
      ileft
      isplitr
      · ipureintro; rfl
      iexact Hf
    · iexists p
      isplitr
      · ipureintro; exact hp.2.1
      iright
      isplitr
      · ipureintro; exact ⟨hp.1, hp.2.2⟩
      iframe Hf HT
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
  have hmx := newestSnapIdx_max snaps hsne
  have hpair := newestSnapIdx_pair snaps hsne
  rw [hsnp] at hpair
  injection hpair with hpair
  generalize hf : newestSnapIdx snaps = f at hmx hpair ⊢
  have hfl : f < ps.length := by omega
  obtain ⟨y, hy⟩ : ∃ y, ps[f]? = some y := ⟨_, List.getElem?_eq_getElem hfl⟩
  ihave #Hy : walSnapIdTerm (GF := GF) y p $$ []
  · rw [hpair]; iapply rs_walSnapsAt_lookup ps snaps f y hy $$ Hsn
  have hf0 : 0 ≤ sint.Z (W64 (f : Int)) := by word
  have hfs : (sint.Z (W64 (f : Int))).toNat = f := by word
  have hfb : 0 ≤ sint.Z (W64 (f : Int)) ∧ sint.Z (W64 (f : Int)) < sint.Z sl.len := by
    obtain ⟨h1, h2⟩ := Hsll; constructor <;> word
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGT y p) $$ [Hy]
  · iexact Hy
  try wp_auto
  irename «$v0» => HTc
  generalize «$v0_ptr» = ptT
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGI y p) $$ [Hy]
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
  ihave %Hpmn := typedPointsto_not_null $$ Hmd
  ihave %Hsnn := typedPointsto_not_null $$ Hsnp
  icases typedPointsto_split _ _ _ $$ Hmd with Hmd
  icases typedPointsto_split _ _ _ $$ Hsnp with Hsnp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hmd with ⟨mstate, mCS, mIdx, mTerm, muf, msc, -⟩
  icases Hsnp with ⟨sstate, sData, sMeta, suf, ssc, -⟩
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
  ihave Hnil1 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.SnapshotMetadata pm _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [mstate msc muf Hnil1] with #Hpbm
  · iframe
  ihave Hsm : smOptCC (GF := GF) pm (DFrac.own 1) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) $$ [mCS Hcs mIdx mTerm]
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
  wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
  wp_apply hU64 as %f1 -
  try (· iframe #)
  ihave Hsa : ownSnapCC (GF := GF) sn (DFrac.own 1) (⟨none, some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC), []⟩ : SnapC) $$ [sData sMeta Hsm]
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
  wp_if_destruct
  · exfalso; simp_all
  ihave Hsm : smOptCC (GF := GF) pm' (DFrac.own 1) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) $$ [HC' Hc' HI' HT']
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
            iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗ applyThread γA s) ∗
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
      ihave #Hg := bootMetaAt_gate γA γo Po bo (rsbBe bo) s hws (Lk := Lk) $$ Hinv HbM
      iframe Hg Hslot Hst Hview
  ihave Hrd : iprop(|NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF)
      (γd1 : VDB) (R1 K1 Rh1 : IProp GF) (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
      (bm1 : Fs.Ino → BModeF HasLC.hasLC GF) (Qc1 Qo1 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr1 : Fs.Ino → IProp GF)
      (c1' : Qp) (s1' : Option Qp) (F1 : Fs.Ino → IProp GF)
      (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
      ⌜(uint.Z γA.m0.1 < uint.Z p.1 → π1.m0.1 = p.1) ∧ (p = basePair σ ∨ nt = false)⌝ ∗ ⌜fracRest c1' s1'⌝ ∗
      ((⌜p = basePair σ ∧ π1 = π0 ∧ D1 = D ∧ W1 = W ∧ γd1 = γd ∧ R1 = R' ∧ K1 = Kr ∧ Rh1 = Rh ∧ Ir1 = Ir ∧
            Qm1 = Qm ∧ bm1 = bm ∧ Qc1 = Qc ∧ Qo1 = Qo ∧ Qr1 = Qr ∧ Pr1 = PrR ∧ Hk1 = HkR⌝ ∗
          Fw Q a id cid σ Hs) ∨
        (⌜nt = false ∧ uint.Z σ.base.index' < uint.Z p.1 ∧ (uint.Z p.1 ≤ uint.Z γA.m0.1 → Rh1 = Rh) ∧
            (Ir1 = fun _ => iprop(True)) ∧ (Qm1 = fun _ _ => iprop(True)) ∧ bm1 = bmR p D1 ∧ Qc1 = QcR p ∧
            Qo1 = QoR p ∧ Qr1 = QrR p D1 ∧ (uint.Z γA.m0.1 < uint.Z p.1 → RevOk Pr1 Hk1)⌝ ∗
          FwT a id cid σ Hs)) ∗
      Rh1 ∗
      (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ -∗ (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh1 -∗
        recSnapPreMPr cfg bo hk (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) γo P0 W0 Pk0 X Y t
          cl γA π1 Pn D1 W1 γd1 R1 CP rt K1 c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1 Ir1 Qm1
          (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index') Pr0 Pr1 Hk1)) $$ [Hfin HRh Hwand Hrev Hlc1]
  · icases Hfin with (⟨%hp, Hf⟩ | ⟨%hp, Hf, HT⟩)
    · subst hp
      iintro Hnc
      imodintro
      iframe Hnc
      iexists π0, D, W, γd, R', Kr, Rh, Ir, Qm, bm, Qc, Qo, Qr, c1, s1, F, PrR, HkR
      isplitr
      · ipureintro
        exact ⟨fun _ => hπ0, Or.inl rfl⟩
      isplitr
      · ipureintro; exact hc1
      isplitl [Hf]
      · ileft
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        iexact Hf
      isplitl [HRh]
      · iexact HRh
      iintro %hlt Hsl HRh
      ihave Hp := Hwand $$ %hlt Hsl HRh
        %(SnapMetaC.model (⟨co, some (basePair σ).1, some (basePair σ).2, []⟩ : SnapMetaC)) %rfl
      iexact Hp
    · by_cases hltp : uint.Z γA.m0.1 < uint.Z p.1
      · icases HT with (HT | %hle)
        rotate_left
        · exfalso; omega
        have hmdI : (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' = p.1 := rfl
        iintro Hnc
        imod Hrev $$ %p %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) %(⟨hmdI, hltp, hp.2⟩ : _ ∧ _ ∧ _)
          HT HRh Hlc1 Hnc with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %c1R, %s1R, %FR, %PrRev, %HkRev, %hπ1, HW⟩
        imodintro
        iframe Hnc
        iexists π1, D1, W1, γd1, R1, K1, iprop(True), (fun _ => iprop(True)), (fun _ _ => iprop(True)), bmR p D1,
          QcR p, QoR p, QrR p D1, c1R, s1R, FR, PrRev, HkRev
        isplitr
        · ipureintro; exact ⟨fun _ => hπ1.1, Or.inr hp.1⟩
        isplitr
        · ipureintro; exact hπ1.2.1
        isplitl [Hf]
        · iright
          isplitr
          · ipureintro; exact ⟨hp.1, hp.2, fun h => absurd h (by omega), rfl, rfl, rfl, rfl, rfl, rfl, fun _ => hπ1.2.2⟩
          iexact Hf
        isplitr
        · itrivial
        iintro %hlt' Hsl -
        iapply HW $$ Hsl
      · iintro Hnc
        imodintro
        iframe Hnc
        iexists π0, D, W, γd, R', Kr, Rh, (fun _ => iprop(True)), (fun _ _ => iprop(True)), bmR p D, QcR p, QoR p,
          QrR p D, (1 : Qp), (none : Option Qp), (fun _ => iprop(True)), (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
        isplitr
        · ipureintro; exact ⟨fun h => absurd h hltp, Or.inr hp.1⟩
        isplitr
        · ipureintro; rfl
        isplitl [Hf]
        · iright
          isplitr
          · ipureintro; exact ⟨hp.1, hp.2, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h hltp⟩
          iexact Hf
        isplitl [HRh]
        · iexact HRh
        iintro %h
        exfalso; exact hltp h
  iapply (wp_ncfupd _ _ rfl)
  iintro Hnc
  imod Hrd $$ Hnc with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %Rh1, %Ir1, %Qm1, %bm1, %Qc1, %Qo1, %Qr1, %c1', %s1', %F1,
    %Pr1, %Hk1, %hπ1i, %hfr1, Hfs, HRh1, Hwand1⟩
  imodintro
  iframe Hnc
  wp_apply (hRSB cfg bo sn pm' hk (DFrac.own 1) (DFrac.own 1)
      (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) beExist γA.m0.1 (⊤ \ ↑applyN) (pureMeta γA.m0)
      iprop(metaSlot γo Po bo ∗ applyThread γA s)
      iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗ applyThread γA s)
      γo P0 W0 Pk0 X Y t Pn D1 W1
      (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
      (snapOpenKR cl γA π1 Pn D1 Ir1 Qm1 Pr1) γd1 R1
      iprop((ghostVar π1.mt (1 : Qp).half π1.m0.1 ∗ dghostVar π1.wr (DFrac.own 1) false ∗ lsOwn π1 ∗
          □ (bootIdx γA.reg γA.dn π1.m0.1 -∗ ⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) ∗ K1) ∗
        applyThread γA s)
      iprop(Rh1 ∗ (if beExist then iprop(True) else applyThread γA s))
      c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1 (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index')
      Pr0 Pr1 Hk1 hdd rfl hfr1 hc2)
    $$ [sMeta Hsm HRpre HRh1 HstF Hwand1] as %be' %err' ⟨sMeta, Hsm, Hr⟩
  · iframe sMeta Hsm HRpre HRh1 HstF; iframe #
    isplitl [Hwand1]
    · iintro %hlt HRT ⟨HRh, HstF⟩
      ihave ⟨HsB, HstB⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗ applyThread γA s)
        $$ [HRT HstF]
      · cases beExist
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · itrivial
          · iexact HstF
        · simp only [↓reduceIte]; iexact HRT
      ihave Hp := Hwand1 $$ %hlt HsB HRh
      iunfold recSnapPreMPr at Hp
      icases Hp with ⟨Hrec, Hmt, Hwr, Hls, #Hsp, HKr⟩
      iframe Hrec Hmt Hwr Hls HKr HstB Hsp
    iintro !> %D0 %hlt ⟨Hsv, HK, HstK⟩
    imod Htie $$ %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' %D0 %hlt [Hsv HstK]
      with ⟨Hsv, HstK, %ht⟩
    · iframe Hsv HstK
    imodintro
    iframe Hsv HK HstK
    ipureintro; exact ht
  try dsimp only at *
  ihave #Hsup' : iprop(⌜W64 0 = W64 0 → γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) $$ []
  · icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  icases Hr with (⟨%hsk, HRT, HRh1, HstF⟩ | ⟨%hlt, HY, ⟨⟨Hmt, Hwr, Hls, #Hsp, HK1⟩, Hst⟩, ⟨%D0, Hsv, Hcl⟩, Hres⟩)
  · obtain ⟨hle, rfl, rfl⟩ := hsk
    have hlep : uint.Z p.1 ≤ uint.Z γA.m0.1 := by simpa [SnapMetaC.model] using hle
    ihave ⟨Hslot, Hst⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗ applyThread γA s)
      $$ [HRT HstF]
    · cases beExist
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe HstF
      · simp only [↓reduceIte]
        iexact HRT
    try wp_auto
    wp_apply (rs_wp_ci_reset hSB γA cil CP s (rsbBe bo) (rsbBe bo) rt hws Lk) $$ [Hst Hown Hrt Htok]
      as ⟨Hst, Hown, Hrt, Htok⟩
    · iframe Hst Hown Hrt Htok; iframe #
    cases beExist
    · have h0 : γA.m0.1 = W64 0 := hbe rfl
      try wp_auto
      ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
          ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, -⟩)
      rotate_left
      · exfalso
        have hgt := hnt.2.1
        rw [h0] at hlep
        word
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      iapply HΦ
      iframe Harea Htok
      iright; ileft
      isplitr
      · ipureintro; rfl
      iframe Hfiles
      isplitl [Hsnap]
      · iexact Hsnap
      ileft
      rw [h0]
      iframe Hst Hown Hrt Hslot HRh1
      ipureintro
      rw [← h0]; exact ⟨hle, rfl⟩
    · simp only [↓reduceIte]
      ihave Hat := applyMetaAt_of_boot γA γo Po bo (rsbBe bo) $$ [Hslot HbM]
      · iframe Hslot HbM
      try wp_auto
      wp_apply (wp_ci_getAt hCIg CP γA cil γo Po bo (rsbBe bo) rt { s with k := W64 0 } hws.1 Lk
          (bootTok γA) (lkMoveK_boot γA Lk))
        $$ [Hst Hown Hat Hrt Htok] as ⟨Hst, Hown, Hat, Hrt, Htok⟩
      · iframe Hst Hown Hat Hrt Htok; iframe #
        icases Hsup with (%h | #h)
        · ileft; ipureintro; intro _; exact h
        · iright; iexact h
      try wp_auto
      wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
      try rw [show ((Option.map SnapMetaC.model (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))).getD metaZero).Index' = p.1 from rfl]
      try wp_auto
      have hc : ¬ (uint.Z (ciEff γA (W64 0)) < uint.Z p.1) := by
        simp only [ciEff, ↓reduceIte]; word
      rw [show decide (uint.Z (ciEff γA (W64 0)) < uint.Z p.1) = false from decide_eq_false hc]
      try wp_auto
      have hsl : stLoaded γA { k := W64 0, p := s.p, eff := s.eff, pending := s.pending } =
          { s with k := γA.m0.1 } := by simp [stLoaded]
      rw [hsl]
      iunfold applyMetaAt at Hat
      icases Hat with ⟨-, Hslot, -⟩
      ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
          ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, Hft⟩)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        iapply HΦ
        iframe Harea Htok
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe Hfiles
        isplitl [Hsnap]
        · iexact Hsnap
        ileft
        iframe Hst Hown Hrt Hslot HRh1
        ipureintro
        exact ⟨hle, rfl⟩
      · obtain rfl := hnt.2.2.1 hlep
        iapply HΦ
        iframe Harea Htok
        iright; iright
        isplitr
        · ipureintro; exact ⟨rfl, hnt.1⟩
        iframe Hft
        iexists p
        isplitr
        · ipureintro; exact hnt.2.1
        isplitl [Hsnap]
        · iexact Hsnap
        ileft
        iframe Hst Hown Hrt Hslot HRh1
        ipureintro
        exact ⟨hlep, rfl⟩
  · have hltp : uint.Z γA.m0.1 < uint.Z p.1 := by simpa [SnapMetaC.model] using hlt
    have hπ1 : π1.m0.1 = p.1 := hπ1i.1 hltp
    have hsok' : storage.snapOpensOk := by
      rcases hπ1i.2 with h | h
      · subst h; exact hsok hltp
      · exact (hntb h).2
    icases Hcl with (Hcl | %hcl)
    rotate_left
    · exact absurd hsok'.2.2 hcl
    icases Hres with (⟨%herr, %is, %b, %γB, %i0, %hbe', Hnew, #HhkAt, Hpath, HR', #Hbfile, Hren⟩ | ⟨%herr, -, -⟩)
    rotate_left
    · obtain ⟨-, -, ss, hss⟩ := herr
      exact absurd ⟨hsok'.1 ss, hsok'.2.1 _ _⟩ hss
    subst herr hbe'
    try wp_auto
    iunfold newPostKM at Hnew
    icases Hnew with ⟨#HnB, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
    iunfold snapOpenKR at HnK
    icases HnK with ⟨HnCls, HnCk, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
    have hok : stOk (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩ := by
      refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
    have hle' : uint.Z (ciEff γA s.k) ≤ uint.Z (futPhys π1 γB).m0.1 := by
      rw [bootWinSt_ciEff hws]
      show uint.Z γA.m0.1 ≤ uint.Z π1.m0.1
      rw [hπ1]; word
    iunfold bStopView at Hsv
    icases Hsv with ⟨HWv, HPk0v, Hsv⟩
    ihave Hsv : bStopView (GF := GF) γo P0 W0 iprop(True) D0 $$ [HWv Hsv]
    · iunfold bStopView; iframe HWv Hsv
    ihave ⟨%x, Hx⟩ := HW0 $$ HPk0v
    ihave Hls : lsOwn (GF := GF) (futPhys π1 γB) $$ [Hls]
    · iunfold lsOwn; iunfold lsOwn at Hls; iexact Hls
    wp_apply (wp_ci_swapBoot hSB γA cil s ⟨W64 0, π1.m0.1, W64 0, false⟩ (futPhys π1 γB) jf γcf
        (rsbBe bo) (rsbBe b) rt x rfl rfl hok hle' (by first | rfl | simp [futPhys]) Lk)
      $$ [Hst Hown Hrt Hmt Hwr Hls Htcf Htok Hx] as ⟨Hst, #Hreg', Hfs', Htok, Hown, Hrt⟩
    · iframe Hst Hown Hrt Hmt Hwr Hls Htcf Htok Hx; iframe #
    iunfold futStash at Hfs'
    icases Hfs' with ⟨Hnwb, Hnop⟩
    ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
    · iunfold backend.bOpen; iframe Hnop HnCls
    icases (backend.bOpen_one_pool γB).1 $$ Hnop1 with ⟨Hoh, Hop, Hos⟩
    have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
    icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
    icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
    ihave Hsl : metaSlot (GF := GF) γB Pn b $$ [HrdM HoM]
    · iunfold metaSlot; iframe HrdM HoM
    ihave #HnBi := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr1 γB) $$ HnB
    ihave HmB := HmetaN $$ HnBi Hsl
    cases beExist
    · try wp_auto
      ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
          ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
      · iexists co
        iunfold ownSnapCC
        iexists ds', pm'
        isplitr
        · ipureintro; exact Hsnn
        iframe sData sMeta Hsm Hpbs
        simp only [bytesCC]
        ipureintro; exact Hds'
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
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, Hft⟩)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        simp only [Bool.false_eq_true, ↓reduceIte]
        iapply HΦ
        iframe Harea Htok
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe Hfiles
        isplitl [Hsnap]
        · iexact Hsnap
        iright
        iframe HY HK1
        isplitr
        · ipureintro; exact hlt
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr
        · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPr
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKM
          dsimp only
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr
          · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hRevOk⟩ := hnt.2.2.2
        simp only [Bool.false_eq_true, ↓reduceIte]
        iapply HΦ
        iframe Harea Htok
        iright; iright
        isplitr
        · ipureintro; exact ⟨rfl, hnt.1⟩
        iframe Hft
        iexists p
        isplitr
        · ipureintro; exact hnt.2.1
        isplitl [Hsnap]
        · iexact Hsnap
        iright
        isplitr
        · ipureintro; exact hltp
        iexists π1, D1, W1, γd1, R1, K1, Pr1, Hk1
        isplitr
        · ipureintro; exact ⟨hπ1, hRevOk hltp⟩
        iframe HY HK1
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr
        · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPr
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKM
          dsimp only
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr
          · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk
    · simp only [↓reduceIte]
      try wp_auto
      ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π1 γB)) TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) (γA.withPh (futPhys π1 γB)) TRow.triv Lk = consInv γA TRow.triv Lk
          from rfl]; iexact Hinv
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok (γA.withPh (futPhys π1 γB)) from rfl]
      imod boot_mint (Rw := TRow.triv) (γA.withPh (futPhys π1 γB)) Lk $$ Hinv' Htok Hcu
        with ⟨Htok, Hcu, #Hbi⟩
      ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩
        $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      ihave #Hsp' : iprop(⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) $$ []
      · iapply Hsp; iexact Hbi
      wp_apply (wp_ci_getAt hCIg CP (γA.withPh (futPhys π1 γB)) cil γB Pn b (rsbBe b) rt
          ⟨W64 0, π1.m0.1, W64 0, false⟩ rfl Lk (bootTok (γA.withPh (futPhys π1 γB)))
          (lkMoveK_boot (γA.withPh (futPhys π1 γB)) Lk))
        $$ [Hst Hown HmB Hrt Htok] as ⟨Hst, Hown, HmB, Hrt, Htok⟩
      · iframe Hst Hown HmB Hrt Htok
        isplitr
        · iexact HisCI
        isplitr
        · iexact Hinv'
        icases Hsp' with (%h | #h)
        · ileft; ipureintro; intro _; exact h
        · iright; iexact h
      try wp_auto
      wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
      try rw [show ((Option.map SnapMetaC.model (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))).getD metaZero).Index' = p.1 from rfl]
      try wp_auto
      have hc : ¬ (uint.Z (ciEff (γA.withPh (futPhys π1 γB)) (W64 0)) < uint.Z p.1) := by
        simp only [ciEff, ↓reduceIte]
        show ¬ (uint.Z π1.m0.1 < uint.Z p.1)
        rw [hπ1]; word
      rw [show decide (uint.Z (ciEff (γA.withPh (futPhys π1 γB)) (W64 0)) < uint.Z p.1) = false
        from decide_eq_false hc]
      try wp_auto
      have hsl : stLoaded (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩ =
          ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ := by simp [stLoaded]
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
      icases Hfs with (⟨%heq, Hfiles⟩ | ⟨%hnt, Hft⟩)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        iapply HΦ
        iframe Harea Htok
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe Hfiles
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
        iframe HY HK1
        isplitr
        · ipureintro; exact hlt
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr
        · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPr
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKM
          dsimp only
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr
          · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hRevOk⟩ := hnt.2.2.2
        iapply HΦ
        iframe Harea Htok
        iright; iright
        isplitr
        · ipureintro; exact ⟨rfl, hnt.1⟩
        iframe Hft
        iexists p
        isplitr
        · ipureintro; exact hnt.2.1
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
        isplitr
        · ipureintro; exact hltp
        iexists π1, D1, W1, γd1, R1, K1, Pr1, Hk1
        isplitr
        · ipureintro; exact ⟨hπ1, hRevOk hltp⟩
        iframe HY HK1
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr
        · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPr
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKM
          dsimp only
          iframe HnB HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr
          · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk

end proof

end EtcdGrove
end Perennial
