/- Lean-first (no Rocq counterpart).

**Real `storage.storage.Release` (`ReleaseSnapDBs` caller) wired over `snapEntry.snapDirInvHEL` and `rmRunB0`**
(I-S, D64; v6/v6.1 snapshot track, #92 7659949689, 7660073931).

Side proof module (0 existing specs edited, 0 TCB rows moved):
1. `ReleaseSnapDBs.specE`: exact `snap.Snapshotter.ReleaseSnapDBs.spec` parameterized over `snapDirInvHEL`
   in place of `snapDirInvH` (discharged on `snapDirBodyEL` by `snapDirBodyEL_unlink`, keeping `S` certified
   across the unsynced pending-absence window).
2. `storage.storage.Release.specE` & **`storage.storage.Release.wp_proofE`**: proves the **REAL Goose body
   `go_etcd_io.etcd.server.v3.storage.storage.Release`** directly over `snapDirInvHEL` and `ReleaseSnapDBs.specE`.
3. **`storage_release_born_run`**: end-to-end born-store caller discharge at `Rm := rmRunB0 γf γrm WLb`
   using `ghostMapAuth_insert_below` + `rmRunB0_below_release`, handling the `j = W64 0` boundary of
   `ReleaseSnapDBs` cleanly while updating the `.run` arm's released-key ghost map `γrm` disjoint from
   `daRelease (uint.nat md.Index') d`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepEL
public import Proof.go_etcd_io.etcd.server.v3.storage.StorageRep
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReleaseLockTo
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapEntry

open Iris Iris.BI Iris.ProofMode storage go_etcd_io.raft.v3 snap
open Fs WalEnc WalFs

section releaseE
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable {Sio : IoSet} [FsStepSat (NoIoErr Sio)]

/-- **`ss.ReleaseSnapDBs(sn)` over `snapDirInvHEL`** (exact counterpart to `snap.Snapshotter.ReleaseSnapDBs.spec`
with `snapDirInvHEL` in place of `snapDirInvH`; 0 TCB moves). -/
abbrev ReleaseSnapDBs.specE : Prop :=
  ∀ (ss sn mp : Loc) (sd : GoString) (dq dq' : DFrac) (md : SnapshotMetadataM) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter ss sd ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
      snapDirInvHEL sd γd img Rm ∗
      □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) }}
    (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"ReleaseSnapDBs")) (Val #sn))
  {{ (err : GoInterface), RET #err;
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
      ⌜err = GoInterface.nil ∨ ¬ dirReadOk ss⌝ }}

/-- **`(*storage.storage).Release(sn)` over `snapDirInvHEL`** (exact counterpart to `storage.storage.Release.spec`
with `snapDirInvHEL` in place of `snapDirInvH`; 0 TCB moves). -/
abbrev storage.Release.specE (P : WalPbIn GF) (Mr : WalMarshal) : Prop :=
  ∀ (p ss : Loc) (R : Roots) (jr : Ino) (r : GoString) (w : Loc) (dir : GoString) (γ : WalShN) (q : Qp)
    (sn mp : Loc) (dq dq' : DFrac) (md : SnapshotMetadataM) (sd : GoString) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (t : w64) (i n : Nat) (cs : ConfStateM)
    (Q : WalDur → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      storageOver p w ss ∗ storageRd p w ∗ isSnapshotter ss sd ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
      snapDirInvHEL sd γd img Rm ∗
      □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ walOpenWS Sio P Mr w dir γ q ∗ WalFs.walSyncedLb dir γ.inc n ∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir γ.inc d ∗
          ⌜(∃ al, d.H[i]? = some (WalOpG.snap ⟨cs, md.Index', t⟩ al)) ∧ i < n⌝ }> @ walAuMask, ∅
        <{ WalFs.walDiskAtI dir γ.inc { d with unl := max d.unl (walReleasePos (d.H.map WalOpG.toM) md.Index') },
          COMM Q d }> }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.storage.ty @!!
      go!"Release")) (Val #sn))
  {{ (err : GoInterface), RET #err; storageRd p w ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
      walOpenWS Sio P Mr w dir γ q ∗ (∃ d : WalDur, Q d) ∗
      ⌜err = GoInterface.nil ∨ ¬ dirReadOk ss⌝ }}

/-- **Proof of the REAL Goose `(*storage.storage).Release` over `snapDirInvHEL`** (I-S, D64). -/
theorem storage.Release.wp_proofE (P : WalPbIn GF) (Mr : WalMarshal)
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_ReleaseLockTo : go_etcd_io.etcd.server.v3.storage.wal.WAL.ReleaseLockTo.spec (Sio := Sio) P Mr)
    (wp_ReleaseSnapDBs : ReleaseSnapDBs.specE (GF := GF) (hG := hG)) :
    storage.Release.specE (Sio := Sio) P Mr := by
  intro p ss R jr r w dir γ q sn mp dq dq' md sd γd img Rm t i n cs Q
  wp_start as ⟨#Hover, Hrd, #Hss, HM, Hsm, #Hinv, #HRm, #Harea, Hws, #Hsyn, HAU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hsnp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
  · iPkgInit
  iunfold storageOver at Hover
  icases Hover with ⟨#Hs, #Hguard⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  iunfold storageRd at Hrd
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hrl, >HP⟩
  iunfold storagePw at HP
  (try wp_auto)
  wp_apply wp_GetIndex $$ [$Hrpb $Hsm] as Hsm
  (try wp_auto)
  wp_apply (wp_ReleaseLockTo R jr r w dir γ q md.Index' t i n cs Q) $$ [$Harea $Hws $Hsyn $HAU]
    as %err ⟨%Herr, Hws, HQ⟩
  subst Herr
  (try wp_auto)
  wp_apply (wp_ReleaseSnapDBs ss sn mp sd dq dq' md γd img Rm) $$ [$Hsnp $Hss $HM $Hsm $Hinv $HRm]
    as %err ⟨HM, Hsm, %Herr⟩
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hrl HP]
  · inext; iunfold storagePw; iexact HP
  iintro Hrd
  wp_auto
  iapply HΦ
  iunfold storageRd
  iframe
  ipureintro; exact Herr

/-- **End-to-end born-store caller of `storage.Release` over `snapDirInvHEL` and `rmRunB0`** (I-S, D64):
batch-updates the `.run` arm's released-key map `γrm` via `ghostMapAuth_insert_below`, mints
`□ ∀ j : w64, uint.Z j < uint.Z md.Index' -∗ rmRunB0 γf γrm WLb j` (including `j = W64 0`!) via
`rmRunB0_below_release`, and runs the REAL `(*storage.storage).Release` over `snapDirInvHEL`. -/
theorem storage_release_born_run (P : WalPbIn GF) (Mr : WalMarshal)
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_ReleaseLockTo : go_etcd_io.etcd.server.v3.storage.wal.WAL.ReleaseLockTo.spec (Sio := Sio) P Mr)
    (wp_ReleaseSnapDBs : ReleaseSnapDBs.specE (GF := GF) (hG := hG))
    (p ss : Loc) (R : Roots) (jr : Ino) (r : GoString) (w : Loc) (dir : GoString) (γ : WalShN) (q : Qp)
    (sn mp : Loc) (dq dq' : DFrac) (md : SnapshotMetadataM) (sd : GoString) (γd γf γrm : GName)
    (img : w64 → backend.Data → IProp GF) (WLb : Nat → IProp GF)
    (relSet : GMap w64 Unit) (t : w64) (i n : Nat) (cs : ConfStateM) (Q : WalDur → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
        storageOver p w ss ∗ storageRd p w ∗ isSnapshotter ss sd ∗
        sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
        snapDirInvHEL sd γd img (rmRunB0 γf γrm WLb) ∗
        ghostMapAuth γrm 1 relSet ∗
        □ (∀ k : w64, ⌜relSet !! k ≠ none⌝ → ghostMapElem γrm k DFrac.discard ()) ∗
        (□ ∀ j : Nat, ⌜0 < j ∧ j < uint.nat md.Index'⌝ → WLb j) ∗
        monoNatLbOwn γf (uint.nat md.Index') ∗
        WalFs.walAreaOk walCodec Mr R jr r ∗ walOpenWS Sio P Mr w dir γ q ∗ WalFs.walSyncedLb dir γ.inc n ∗
        AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir γ.inc d ∗
            ⌜(∃ al, d.H[i]? = some (WalOpG.snap ⟨cs, md.Index', t⟩ al)) ∧ i < n⌝ }> @ walAuMask, ∅
          <{ WalFs.walDiskAtI dir γ.inc { d with unl := max d.unl (walReleasePos (d.H.map WalOpG.toM) md.Index') },
            COMM Q d }> }}
      (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.storage.ty @!!
        go!"Release")) (Val #sn))
    {{ (err : GoInterface), RET #err; storageRd p w ∗
        sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
        walOpenWS Sio P Mr w dir γ q ∗ (∃ d : WalDur, Q d) ∗
        (∃ relSet' : GMap w64 Unit,
          ghostMapAuth γrm 1 relSet' ∗
          □ (∀ k : w64, ⌜relSet' !! k ≠ none⌝ → ghostMapElem γrm k DFrac.discard ()) ∗
          ⌜∀ k : w64, relSet' !! k ≠ none ↔ relSet !! k ≠ none ∨ uint.nat k < uint.nat md.Index'⌝) ∗
        ⌜err = GoInterface.nil ∨ ¬ dirReadOk ss⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hover, Hrd, #Hss, HM, Hsm, #Hinv, HrelA, #HrelE, #Hwl, #Hfl, #Harea, Hws, #Hsyn, HAU⟩ HΦ
  iapply wp_fupd
  imod ghostMapAuth_insert_below γrm md.Index' relSet $$ [HrelA]
    with ⟨%relSet', HrelA', #HrelE', %hdom', #HrelBelow⟩
  · iframe HrelA HrelE
  ihave #HRm : □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ rmRunB0 (GF := GF) γf γrm WLb j) $$ []
  · iapply rmRunB0_below_release γf γrm WLb md.Index' $$ []
    iframe Hwl Hfl HrelBelow
  wp_apply (storage.Release.wp_proofE P Mr wp_GetIndex wp_ReleaseLockTo wp_ReleaseSnapDBs
      p ss R jr r w dir γ q sn mp dq dq' md sd γd img (rmRunB0 γf γrm WLb) t i n cs Q)
    $$ [$Hpkg $Hover $Hrd $Hss $HM $Hsm $Hinv $HRm $Harea $Hws $Hsyn $HAU]
    as %err ⟨Hrd, HM, Hsm, Hws, HQ, %Herr⟩
  imodintro
  iapply HΦ
  iframe Hrd HM Hsm Hws HQ
  isplitl [HrelA']
  · iexists relSet'; iframe HrelA' HrelE'; ipureintro; exact hdom'
  · ipureintro; exact Herr

end releaseE

end snapEntry
end EtcdGrove
end Perennial
