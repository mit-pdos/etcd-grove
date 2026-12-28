/-
(B4-R R4 point 3, Q3, 2026-12-05) **`OpenSnapshotBackend` for a plain caller**: `storage.OpenSnapshotBackend.spec`
(generalized in place: the rename's commit lent to the caller, the open in any mode) at the plain update
(`renStep_plain`), the plain mode and the plain continuation (`fileAtI_durS_fileAt`, `fileAt_fileHolds`), its text as before
the generalization (word for word), for `applySnapshot` and `RecoverSnapshotBackend.spec_plain`. A defs-tier module:
a lemma over the spec.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `storage.OpenSnapshotBackend.spec` at a plain caller (see the file header). -/
theorem storage.OpenSnapshotBackend.spec_plain (hOSB : storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG)) :
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γo : VDB)
    (R' : IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  (o.map SnapMetaC.model).getD metaZero = md →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') D R' ∗ bPath γo (config.backendPathOf cfg.DataDir') ∗
      openPre cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P D W Pk K .plain }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend)) (Val #cfg))
      (Val #ss)) (Val #sn)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (b : Loc) (γ : BNames),
          ⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
          newPostK γ P W Pk K b D ∗
          hooksAt b (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
          bPath γ.db (config.backendPathOf cfg.DataDir') ∗ R' ∗
          bFile γ (config.backendPathOf cfg.DataDir') ∗
          renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
            (config.backendPathOf cfg.DataDir')) ∨
       (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧
          ¬ (snap.dirReadOk ss ∧
            renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir'))⌝ ∗
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') D R' ∗ bPath γo (config.backendPathOf cfg.DataDir'))) }} := by
  intro _ _ cfg ss sn mp hk dq dq' md o P D W Pk K γo R' hdd hmo
  iintro %Φ ⟨Hpkg, Hss, Hmdp, Hsm, Hhd, Hpo, Hpre⟩ HΦ
  -- ((J1)) the claim's directory named
  icases (bPath_bPathQ _ _).1 $$ Hpo with ⟨%J, Hpo⟩
  -- (M′) the snapshot file's claim whole in code (`1 none`) with the settled durable file (`snapHeldQ_one`)
  icases (snapHeldQ_one _ _ _).2 $$ Hhd with ⟨%js, Hhd⟩
  have h' := hOSB cfg ss sn mp hk dq dq' md o P D W Pk K γo R' 1 none js (fun i => onFs (bbolt.fileHoldsMDurS i D)) 1 none J
    (fun _ => .plain) (fun _ => iprop(True)) (fun _ => iprop(True))
    (fun i => onFs (bbolt.fileHoldsMDurS i D)) (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    hdd hmo rfl rfl
  simp only [newFileM, openOutM, BModeF.at, BMode.tagOf] at h'
  iapply h' $$ [$Hpkg $Hss $Hmdp $Hsm $Hhd $Hpo Hpre]
  · isplitl [Hpre]
    · iintro %_
      iapply openPreR_of_openPre
      iexact Hpre
    isplitr
    · iintro %_
      iapply renStep_drop
      iapply renStep_plain
    · iintro %is Hf - Hnc
      imodintro
      iframe Hnc
      isplitl
      rotate_left
      · itrivial
      iapply fileAt_fileHolds
      iapply fileAtI_durS_fileAt
      iapply fileAtID_fileAtI $$ Hf
  inext
  iintro %be %err ⟨Hmdp, Hsm, Hr⟩
  iapply HΦ
  iframe Hmdp Hsm
  icases Hr with (⟨%he, %is, %b, %γ, %i0, %hb, Hnew, #Hhka, ⟨Hpo, -⟩, HR', -, #Hbf, Hdur⟩ | Herr)
  · ileft
    isplitr
    · ipureintro; exact he
    iexists b, γ
    rw [newPostK_eq]
    iframe Hnew Hhka Hpo HR' Hbf Hdur
    ipureintro; exact hb
  · iright
    icases Herr with ⟨%he, Hhd, Hpo⟩
    ihave Hhd := (snapHeldQ_one _ _ _).1 $$ [Hhd]
    · iexists js; iexact Hhd
    iframe Hhd
    isplitr
    · ipureintro; exact he
    iapply (bPath_bPathQ _ _).2
    iexists J
    iexact Hpo

end spec

end EtcdGrove
end Perennial
