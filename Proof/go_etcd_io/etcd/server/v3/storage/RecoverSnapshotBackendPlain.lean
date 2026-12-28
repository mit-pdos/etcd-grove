/-
(B4-R R4 point 3, Q3, 2026-12-05) **`RecoverSnapshotBackend` for a plain caller**: `storage.RecoverSnapshotBackend.spec`
(generalized in place with `OpenSnapshotBackend.spec`) at the plain mode, update and continuation (`rsbRecPre_M`), its
text as before the generalization (word for word), for `recoverSnapshot`. A defs-tier module: a lemma over the spec.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend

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

/-- `storage.RecoverSnapshotBackend.spec` at a plain caller (see the file header). -/
theorem storage.RecoverSnapshotBackend.spec_plain
    (hRSB : storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG)) :
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (beExist : Bool) (c : w64)
    (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' Kr Rh : IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  -- (bootstrap restart S4-A, 2026-12-02) the metadata at its wire content `o`, whose model is `md`
  (o.map SnapMetaC.model).getD metaZero = md →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk cfg.Logger' ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      (if beExist then
        iprop(isMetaBackend (rsbBe bo) E View RT BL ∗ RT ∗
          □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜m.1 = c⌝ ∗ (View m ={E,⊤}=∗ True)))
       else iprop(⌜c = W64 0⌝)) ∗ Rh ∗
      (⌜uint.Z c < uint.Z md.Index'⌝ -∗ (if beExist then RT else iprop(True)) -∗ Rh -∗
        rsbRecPre cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' ∗ Kr) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend))
      (Val #cfg)) (Val #(rsbBe bo))) (Val #sn)) (Val #beExist)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜uint.Z md.Index' ≤ uint.Z c ∧ be = rsbBe bo ∧ err = GoInterface.nil⌝ ∗
          (if beExist then RT else iprop(True)) ∗ Rh) ∨
       (⌜uint.Z c < uint.Z md.Index'⌝ ∗ Y ∗ Kr ∗
          (∃ D0 : Data, bStopView γo P0 W0 Pk0 D0 ∗ (bClosedM γo t D0 ∨ ⌜¬ dbCloseOk⌝)) ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (b : Loc) (γ : BNames),
              ⌜be = rsbBe b⌝ ∗ newPostK γ P W Pk K b D ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              bPath γ.db (config.backendPathOf cfg.DataDir') ∗ R' ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧ ∃ ss : Loc,
              ¬ (snap.dirReadOk ss ∧ renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir'))⌝ ∗
              snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') D R' ∗
              bPath γd (config.backendPathOf cfg.DataDir'))))) }}
  := by
  intro _ _ cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk K γd R' Kr Rh hdd hmo
  have h' := hRSB cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk K γd R' Kr Rh
    1 none (fun i => onFs (bbolt.fileHoldsMDurS i D))
    1 none (fun _ => .plain) (fun _ => iprop(True)) (fun _ => iprop(True)) (fun i => onFs (bbolt.fileHoldsMDurS i D))
    (fun _ => iprop(True)) (fun _ => True) hdd hmo rfl rfl
  simp only [openOutM, BModeF.at, BMode.tagOf] at h'
  iintro %Φ ⟨Hpkg, Hlg, Hmdp, Hsm, Hbe, HRh, Hw⟩ HΦ
  iapply h' $$ [$Hpkg $Hlg $Hmdp $Hsm $Hbe $HRh Hw]
  · isplitl [Hw]
    · iintro %hlt HRT HRh
      icases Hw $$ %hlt HRT HRh with ⟨Hp, HKr⟩
      iframe HKr
      iapply rsbRecPreM_Q
      iapply rsbRecPre_M $$ Hp
    -- (T+B1) the plain caller's tie is `True`
    iintro !> %D0 %_ ⟨Hsv, HKr⟩
    imodintro
    isplitl [Hsv]
    · iexact Hsv
    isplitl [HKr]
    · iexact HKr
    ipureintro; trivial
  inext
  iintro %be %err ⟨Hmdp, Hsm, Hr⟩
  iapply HΦ
  iframe Hmdp Hsm
  icases Hr with (Hskip | ⟨%hlt, HY, HKr, Hstop, Hres⟩)
  · ileft; iexact Hskip
  iright
  iframe HY HKr Hstop
  isplitr
  · ipureintro; exact hlt
  icases Hres with (⟨%he, %is, %b, %γ, %i0, %hb, Hnew, #Hhka, ⟨Hpo, -⟩, HR', -, #Hbf, Hdur⟩ | Herr)
  · ileft
    isplitr
    · ipureintro; exact he
    iexists b, γ
    rw [newPostK_eq]
    iframe Hnew Hhka Hpo HR' Hbf Hdur
    ipureintro; exact hb
  · iright
    icases Herr with ⟨%he, Hhd, %J, Hpo⟩
    ihave Hhd := (snapHeldQ_one _ _ _).1 $$ Hhd
    iframe Hhd
    isplitr
    · ipureintro; exact he
    iapply (bPath_bPathQ _ _).2
    iexists J
    iexact Hpo

end spec

end EtcdGrove
end Perennial
