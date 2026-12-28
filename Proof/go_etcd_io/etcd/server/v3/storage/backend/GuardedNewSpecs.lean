/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Guarded backend constructor specs** (`backend.newBackend.specInG`,
`backend.New.specInG`) returning `newPostKMGIn G`. Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.New

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section guardedBackendNew
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- Guarded twin of `backend.newBackend.specIn` returning `newPostKMGIn G`. -/
abbrev backend.newBackend.specInG : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkG G P W Pk cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
        G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.newBackend)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗
        newPostKMGIn G γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗
        bFile γ cfg.Path' ∗ threadTok ∗
        newOutM cfg.Path' γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

/-- Guarded twin of `backend.New.specIn` returning `newPostKMGIn G`. -/
abbrev backend.New.specInG : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkG G P W Pk cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
        G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.New)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
        ⌜r = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗
        newPostKMGIn G γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗
        bFile γ cfg.Path' ∗ threadTok ∗
        newOutM cfg.Path' γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

/-- A crash-mode opener may use the named invariant to finish its
client resource. The name and the law use the same choice of Last. -/
def backend.commitHandoff (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : Data → IProp GF) (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF)
    (D : Data) (K : IProp GF) : IProp GF :=
  match md with
  | .plain => K
  | .crash _ KB _ _ _ _ γt _ _ _ =>
    iprop(∃ Last : Data → IProp GF, ⌜∀ S, Timeless (Last S)⌝ ∗ Last D ∗
      cmtLastLawRLC γ P W Pkh Pr KB Hk Last ∗
      (inv cmtN iprop(cmtBodyLast γ P W Pk KB γt Last ∨ (crashed ∗ token γt)) -∗ K))

/-- Construct K only after allocating the commit invariant. -/
abbrev backend.newBackend.specInGHWith : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ)
    (K0 : BNames → IProp GF) (Seed : Fs.Ino → BNames → IProp GF)
    (hseed : ∀ (i0 : Fs.Ino) (γ : BNames), γ.db.ns = dbNs cfg.Path' → K0 γ ∗ Seed i0 γ ⊢
      commitHandoff γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) (md.at i0) (Hk γ) D (K γ)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkGH G P W Pk Pkh cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K0 γ ∗ Seed i0 γ ∗ Pr γ (rbData P D) ∗
        G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.newBackend)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗
        newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗
        bFile γ cfg.Path' ∗ threadTok ∗
        newOutMH cfg.Path' γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

/-- `backend.newBackend.specInG` with a distinct resource `Pkh` held after the hook. -/
abbrev backend.newBackend.specInGH : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkGH G P W Pk Pkh cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
        G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.newBackend)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗
        newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗
        bFile γ cfg.Path' ∗ threadTok ∗
        newOutMH cfg.Path' γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

/-- `backend.New.specInG` with a distinct resource `Pkh` held after the hook. -/
abbrev backend.New.specInGH : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkGH G P W Pk Pkh cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
        G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.New)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
        ⌜r = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗
        newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗
        bFile γ cfg.Path' ∗ threadTok ∗
        newOutMH cfg.Path' γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

/-- The opener knows the path only after bbolt has opened the file.
Until then it carries K0 and the ordinary commit seed. -/
def backend.handsOffCommit (P : BParams) (W Pk Pkh K0 K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (D : Data) (Pr : BNames → Data → IProp GF)
    (Hk : BNames → Data → IProp GF) : Prop :=
  ∀ (i0 : Fs.Ino) (γ : BNames) (path : GoString), γ.db.ns = dbNs path →
    K0 γ ∗ kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ) ⊢
      commitHandoff γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) (md.at i0) (Hk γ) D (K γ)

/-- Allow K to use the commit record at the public constructor. -/
abbrev backend.New.specInGHWith : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.storage.backend.BackendConfig) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ) (K0 : BNames → IProp GF)
    (handoff : handsOffCommit P W Pk Pkh K0 K md D Pr Hk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkGH G P W Pk Pkh cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K0 γ ∗ kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
        G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.New)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
        ⌜r = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)⌝ ∗
        newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗
        bFile γ cfg.Path' ∗ threadTok ∗
        newOutMH cfg.Path' γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

end guardedBackendNew

end EtcdGrove
end Perennial
