/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Guarded storage and schema specs** (`storage.openPreRG`, `storage.newBackend.specInG`,
`storage.OpenBackend.specInG`, and `schema.CreateMetaBucket.specG`), preserving `newPostKMGIn G`
across open and threading `G st.S` through `CreateMetaBucket`.
The `specInGH` forms also track the lock resource between the hook and commit. Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedNewSpecs
public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Spec.go_etcd_io.etcd.server.v3.storage.newBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.CreateMetaBucket

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage backend storage

section guardedStorage
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- Guarded twin of `storage.openPreR` taking `hooksOkG G` and seeding `G γ D`. -/
def storage.openPreRG (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) : IProp GF :=
  iprop(⌜dbOpensOk ∧ openMmapOk cfg ∧ P.WfAt D ∧ P.limit = openLimit cfg ∧ cfg.DataDir'.length < 2 ^ 60⌝ ∗
    zapLoggerOk cfg.Logger' ∗
    (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    hooksOkG G P W Pk h Pr Hk ∗
    (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
      W γ ∗ Pk γ ∗ K γ ∗ kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
      G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    ⌜EtcdVerifyOff (GF := GF)⌝)

/-- Guarded twin of `storage.newBackend.specIn` returning `newPostKMGIn G`. -/
abbrev storage.newBackend.specInG : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRG G cfg h P D W Pk K md Pr Hk ∗ threadTok }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGIn G γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗
      threadTok }}

/-- Guarded twin of `storage.OpenBackend.specIn` returning `newPostKMGIn G`. -/
abbrev storage.OpenBackend.specInG : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRG G cfg h P D W Pk K md Pr Hk }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGIn G γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk }}

/-- The creator seeds the live lock at `Pk`. The pre-commit hook supplies
`Pkh` to the commit law for the duration of the transaction. -/
def storage.openPreRGH (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) : IProp GF :=
  iprop(⌜dbOpensOk ∧ openMmapOk cfg ∧ P.WfAt D ∧ P.limit = openLimit cfg ∧ cfg.DataDir'.length < 2 ^ 60⌝ ∗
    zapLoggerOk cfg.Logger' ∗
    (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    hooksOkGH G P W Pk Pkh h Pr Hk ∗
    (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
      W γ ∗ Pk γ ∗ K γ ∗ kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗
      G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    ⌜EtcdVerifyOff (GF := GF)⌝)

/-- The configured backend keeps both sides of the hook contract. -/
abbrev storage.newBackend.specInGH : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRGH G cfg h P D W Pk Pkh K md Pr Hk ∗ threadTok }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗
      threadTok }}

/-- Opening in a separate goroutine preserves the same hook contract. -/
abbrev storage.OpenBackend.specInGH : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRGH G cfg h P D W Pk Pkh K md Pr Hk }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk }}

/-- A configured open can deliver a client resource that depends on
the selected commit record. -/
abbrev storage.newBackend.specInGHWith : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ) (K0 : BNames → IProp GF)
    (handoff : handsOffCommit P W Pk Pkh K0 K md D Pr Hk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRGH G cfg h P D W Pk Pkh K0 md Pr Hk ∗ threadTok }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗
      threadTok }}

/-- Opening in a separate goroutine preserves the same hook contract. -/
abbrev storage.OpenBackend.specInGHWith : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ) (K0 : BNames → IProp GF)
    (handoff : handsOffCommit P W Pk Pkh K0 K md D Pr Hk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      storage.openPreRGH G cfg h P D W Pk Pkh K0 md Pr Hk }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk }}

/-- Guarded twin of `schema.CreateMetaBucket.spec` preserving `G` across `st.create mvcc.metaBI`. -/
abbrev schema.CreateMetaBucket.specG : Prop :=
  ∀ (G : Data → IProp GF) (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF)
    (Pr : GMap GoString backend.BktData → IProp GF) (b t : Loc) (qo : Qp),
  P.has mvcc.metaBI → P.RB mvcc.metaBI.name = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackendG G γ P W Pk b Pr ∗ backend.bF go!"batchTx" b ↦□ t ∗ backend.bOpen γ qo ∗
      backend.wbTok γ ∗ □ (∀ st : BSess, G st.S -∗ G (st.create mvcc.metaBI).S) }}
    (App (Val (@! schema.CreateMetaBucket))
      (Val #(interface.mkOk (go.GoType.PointerType backend.batchTxBuffered.ty) #t)))
  {{ RET #(); backend.bOpen γ qo }}

end guardedStorage

end EtcdGrove
end Perennial
