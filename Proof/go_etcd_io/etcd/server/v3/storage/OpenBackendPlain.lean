/-
(G1 (β), 2026-11-29) **`OpenBackend` in the plain mode**: the spec `storage.OpenBackend.spec` (proved since KC-16) (generic in the
backend's mode) at `.plain`, its text as before G1 (word for word), for the plain callers (`bootstrapBackend`,
`OpenSnapshotBackend`). A defs-tier module: a lemma over the spec.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

theorem storage.OpenBackend.spec_plain (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : GoInterface) (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      fileHolds (config.backendPathOf cfg.DataDir') D ∗ openPre cfg h P D W Pk K .plain }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostK γ P W Pk K b D ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      bPath γ.db (config.backendPathOf cfg.DataDir') ∗
      (⌜cfg.UnsafeNoFsync' = false⌝ -∗ backend.dbOptsV γ.db) }} := by
  have h' := hOB cfg h P D W Pk K .plain (fun _ => iprop(True)) (fun _ => iprop(True))
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
  simp only [newFileM, openOutM, BModeF.at, BMode.tagOf] at h'
  iintro %Φ ⟨Hpk, Hf, Hpre⟩ HΦ
  iapply h' $$ [Hpk Hf Hpre]
  · iframe Hpk Hf
    iapply openPreR_of_openPre $$ Hpre
  inext
  iintro %b %γ %i0 Hr
  iapply HΦ
  rw [newPostK_eq]
  iexact Hr

end spec

end EtcdGrove
end Perennial
