/-
`ConcurrentReadTx` (the backend). `b.ConcurrentReadTx()`: a read transaction over the readers' view now (its committed data
and a copy of the read buffer, the cache's when current), with the reader's token's `txMu` slot
and budget token, which its `RUnlock` gives back.
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `b.ConcurrentReadTx()`: a read transaction over the readers' view now (its committed data
and a copy of the read buffer, the cache's when current), with the reader's token's `txMu` slot
and budget token, which its `RUnlock` gives back. -/
abbrev backend.backend.ConcurrentReadTx.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (q qo : Qp) (vd : VData),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ rdTok γ P b ∗ bView γ q vd ∗ bOpen γ qo }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"ConcurrentReadTx")) (Val #()))
  {{ (crt rtx : Loc) (rv : RView), RET #(interface.mkOk (go.GoType.PointerType concurrentReadTx.ty) #crt);
      crtSnap γ P b crt rtx rv ∗ thinV γ (vData P rv) vd ∗ (crTok γ b -∗ rdTok γ P b) ∗ bView γ q vd ∗
      bOpen γ qo }}

/-- `b.ConcurrentReadTx()`: a read transaction over the readers' view now (its committed data
and a copy of the read buffer, the cache's when current), with the reader's token's `txMu` slot
and budget token, which its `RUnlock` gives back. -/
abbrev backend.backend.ConcurrentReadTx.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (q qo : Qp) (vd : VData),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ rdTok γ P b ∗ bView γ q vd ∗ bOpen γ qo }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"ConcurrentReadTx")) (Val #()))
  {{ (crt rtx : Loc) (rv : RView), RET #(interface.mkOk (go.GoType.PointerType concurrentReadTx.ty) #crt);
      crtSnap γ P b crt rtx rv ∗ thinV γ (vData P rv) vd ∗ (crTok γ b -∗ rdTok γ P b) ∗ bView γ q vd ∗
      bOpen γ qo }}

end spec

end EtcdGrove
end Perennial
