/-
`OpenReadTxN` (the backend). `b.OpenReadTxN()`: the number of open read transactions (some number).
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `b.OpenReadTxN()`: the number of open read transactions (some number). -/
abbrev backend.backend.OpenReadTxN.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"OpenReadTxN")) (Val #()))
  {{ (n : w64), RET #n; True }}

/-- `b.OpenReadTxN()`: the number of open read transactions (some number). -/
abbrev backend.backend.OpenReadTxN.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"OpenReadTxN")) (Val #()))
  {{ (n : w64), RET #n; True }}

end spec

end EtcdGrove
end Perennial
