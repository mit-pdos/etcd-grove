/-
`Size` (the backend). `b.Size()`: the size allocated (some number), over the metrics invariant.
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

/-- `b.Size()`: the size allocated (some number). It reads only the atomic `size` counter, which the
backend's metrics invariant `metricsInv b` holds (#89 step 1, 2026-12-10: until then the pre was the
whole `isBackend`; `metricsInv_of_isBackend` gives it from one), so that the quota's `Available`,
which holds only that invariant (`apply.quotaBackend`), can call it. -/
abbrev backend.backend.Size.spec : Prop :=
  ∀ (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ metricsInv b }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; True }}

end spec

end EtcdGrove
end Perennial
