/-
`ForceCommit` (the backend). `b.ForceCommit()`: the batch transaction committed (the readers' view unchanged).
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
(2026-10-12: a write-back's budget token pays for the commit: a commit leaves the hook's
puts in the write buffer, and the token budget bounds how many accumulate before a write-back.)
(2026-10-23, D22 the stored-index window: the caller's request `X ⇒ Y`, `commitReq`, served by
the hook the commit runs.)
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

/-- `b.ForceCommit()`: the batch transaction committed (the readers' view unchanged), the caller's request served at the
data `D` the commit committed, and `D` synced (`bSynced`: in crash mode the payload's resync output). (d6 (3b),
2026-12-07: the request relational and the sync's output; until then `commitReq γ P Pk b X Y` and the post `Y`.) -/
abbrev backend.backend.ForceCommit.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b : Loc) (qo : Qp) (X : IProp GF) (Y : Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReqD γ P Pk Pkh Sv b X Y Pr Hk }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"ForceCommit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ ∃ D : Data, Y D ∗ bSynced γ D }}

end spec

end EtcdGrove
end Perennial
