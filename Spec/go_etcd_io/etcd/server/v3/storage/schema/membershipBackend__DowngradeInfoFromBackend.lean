/-
`(*membershipBackend).DowngradeInfoFromBackend()` (`server/storage/schema/membership.go:203`). Lean-first
(no Rocq counterpart); for `RaftCluster.Recover`'s `UnsafeLoad` (recover-b5, 2026-12-04, `notes/recover-proof.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`mb.DowngradeInfoFromBackend()` of an idle, unclaimed `cluster` bucket with no downgrade record**
over the real backend at `be`: with an open share and a reader slot of the backend (`rdTok`), the
client's idle part of the `cluster` bucket at contents `r` holding no `downgrade` key (absent buckets
read as empty) and the bucket's claim token (`backend.rtHeld_rbOwnIn_idle`): it returns nil; every
resource back. Go: `be.ReadTx()`, `RLock()`, `UnsafeRange(Cluster, ClusterDowngradeKeyName, nil, 0)`
(no entry), `len(keys) == 0` returns nil; the deferred `RUnlock()`. The record's decoding
(`json.Unmarshal` into `version.DowngradeInfo`, `semver.NewVersion` of an enabled target) is not reached:
the premise is `membership.memBucketsOk`'s "no downgrade record", all that its caller `Recover` needs.
The SpecPlan's spec (`SpecPlan/.../membershipBackend__DowngradeInfoFromBackend.lean`) also covers a
stored record; this is its case `cb.dg = none`. -/
abbrev schema.membershipBackend.DowngradeInfoFromBackend.spec : Prop :=
  ∀ (mb : Loc) (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (be : Loc) (qo : Qp)
    (r : GMap GoString backend.BktData),
  P.RB go!"cluster" = true → P.has mvcc.clusterBI →
  (backend.bktOf r go!"cluster").lookup go!"downgrade" = none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #be : GoInterface) ∗
      backend.isBackend γ P W Pk be Pr ∗ backend.bOpen γ qo ∗ backend.rdTok γ P be ∗
      backend.rbOwnIn γ (· = go!"cluster") r ∗ backend.rbClaimToks γ P (· = go!"cluster") }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!! go!"DowngradeInfoFromBackend"))
      (Val #()))
  {{ RET #(null : Loc); backend.bOpen γ qo ∗ backend.rdTok γ P be ∗
      backend.rbOwnIn γ (· = go!"cluster") r ∗ backend.rbClaimToks γ P (· = go!"cluster") }}

end spec

end EtcdGrove
end Perennial
