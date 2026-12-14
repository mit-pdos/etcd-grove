/-
`(*membershipBackend).ClusterVersionFromBackend()` (`server/storage/schema/membership.go:183`). Lean-first
(no Rocq counterpart); for `RaftCluster.Recover`'s `UnsafeLoad` (recover-b5, 2026-12-04, `notes/recover-proof.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.github_com.Masterminds.semver.v3.Parse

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

/-- **`mb.ClusterVersionFromBackend()` of an idle, unclaimed `cluster` bucket** over the real backend at
`be`: with an open share and a reader slot of the backend (`rdTok`: `ReadTx().RLock()` takes it,
the deferred `RUnlock` gives it back), the client's idle part of the `cluster` bucket at contents `r`
(`rbOwnIn γ (· = "cluster") r`) and the bucket's claim token (so the readers' contents are the idle
part's, `backend.rtHeld_rbOwnIn_idle`), and the stored version, if any, a string `semver.NewVersion`
parses: it returns nil when the bucket (absent buckets read as empty) holds no `clusterVersion` key,
else a non-nil, read-only version `x` that the stored string parses to (`semver.parse s = some x`);
every resource back. Go: `be.ReadTx()`, `RLock()`, `UnsafeRange(Cluster, ClusterClusterVersionKeyName,
nil, 0)` (one key: at most one entry), `len(keys) == 0` returns nil, `len(keys) == 1` returns
`semver.MustParse(string(vals[0]))` (which panics on a string that does not parse: excluded by the
premise), the `lg.Panic` on another count unreachable; the deferred `RUnlock()`. The premise is what
the caller's image says of the stored version (`membership.memBucketsOk`'s cluster clause: the string
`semverNorm v` saved for an accepted `v`, which parses by B7's `parse_render`). -/
abbrev schema.membershipBackend.ClusterVersionFromBackend.spec : Prop :=
  ∀ (mb : Loc) (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (be : Loc) (qo : Qp)
    (r : GMap GoString backend.BktData),
  P.RB go!"cluster" = true → P.has mvcc.clusterBI →
  (∀ s, (backend.bktOf r go!"cluster").lookup go!"clusterVersion" = some s →
    (semver.parse s).isSome = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #be : GoInterface) ∗
      backend.isBackend γ P W Pk be Pr ∗ backend.bOpen γ qo ∗ backend.rdTok γ P be ∗
      backend.rbOwnIn γ (· = go!"cluster") r ∗ backend.rbClaimToks γ P (· = go!"cluster") }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!! go!"ClusterVersionFromBackend"))
      (Val #()))
  {{ (v : Loc), RET #v; backend.bOpen γ qo ∗ backend.rdTok γ P be ∗
      backend.rbOwnIn γ (· = go!"cluster") r ∗ backend.rbClaimToks γ P (· = go!"cluster") ∗
      match (backend.bktOf r go!"cluster").lookup go!"clusterVersion" with
      | none => ⌜v = null⌝
      | some s => ∃ x : github_com.Masterminds.semver.v3.Version,
          ⌜v ≠ null ∧ semver.parse s = some x⌝ ∗ v ↦□ x }}

end spec

end EtcdGrove
end Perennial
