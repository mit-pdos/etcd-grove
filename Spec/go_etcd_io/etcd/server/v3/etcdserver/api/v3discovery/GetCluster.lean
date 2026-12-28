/-
`GetCluster(lg, cfg)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.NewDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [cl_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`GetCluster(lg, cfg)`** returns the text of the first `size` registrations, in creation order, of the cluster at the
discovery service of `cfg` (`clusterGot`), once there are `size`: the text `JoinCluster` returns to the members
(`joined_got`, `clusterGot_agree`). Or an error, readable as `JoinCluster`'s. It registers nothing. The caller says what the service's KV `γ` is, as for
`JoinCluster`, and like it, it may not return (`issues/etcd-discovery-wait-stuck-after-compaction.md`). -/
abbrev GetCluster.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30)]
    (lg dc : Loc) (dq dqs dqa : DFrac) (C : DiscoveryConfig) (au : go_etcd_io.etcd.client.v3.AuthConfig)
    (eps : List GoString) (V : WEnv GF) (P : GoString → IProp GF) (γ : KVNames) (dup : Bool)
    (size : w64),
  clientDebugOff (hG := hG) → discTextOk C.Token' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗
      zapLoggerOrNil lg ∗ dc ↦{dq} C ∗ discCfgOk C dqs dqa au eps P ∗ discServes eps V P γ dup ∗
      discLaw γ C.Token' size ∗ discReads γ }}
    (App (App (Val (@! GetCluster)) (Val #lg)) (Val #dc))
  {{ (s : GoString) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗ dc ↦{dq} C ∗ discCfgOk C dqs dqa au eps P ∗
      ((⌜err = GoInterface.nil⌝ ∗ clusterGot γ C.Token' size s) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ (⌜clientNewTotal (clientConfigOf C.ConfigSpec' au) eps⌝ -∗ errReadable err))) }}

end spec

end v3discovery
end EtcdGrove
end Perennial
