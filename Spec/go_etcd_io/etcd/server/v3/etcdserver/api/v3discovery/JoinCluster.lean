/-
`JoinCluster(lg, cfg, id, config)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- **`JoinCluster(lg, cfg, id, config)`** registers `config` (`name=url,…`) for the member `id` with the discovery service at
`cfg`'s endpoints, and returns the text of the cluster's first `size` registrations in creation order, this member's among
them (`joined`): the `--initial-cluster` of the new cluster. All the members that succeed return the same text
(`joined_agree`). Or an error, one a program can read (`errReadable`) if the client can be made for sure
(`clientNewTotal`: no credentials, and endpoints that `url.Parse` takes).

The caller says what the service's KV `γ` is: that the endpoints serve it (`discServes`), that every state it has been in
obeys the cluster's law (`discLaw`), and that the caller may read it (`discReads`) and register `config`, any number of
times (`discPuts`): a member that crashed after its registration calls `JoinCluster` again and registers the same text.

It may not return: `waitPeers` spins if the service's KV is compacted while the member waits
(`issues/etcd-discovery-wait-stuck-after-compaction.md`). -/
abbrev JoinCluster.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30)]
    (lg dc : Loc) (dq dqs dqa : DFrac) (C : DiscoveryConfig) (au : go_etcd_io.etcd.client.v3.AuthConfig)
    (eps : List GoString) (V : WEnv GF) (P : GoString → IProp GF) (id : w64) (γ : KVNames) (dup : Bool)
    (size : w64) (config : GoString),
  clientDebugOff (hG := hG) → discTextOk C.Token' → discTextOk config →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗
      zapLoggerOrNil lg ∗ dc ↦{dq} C ∗ discCfgOk C dqs dqa au eps P ∗ discServes eps V P γ dup ∗
      discLaw γ C.Token' size ∗ discReads γ ∗ discPuts γ (memberKey C.Token' (types.idStr id)) config }}
    (App (App (App (App (Val (@! JoinCluster)) (Val #lg)) (Val #dc)) (Val #id)) (Val #config))
  {{ (s : GoString) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗ dc ↦{dq} C ∗ discCfgOk C dqs dqa au eps P ∗
      ((⌜err = GoInterface.nil⌝ ∗ joined γ C.Token' size (memberKey C.Token' (types.idStr id)) config s) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ (⌜clientNewTotal (clientConfigOf C.ConfigSpec' au) eps⌝ -∗ errReadable err))) }}

end spec

end v3discovery
end EtcdGrove
end Perennial
