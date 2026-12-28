/-
`newDiscovery(lg, dcfg, id)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- **`newDiscovery(lg, dcfg, id)`**, `lg` nil or a logger: the `*discovery` of the member `id`, whose client is of the KV
`γ` that the endpoints serve, and which borrows the configuration's request timeout; or `New`'s error. -/
abbrev newDiscovery.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30)]
    (lg dc : Loc) (dq dqs dqa : DFrac) (C : DiscoveryConfig) (au : go_etcd_io.etcd.client.v3.AuthConfig)
    (eps : List GoString) (V : WEnv GF) (P : GoString → IProp GF) (id : w64) (γ : KVNames) (dup : Bool),
  clientDebugOff (hG := hG) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗
      zapLoggerOrNil lg ∗ dc ↦{dq} C ∗ discCfgOk C dqs dqa au eps P ∗ discServes eps V P γ dup }}
    (App (App (App (Val (@! newDiscovery)) (Val #lg)) (Val #dc)) (Val #id))
  {{ (d : Loc) (err : GoInterface), RET (PairV #d #err); levelTok 0 ∗ discCfgOk C dqs dqa au eps P ∗
      ((⌜err = GoInterface.nil⌝ ∗ ownDisc d dc dq C.ConfigSpec'.RequestTimeout' C.Token' id γ dup ∗
          (discTmo dc ↦{dq} C.ConfigSpec'.RequestTimeout' -∗ dc ↦{dq} C)) ∨
        (⌜err ≠ GoInterface.nil ∧ ¬ clientNewTotal (clientConfigOf C.ConfigSpec' au) eps⌝ ∗ dc ↦{dq} C)) }}

end spec

end v3discovery
end EtcdGrove
end Perennial
