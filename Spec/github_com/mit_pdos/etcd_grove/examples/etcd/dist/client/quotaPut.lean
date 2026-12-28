/-
Lean-first (no Rocq counterpart).

# `quotaPut` of `examples/etcd/dist/client/quota.go` (#102 item 16)

A write of a value of the workload's size, through one member or all of them. `quotaTxn` has the same spec (`quotaWriteSpec`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaClient
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A write `fn(cli, key)` begun in the workload's phase `b`**: on `nil` the key was put, and, had the alarm been listed
before, only once the workload was recovering (`quPutQ`); an error is one `errors.Is` takes, and says nothing of the put. -/
abbrev quotaWriteSpec (fn : GoString) : Prop :=
  ∀ [π : NetProtoGS] (Γ : DistView) (cl : Loc) (eps : List GoString) (g : QuNames) (σ₀ : KVState) (b : Nat) (key : GoString),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → key.length ≤ 100 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ quCl Γ cl eps ∗ quInv Γ.kv g σ₀ ∗ monoNatLbOwn g.p b }}
    (App (App (Val (@! fn)) (Val #cl)) (Val #key))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ quPutQ g b key) ∨ quErr err) }}

/-- `quotaPut(cli, key)`. -/
abbrev quotaPut.spec : Prop := quotaWriteSpec (GF := GF) (hG := hG) client.quotaPut

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
