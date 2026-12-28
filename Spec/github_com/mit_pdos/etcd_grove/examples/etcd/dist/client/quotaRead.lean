/-
Lean-first (no Rocq counterpart).

# `quotaRead` of `examples/etcd/dist/client/quota.go` (#102 item 16)

The prefix's key-values of a state after the history `l0` and the puts `ks`. The caller shows, of every state such a read may return, that the acknowledged keys are there.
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

/-- `quotaRead(cli, prefix, acked)`: `nil`, or the reply at a state `σ` of the read's update (`quReadQ`) that holds each of
`acked`, which the caller shows of it (`hR`, from what it holds, `R`: the fill's keys are only known to be there while the
store is frozen). -/
abbrev quotaRead.spec : Prop :=
  ∀ [π : NetProtoGS] (Γ : DistView) (cl : Loc) (eps : List GoString) (g : QuNames) (σ₀ : KVState)
    (l0 : List (List mvcc.Change)) (ks : List GoString) (pfx : GoString) (asl : GoSlice) (acked : List GoString)
    (dq : DFrac) (R : IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → pfx.length ≤ 100 → pfx ≠ [] → (∀ k ∈ acked, pfx <+: k) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ quCl Γ cl eps ∗ quInv Γ.kv g σ₀ ∗ monoListLbOwn g.h l0 ∗ ([∗list] k ∈ ks, quFired g k) ∗
      asl ↦*{dq} acked ∗ R ∗
      (∀ σ : KVState, quReadQ g σ₀ l0 ks σ -∗ R ={⊤}=∗ R ∗ ⌜∀ k ∈ acked, quHas σ.kvs k⌝) }}
    (App (App (App (Val (@! client.quotaRead)) (Val #cl)) (Val #pfx)) (Val #asl))
  {{ (resp : Loc), RET #resp; levelTok 0 ∗ asl ↦*{dq} acked ∗ R ∗ (⌜resp = null⌝ ∨
      ∃ (m : RangeRespM) (σ : KVState), ⌜resp ≠ null⌝ ∗ rangeRespMsg resp m ∗ quReadQ g σ₀ l0 ks σ ∗
        ⌜m.kvs = quSel pfx σ ∧ m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev⌝) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
