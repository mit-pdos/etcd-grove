/-
Lean-first (no Rocq counterpart).

# `quotaFree` of `examples/etcd/dist/client/quota.go` (#102 item 16)

The fill deleted, compacted away, and every member defragmented. The store is changed by the `Delete` alone.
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

/-- `quotaFree(all, clis, eps)`, begun with the store frozen at `σ1` (`o = some σ1`, whose half the call takes, and gives
back with the `Delete`'s result `quDelQ`) or once recovering (`none`): `nil`, or the `Delete`'s reply at the state `σ`. -/
abbrev quotaFree.spec (R : Loc → GoString → IProp GF) : Prop :=
  ∀ [π : NetProtoGS] (Γ : DistView) (γr : ServerRaftNames) (cl : Loc) (eps : List GoString) (csl esl : GoSlice)
    (cs : List Loc) (addrs : List GoString) (dq : DFrac) (g : QuNames) (σ₀ : KVState) (o : Option KVState),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → KVFresh σ₀ → Γ.kv.cret = 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ quCl Γ cl eps ∗ csl ↦*{dq} cs ∗ esl ↦*□ addrs ∗ ([∗list] c;a ∈ cs;addrs, quMem R Γ c a) ∗
      kvInv γr Γ.kv ∗ quInv Γ.kv g σ₀ ∗ monoNatLbOwn g.p (if o.isSome then 1 else 2) ∗
      (match o with | some σ1 => ghostVar g.c (1 : Qp).half σ1 | none => iprop(True)) }}
    (App (App (App (Val (@! client.quotaFree)) (Val #cl)) (Val #csl)) (Val #esl))
  {{ (resp : Loc), RET #resp; levelTok 0 ∗ csl ↦*{dq} cs ∗ (⌜resp = null⌝ ∨
      ∃ (m : DelRespM) (σ : KVState), ⌜resp ≠ null⌝ ∗ delRespMsg resp m ∗
        (match o with | some σ1 => quDelQ g σ₀ σ1 σ | none => quDelLb g σ₀ σ) ∗
        ⌜m.deleted = W64 ((quSel quFill σ).length : Int) ∧
          m.hdr.revision = W64 ((kvOpStep (.deleteRange quDelOp) σ).rev : Int) ∧ kvRevFits (σ.rev + 1)⌝) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
