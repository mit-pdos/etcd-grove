/-
Proof of `leasetiming.Node.spec` (`Spec/.../leasetiming/Node.lean`): `Node.specSvc` (`NodeSvc.lean`, proved by
`Node.wp_proofSvc` from `CacheOp.spec`/`WriterOp.spec`) at class T's slot update and node share, its clock-tie
premise from the share (`ltNodeShare_tie`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Node

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Net client etcd_dist Clock
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

theorem Node.wp_proof
    (hSvc : ∀ γ : LtNames, Node.specSvc (GF := GF) (hG := hG) (fun _ => ltUpd γ ltEop) (ltNodeShare γ)) :
    Node.spec (GF := GF) (hG := hG) := by
  intro hS3 γ
  exact hSvc γ (fun Γ => ltNodeShare_tie γ Γ) hS3

end proof

end leasetiming
end EtcdGrove
end Perennial
