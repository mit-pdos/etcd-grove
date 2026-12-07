/-
Proof of `leasetiming.Node.spec`: not yet (`sorry`): the cache and writer machines' serving
(`remote.ServeClient` over `CacheOp`/`WriterOp`), over the client-level lease spec
(`notes/lease-timing-scw-proof.md`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Node

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : leasetiming.Assumptions]

theorem Node.wp_proof : Node.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end leasetiming
end EtcdGrove
end Perennial
