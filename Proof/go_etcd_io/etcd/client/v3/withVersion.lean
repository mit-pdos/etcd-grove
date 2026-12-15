/-
**Trust boundary**: `withVersion` returns a value context of its argument, with the API version set in its outgoing metadata (an axiom; see `Spec/go_etcd_io/etcd/client/v3/withVersion.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.withVersion
public import Proof.go_etcd_io.etcd.client.v3.ImplOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- From the trust boundary `withVersion.implOk` (`ImplOk.lean`; etcd-grove#94 N6, 2026-12-15: until then this
was the axiom, over the table entry). The claim: **Trust boundary**: `withVersion` returns a value context of its argument, with the API version
set in its outgoing metadata. -/
theorem withVersion.wp_proof [_root_.Perennial.context.Assumptions] : withVersion.spec (GF := GF) (hG := hG) := by
  unfold withVersion.spec
  simp only [func_unfold]
  exact withVersion.implOk

end proof

end EtcdGrove
end Perennial
