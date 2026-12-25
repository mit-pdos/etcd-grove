/-
**Witness of rafthttp's `implOk` axiom** (etcd-grove#94 N batch, 2026-12-15): `implSpecP` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`addPeerToProber.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
- `addPeerToProber`: the model returns, having read nothing (the post gives back `us ↦*{dq} ss` and claims
  nothing else; Go returns too, after `AddHTTP`, `Status` and starting the monitoring goroutine, which the
  premises keep from panicking). It shows only that the statement is consistent: the model sends nothing, so it uses
  none of the premises on the prober or the addresses, and says nothing of the real function's requests. It would
  witness the statement without the addresses' premise too, which was false of Go.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open scoped http

section witness
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `addPeerToProber`'s model: it returns, having done nothing. -/
theorem rafthttp.addPeerToProber.implOk_witness :
    rafthttp.addPeerToProber.implSpecP (GF := GF) (hG := hG)
      (λ: "lg", λ: "p", λ: "id", λ: "us", λ: "name", λ: "h", #() : val) (httpPredsLit : http.HttpPreds GF) := by
  intro lg p id us dq ss name h _ _ _ _
  wp_start as ⟨-, -, Hus, -⟩
  iapply HΦ
  iexact Hus

end witness

end EtcdGrove
end Perennial
