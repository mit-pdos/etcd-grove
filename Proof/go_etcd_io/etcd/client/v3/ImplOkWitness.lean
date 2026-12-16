/-
**Witnesses of clientv3's `implOk` axioms** (etcd-grove#94 N6, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
- `Client.Close`: the model returns `nil`; the post claims only that it returns with some error, which
  the real `Close` does (`client.go:147-159`: every step returns, `notes/axiom-review/pinN6-clientv3.md`).
`streamKeyFromCtx` has none (same note: it needs a shared model of grpc's outgoing metadata and of `fmt`'s `%+v` of a
map; `withVersion` and `WithRequireLeader`, pinEr 2026-12-16, are proved over their translated bodies).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `Client.Close`'s model: it returns `nil`. -/
theorem Client.Close.implOk_witness :
    Client.Close.implSpec (GF := GF) (hG := hG) (λ: "c", λ: "_", #GoInterface.nil : val) := by
  intro c
  wp_start as _
  iapply HΦ
  ipureintro
  trivial

end witnesses

end EtcdGrove
end Perennial
