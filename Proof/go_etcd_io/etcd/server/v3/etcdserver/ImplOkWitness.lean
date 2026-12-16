/-
**Witnesses of etcdserver's `implOk` axioms** (etcd-grove#94 N3, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
- `monitorClusterVersions`, `monitorStorageVersion`: the model returns at once; the posts give back what
  the preconditions lent (`levelTok 1`; the session receipt `ownToks r 1`), which the real monitors also
  do when they return at `s.stopping` (`server.go:2280`, `2302`).
- `rangeStream`: the model returns `nil` having sent nothing; the post gives back the readers, the trace,
  and the request's mutable fields (`rangeRequestBack_of_own`).
`leaseTimeToLive` has none (`notes/axiom-review/pinN3-etcdserver.md`; `NewRaftLoggerZap` is proved over its body since pinS boot, 2026-12-16).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `monitorClusterVersions`'s model: it returns. -/
theorem EtcdServer.monitorClusterVersions.implOk_witness :
    EtcdServer.monitorClusterVersions.implSpec (GF := GF) (hG := hG) (λ: "s", λ: "_", #() : val) := by
  intro on s E ρ
  wp_start as ⟨_, _, _, Htk⟩
  iapply HΦ
  iexact Htk

/-- `monitorStorageVersion`'s model: it returns. -/
theorem EtcdServer.monitorStorageVersion.implOk_witness :
    EtcdServer.monitorStorageVersion.implSpec (GF := GF) (hG := hG) (λ: "s", λ: "_", #() : val) := by
  intro on s E ρ γp r
  wp_start as ⟨_, _, _, _, _, Hr, _, Htk⟩
  iapply HΦ
  iframe Hr Htk

/-- `rangeStream`'s model: it returns `nil`, having sent nothing. -/
theorem EtcdServer.rangeStream.implOk_witness :
    EtcdServer.rangeStream.implSpec (GF := GF) (hG := hG)
      (λ: "s", λ: "ctx", λ: "r", λ: "rs", #GoInterface.nil : val) := by
  intro s E ρ γr ctx cd t te r o rs Ψ Ξ
  wp_start as ⟨_, _, Hrd, Hlg, _, _, Htr, Hr, _, _, _⟩
  iapply HΦ
  iframe Hrd Hlg
  isplitl [Htr]
  · iexists te; iexact Htr
  isplitl [Hr]
  · iapply rangeRequestBack_of_own $$ Hr
  ileft
  ipureintro
  rfl

end witnesses

end EtcdGrove
end Perennial
