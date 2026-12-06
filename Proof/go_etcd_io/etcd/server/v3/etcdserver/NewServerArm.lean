/- Lean-first (no Rocq counterpart).

**The one `NewServer` triple's proved cases and its gated law** (the one-spec plan's M2, step 1,
`notes/etcd-one-spec-plan.md` §1.4): `dsProved κ ds`, the cases `NewServer.wp_proof` proves from the cores
(`(solo, fresh)`: `wp_proofGAtA`; `(solo, stopped)`: `wp_proofRG`), and `NewServer.arm.law κ ds on cmp`, the
case itself, which the proof takes for the other cases (`(solo, crashed)`, `(gen, _)`) as the hypothesis `hU`. A
solo caller discharges `hU` vacuously (`dsProved_solo_fresh`, `dsProved_solo_stopped`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **The cases the cores prove** (§1.4): a solo caller's first start and graceful restart. -/
def dsProved {GF : BundledGFunctors} : SrvCustody GF → DirState → Prop
  | .solo, .fresh _ => True
  | .solo, .stopped _ => True
  | _, _ => False

theorem dsProved_solo_fresh {GF : BundledGFunctors} (ctxs : List (List w8)) :
    dsProved (GF := GF) .solo (.fresh ctxs) := trivial

theorem dsProved_solo_stopped {GF : BundledGFunctors} (w : DirImage) :
    dsProved (GF := GF) .solo (.stopped w) := trivial

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The gated law** (§1.4): the case `(κ, ds)` of the one triple, which `NewServer.wp_proof` takes where
`dsProved κ ds` fails (today `wp_proofC`'s window and theorem A's `hNS`). -/
abbrev NewServer.arm.law (κ : SrvCustody GF) (ds : DirState) (on cmp : Bool) : Prop :=
  NewServer.specCase (GF := GF) (hG := hG) κ ds on cmp

end law

end EtcdGrove
end Perennial

end
