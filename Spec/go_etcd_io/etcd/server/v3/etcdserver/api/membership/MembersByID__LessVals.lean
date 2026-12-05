/-
`membership.MembersByID.Less` (`member.go`: `ms[i].ID < ms[j].ID`) over member records with their
values (#85 imb leg, 2026-12-04: `Members.specOwnedVals` sorts records it keeps the values of). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `ms.Less(i, j)` over the member records `l` (pointer, value) of the slice `sl`, `i`, `j` in range:
`ms[i].ID < ms[j].ID` (unsigned); the records unchanged. -/
abbrev membership.MembersByID.Less.specVals : Prop :=
  ∀ (sl : GoSlice) (l : List (Loc × apply.MemberM)) (dq : DFrac) (i j : w64) (a b : Loc × apply.MemberM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ sl ↦*{dq} l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ }}
    (App (App (Val (sl @!! go_etcd_io.etcd.server.v3.etcdserver.api.membership.MembersByID.ty @!! go!"Less")) (Val #i)) (Val #j))
  {{ RET #(decide (uint.Z a.2.id < uint.Z b.2.id)); sl ↦*{dq} l.map Prod.fst ∗
      [∗list] p ∈ l, membership.memberOwnV p.1 p.2 }}

end spec

end EtcdGrove
end Perennial
