/-
`jdecMember_Update(b, i, key, p, e)` (jsongen's decoder of one member of an `internal.Update`'s JSON
object, `json_model_gen.go`; #102 item 7) at a member `m` that `json.Marshal` writes (`UpdMember`: an exact
field name and its value), followed by `,` or `}`: `*p`, whose `Metadata` is nil, is set by `m`; the index
after the value; `*e` untouched.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Json
public import GeneratedProof.go_etcd_io.etcd.client.v3.naming.endpoints.internal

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
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- See the file header. -/
abbrev internal.jdecMember_Update.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (p e : Loc) (u : internal.Update)
    (m : internal.UpdMember) (c : w8) (rest : List w8),
  u.Metadata' = GoInterface.nil → m.ok →
  bs.drop (uint.nat i) = m.val.json ++ c :: rest → (c = 44#8 ∨ c = 125#8) →
  {{ (b ↦*{dq} bs ∗ p ↦ u : IProp GF) }}
    (App (App (App (App (App (Val (@! internal.jdecMember_Update)) (Val #b)) (Val #i)) (Val #m.key)) (Val #p)) (Val #e))
  {{ RET #(W64 ((uint.nat i + m.val.json.length : Nat) : Int)); b ↦*{dq} bs ∗ p ↦ internal.UpdMember.set u m }}

end spec

end EtcdGrove
end Perennial
