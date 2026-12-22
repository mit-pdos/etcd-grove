/-
`jdec_Update(b, i, p, e)` (jsongen's decoder of an `internal.Update`, `json_model_gen.go`; #102 item 7) at the
compact JSON of an object of members `ms` that `json.Marshal` writes (`UpdMember`), in any order: `*p`,
whose `Metadata` is nil, is set by them in order (`updFold`); the index after the object; `*e` untouched.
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
abbrev internal.jdec_Update.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (p e : Loc) (u : internal.Update)
    (ms : List internal.UpdMember) (rest : List w8),
  u.Metadata' = GoInterface.nil → (∀ m ∈ ms, m.ok) →
  bs.drop (uint.nat i) = membership.jobj (internal.updMs ms) ++ rest →
  {{ (b ↦*{dq} bs ∗ p ↦ u : IProp GF) }}
    (App (App (App (App (Val (@! internal.jdec_Update)) (Val #b)) (Val #i)) (Val #p)) (Val #e))
  {{ RET #(W64 ((uint.nat i + (membership.jobj (internal.updMs ms)).length : Nat) : Int));
      b ↦*{dq} bs ∗ p ↦ internal.updFold ms u }}

end spec

end EtcdGrove
end Perennial
