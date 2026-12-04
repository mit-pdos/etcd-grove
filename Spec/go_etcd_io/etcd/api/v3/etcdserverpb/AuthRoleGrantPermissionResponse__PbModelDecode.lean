/-
`(*etcdserverpb.AuthRoleGrantPermissionResponse).PbModelDecode(b, depth)` (#37 S4.3 batch D, by the S4.1 recipe): `authRoleGrantPermissionRespDecodeInto`, merging, at
`depth ≥ 2`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev AuthRoleGrantPermissionResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  2 ≤ uint.nat depth →
  {{ authRoleGrantPermissionRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', authRoleGrantPermissionRespDecSt l c' ∗
      ⌜match authRoleGrantPermissionRespDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
