/-
`(*membershippb.ClusterMemberAttrSetRequest).PbModelDecode(b, depth)` (#37 IRR step 1, as `AuthRoleGrantPermissionRequest`): `clusterMemberAttrSetReqDecodeInto`, merging, at
`depth ≥ 2`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterMemberAttrSetRequest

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
abbrev ClusterMemberAttrSetRequest.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : ClusterMemberAttrSetReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  2 ≤ uint.nat depth →
  {{ clusterMemberAttrSetReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', clusterMemberAttrSetReqDecSt l c' ∗
      ⌜match clusterMemberAttrSetReqDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
