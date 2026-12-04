/-
`(*leasepb.LeaseInternalResponse).PbModelDecode(b, depth)` (#37 S4.3 batch F, by the S4.1 recipe): `leaseIntRespDecodeInto`, merging, at
`depth ≥ 3` (its sub-message is nested). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file ttlResp. -/
abbrev LeaseInternalResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : LeaseIntRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  3 ≤ uint.nat depth →
  {{ leaseIntRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', leaseIntRespDecSt l c' ∗
      ⌜match leaseIntRespDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
