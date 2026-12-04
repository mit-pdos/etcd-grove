/-
`(*etcdserverpb.SnapshotRequest).PbModelDecodeField(b, num, typ, depth)` (#37 S4.3 batch D, by the S4.1 recipe): one record's value,
after its tag numbered `num` of wire type `typ`, into a `SnapshotRequest` being decoded (`snapshotReqDecSt`): what
`snapshotReqStep` says (a known field written, any other record skipped and kept in the unknown fields), the
length of the value, or `false`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotRequest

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
abbrev SnapshotRequest.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : SnapshotReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ snapshotReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotRequest.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match snapshotReqStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', snapshotReqDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ snapshotReqDecSt l c' }}

end spec

end EtcdGrove
end Perennial
