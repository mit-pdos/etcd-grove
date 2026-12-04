/-
`(*etcdserverpb.WatchRequest).PbModelDecodeField(b, num, typ, depth)` (#37 S4.3 batch G): one record's
value decoded into a `WatchRequest` being decoded (`watchReqStep` at `depth - 1`): a member's record decoded into the
member it holds if the same, else into a new one; an unknown record kept. For the create member's filters and the
input together shorter than `2^63` (`watchReqFLen`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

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
abbrev WatchRequest.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 1 ≤ uint.nat depth → watchReqFLen c + bs.length < 2 ^ 63 →
  {{ watchReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match watchReqStep (uint.nat depth - 1) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', watchReqDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ watchReqDecSt l c' }}

end spec

end EtcdGrove
end Perennial
