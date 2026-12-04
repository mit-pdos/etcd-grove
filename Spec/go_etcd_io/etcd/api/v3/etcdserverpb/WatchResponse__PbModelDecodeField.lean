/-
`(*etcdserverpb.WatchResponse).PbModelDecodeField(b, num, typ, depth)` (#37 S4.3 batch G): one record's value decoded
into a `WatchResponse` being decoded, at `depth ≥ 3` (`watchRespStep`: the header's bytes decoded into it, allocated
empty if nil, by its `PbModelDecode` at `depth - 1`; an event's into a new `Event` appended, by its `PbModelDecode` at
`depth - 1 ≥ 2`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponse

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
abbrev WatchResponse.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : WatchRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 3 ≤ uint.nat depth →
  {{ watchRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match watchRespStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', watchRespDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ watchRespDecSt l c' }}

end spec

end EtcdGrove
end Perennial
