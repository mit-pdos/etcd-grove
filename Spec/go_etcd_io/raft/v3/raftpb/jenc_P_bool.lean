/-
`jenc_P_bool(b, v, d)` (jsongen's encoder of a `*bool`, raftpb's `json_model_gen.go`; ax-codec item 3,
2026-12-03), at a small depth, of a pointer that is nil or points to a read-only `bool` (`cellRO`, as
a conf state's `AutoLeave`): `b` with at most 5 bytes after it (`null`, `true` or `false`), no error.
Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.InvPb
public import GeneratedProof.go_etcd_io.raft.v3.raftpb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- See the file header. -/
abbrev raftpb.jenc_P_bool.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (p : Loc) (x : Bool) (d : w64),
  uint.Z d < 1000 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ cellRO p x : IProp GF) }}
    (App (App (App (Val (@! raftpb.jenc_P_bool)) (Val #b)) (Val #p)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      ∃ s : List w8, b' ↦* s ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜s.length ≤ bs.length + 5⌝ }}

end spec

end EtcdGrove
end Perennial
