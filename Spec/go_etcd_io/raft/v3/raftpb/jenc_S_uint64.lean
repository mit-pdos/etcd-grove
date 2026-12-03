/-
`jenc_S_uint64(b, v, d)` (jsongen's encoder of a `[]uint64`, raftpb's `json_model_gen.go`; ax-codec
item 3, 2026-12-03), at a small depth: `b` with at most `21 n + 4` bytes after it (`null`, or `[`, the
`n` numbers of at most 20 digits and their commas, `]`), no error. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.raftpb.ConfStateJson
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
abbrev raftpb.jenc_S_uint64.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (v : GoSlice) (dq : DFrac) (xs : List w64) (d : w64),
  uint.Z d < 1000 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ v ↦*{dq} xs : IProp GF) }}
    (App (App (App (Val (@! raftpb.jenc_S_uint64)) (Val #b)) (Val #v)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      ∃ s : List w8, b' ↦* s ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ v ↦*{dq} xs ∗
        ⌜s.length ≤ bs.length + 21 * xs.length + 4⌝ }}

end spec

end EtcdGrove
end Perennial
