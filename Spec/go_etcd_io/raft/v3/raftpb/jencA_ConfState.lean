/-
`jencA_ConfState(b, p, d)` (jsongen's encoder of the `raftpb.ConfState` at `*p`, raftpb's
`json_model_gen.go`; ax-codec item 3, 2026-12-03), at a small depth, of a conf state `c` owned at `dq`
(`ownCSM`): `b` with at most `21 n + 94` bytes after it for `n` ids in all (an object of the non-empty
lists among `voters`, `learners`, `voters_outgoing`, `learners_next`, each at most `21 k + 4` bytes,
and `auto_leave` if set: 67 bytes of keys, at most 6 of braces and commas, 5 of a bool), no error. It reads
the exported fields only, through `p` (jsongen_core.py, READS): never the protobuf internals, which
`pbMsg`'s invariant holds. Lean-first.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.jenc_S_uint64
public import Spec.go_etcd_io.raft.v3.raftpb.jenc_P_bool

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

/-- The number of ids a conf state lists (its four lists). -/
def raftpb.csIds (c : ConfStateM) : Nat :=
  c.Voters'.length + c.Learners'.length + c.VotersOutgoing'.length + c.LearnersNext'.length

/-- See the file header. -/
abbrev raftpb.jencA_ConfState.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (p : Loc) (dq : DFrac) (c : ConfStateM) (d : w64),
  uint.Z d < 999 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ ownCSM p dq c : IProp GF) }}
    (App (App (App (Val (@! raftpb.jencA_ConfState)) (Val #b)) (Val #p)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      ∃ s : List w8, b' ↦* s ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ownCSM p dq c ∗
        ⌜s.length ≤ bs.length + 21 * raftpb.csIds c + 94⌝ }}

end spec

end EtcdGrove
end Perennial
