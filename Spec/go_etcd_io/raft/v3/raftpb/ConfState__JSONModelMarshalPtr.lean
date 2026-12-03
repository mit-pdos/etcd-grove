/-
`(*raftpb.ConfState).JSONModelMarshalPtr(v)` (jsongen's same-package method, raftpb's
`json_model_gen.go`, which the encoding/json model's `Marshal` calls for a `*ConfState`; ax-codec item
3, 2026-12-03), with `v` a `*ConfState` that is nil or a read-only conf state `c` (`ownCSM` at
`DFrac.discard`, as `storage.csOkN`'s): a fresh slice of at most `21 n + 94` bytes for `n` ids
(`null` for nil), no error. Lean-first.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.jencA_ConfState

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
abbrev raftpb.ConfState.JSONModelMarshalPtr.spec : Prop :=
  ∀ (jr l : Loc) (c : ConfStateM),
  {{ ((⌜l = null⌝ ∨ ownCSM l DFrac.discard c) : IProp GF) }}
    (App (Val (jr @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"JSONModelMarshalPtr"))
      (Val #(interface.mkOk (go.GoType.PointerType raftpb.ConfState.ty) #l)))
  {{ (s : GoSlice), RET (PairV #s #GoInterface.nil);
      ∃ bs : List w8, s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗
        ⌜bs.length ≤ 21 * raftpb.csIds c + 94⌝ }}

end spec

end EtcdGrove
end Perennial
