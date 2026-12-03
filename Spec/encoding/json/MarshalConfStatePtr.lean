/-
`json.Marshal` of a `*raftpb.ConfState` (boxed in `any`): `schema.MustUnsafeSaveConfStateToBackend`'s
`json.Marshal(confState)` (`server/storage/schema/confstate.go`; ax-codec item 3, 2026-12-03), of a
pointer that is nil or a read-only conf state of at most `n` ids (`storage.csOkN n`). No error; fresh
bytes, at most `25 n + 128` of them (the encoding/json model's dispatch to the generated
`JSONModelMarshalPtr`, which reads the exported fields through the pointer, jsongen_core.py READS).
Proved in `Proof/encoding/json/MarshalConfStatePtr.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.InvHooks
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__JSONModelMarshalPtr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [json_sem : encoding.json.Assumptions]

/-- See the file header. -/
abbrev encoding.json.MarshalConfStatePtr.spec : Prop :=
  ∀ (cs : Loc) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ storage.csOkN n cs }}
    (App (Val (@! _root_.Perennial.encoding.json.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.ConfState.ty) #cs)))
  {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil);
      ∃ bs : List w8, sl ↦* bs ∗ ⌜bs.length ≤ 25 * n + 128⌝ }}

end spec

end EtcdGrove
end Perennial
