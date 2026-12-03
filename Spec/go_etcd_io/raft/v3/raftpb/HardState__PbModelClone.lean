/-
`(*raftpb.HardState).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`;
#37 stage S3d): on a nil hard state, the typed nil itself; on a frozen hard state holding `c`
(`hsRoC`), a fresh hard state holding exactly `c`, the decoded object of the registered instance
(`pbHsC`'s `decC`, `hsDecC l' c`: cells frozen, the hidden fields owned, the unknown fields copied, the
size cache not copied), as an `interface{}`. As `raftpb.Entry`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- See the file header. -/
abbrev raftpb.HardState.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : WalHsC),
  {{ (⌜l = null⌝ ∨ hsRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raftpb.HardState.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raftpb.HardState.ty) #l'⌝ ∗
        hsDecC l' c }}

end spec

end EtcdGrove
end Perennial
