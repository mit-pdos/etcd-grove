/-
**`PbCodecOk` at `raftpb.HardState`, closed** (#37 S5, 2026-12-03): `pbHsC_codecOk`
(`PbHardStateCodecOk.lean`) applied to the proofs of `raftpb.HardState`'s generated methods, linked here
by hand to the proofs of their callees (`models.lab/pbcodec`'s, Perennial's `sync/atomic`), as the WAL's
`Link.lean` links them (`etc/link_walfs.py`'s `ROOT_DIRS`), but outside its section: the WAL `Link`'s
results take its section's instances (`WalGS`, the file extension's), which the WAL tester's adequacy
(`WalTester/.../etcd/wal/Adequacy.lean`) has none of. `#print axioms pbHsC_codecOk_linked` lists no
axiom of this repository. A linking module (it imports proofs); `RnNewStorageLinked` and the WAL tester's
`Adequacy` pass it to the hard-state laws (`LawsHsMarshal.lean`, `LawsHsPb.lean`, `Laws.lean`), which
take `PbCodecOk pbHsC` (until #37 S5 they used the registration `pbHsC_reg` through `pbRegistryOk`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateCodecOk
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelSize
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelAppend
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelIsInit
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelIsNil
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelUnmarshal
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelDecode
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelDecodeField
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelClone
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__PbModelMergeFrom
public import Net.Proof.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.AppendTag
public import Net.Proof.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.ConsumeVarint
public import Net.Proof.models_lab.pbcodec.ConsumeTag
public import Net.Proof.models_lab.pbcodec.ConsumeFieldTag
public import Net.Proof.models_lab.pbcodec.ConsumeFixed32
public import Net.Proof.models_lab.pbcodec.ConsumeFixed64
public import Net.Proof.models_lab.pbcodec.ConsumeBytes
public import Net.Proof.models_lab.pbcodec.SkipField
public import Net.Proof.models_lab.pbcodec.skipScalar
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.raft.v3.raftpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- **`raftpb.HardState`'s generated methods meet `PbCodecOk`**, over their proofs. -/
theorem pbHsC_codecOk_linked : PbCodecOk (pbHsC (GF := GF)) :=
  have consumeVarint := _root_.Perennial.models_lab.pbcodec.ConsumeVarint.wp_proof (GF := GF) (hG := hG)
  have appendVarint := _root_.Perennial.models_lab.pbcodec.AppendVarint.wp_proof (GF := GF) (hG := hG)
  have appendTag := _root_.Perennial.models_lab.pbcodec.AppendTag.wp_proof appendVarint
  have skipField := _root_.Perennial.models_lab.pbcodec.SkipField.wp_proof
    (_root_.Perennial.models_lab.pbcodec.ConsumeTag.wp_proof consumeVarint)
    (_root_.Perennial.models_lab.pbcodec.skipScalar.wp_proof consumeVarint
      _root_.Perennial.models_lab.pbcodec.ConsumeFixed32.wp_proof
      _root_.Perennial.models_lab.pbcodec.ConsumeFixed64.wp_proof
      (_root_.Perennial.models_lab.pbcodec.ConsumeBytes.wp_proof consumeVarint))
  pbHsC_codecOk
    (raftpb.HardState.PbModelSize.wp_proof _root_.Perennial.models_lab.pbcodec.SizeVarint.wp_proof
      _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32)
    (raftpb.HardState.PbModelAppend.wp_proof appendTag appendVarint)
    raftpb.HardState.PbModelIsInit.wp_proof
    raftpb.HardState.PbModelIsNil.wp_proof
    (raftpb.HardState.PbModelUnmarshal.wp_proof
      (raftpb.HardState.PbModelDecode.wp_proof
        (_root_.Perennial.models_lab.pbcodec.ConsumeFieldTag.wp_proof consumeVarint)
        (raftpb.HardState.PbModelDecodeField.wp_proof consumeVarint skipField appendTag)))
    (raftpb.HardState.PbModelClone.wp_proof raftpb.HardState.PbModelMergeFrom.wp_proof)

end linked

-- the axioms of the check: Lean's only
#print axioms pbHsC_codecOk_linked

end EtcdGrove
end Perennial
