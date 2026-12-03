/-
`(*raftpb.ConfChangeV2).PbModelAppend(b, cached)` (the protobuf model's append method, `pbmodel_gen.go`; #37
stage S3d) on a `*ConfChangeV2` at `dq` holding exactly `c` (`cc2PtsC`): appends `c`'s encoding (`cc2EncC`,
`PbConfChangeEnc.lean`: the set fields in number order, each change a length-delimited record of its own encoding, then the unknown fields) to
`b` and returns it and `nil` (`b[0:N]`, or `b`'s array owned again: `sliceKeep`). A nested message's
length prefix is its `PbModelSize(cached)` and the bytes it then appends must have that length (else
the method returns a non-nil error): uncached, it is recomputed, so the call succeeds; cached, it is
read from the nested message's size cache, of which nothing is known (the cache mode `Any`), so the
call may also fail, with a non-nil error and nothing claimed of `b`, unless each change's cache is
fresh (`cc2PtsCF … true`, #37 S5, 2026-12-03, ledger: what an uncached `PbModelSize` leaves), when it
holds the change's size and the call succeeds. The size premise (`cc2Size`) keeps every sum and length
prefix exact. The message is given back. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeV2Enc
public import Net.Proof.models_lab.pbcodec.SliceKeep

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
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev raftpb.ConfChangeV2.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CC2C) (b : GoSlice) (bs : List w8) (cached fr : Bool),
  cc2Size c < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ cc2PtsCF (GF := GF) l dq c fr ∗ b ↦* bs ∗
      ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeV2.ty @!! go!"PbModelAppend")) (Val #b))
      (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      cc2PtsCF l dq c fr ∗
      ((⌜err = GoInterface.nil⌝ ∗ b' ↦* (bs ++ cc2EncC c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
          sliceKeep w8 b b') ∨
        ⌜cached = true ∧ fr = false ∧ err ≠ GoInterface.nil⌝) }}

end spec

end EtcdGrove
end Perennial
