-- The copy for the part `RaftNoAx/` of `Proof/google_golang_org/protobuf/proto/PbRegistry.lean` (etc/copy-part.py; rerun it, do not edit).
/-
**The interim law of the protobuf registry** (#37 stage S3c-generic, 2026-12-03; approved by
coordinator-E, #37 7365093280 item 2; `notes/decisions.md`, "stage S3c-generic: PbCodecOk and
pbRegistryOk").

`pbRegistryOk`: every registered message type's generated `PbModel*` methods meet `PbCodecOk`
(`PbCodecOk.lean`). It replaces the five generic trust-boundary axioms `proto.MarshalPb`,
`proto.UnmarshalPb`, `proto.SizePb`, `proto.MarshalAppendPb` and `proto.ClonePb` (now theorems, from
the model's translated bodies and this law): the trust moves from protobuf-go's entry points, which
the model composes from the generated methods (`models/protobuf-go/proto/model.go`), to the methods
themselves, which are translated Go code (`pbmodel_gen.go` of each message package).

**What it claims.** For every type `I` registered in `pbModelOf` (the registration axioms
`pbRecordC_reg`, `pbEntryC_reg`, `pbHsC_reg`, `pbMessageC_reg`, ...): `*T` has the generated methods,
and each method behaves as `PbCodecOk` states, in the instance's own vocabulary (`roC`, `decC`,
`blank`, `size`, `pbEncC`, `wire`, `ufValid`, `eqv`).

**Why it is true of the model.** It is what the five axioms it replaces claimed of protobuf-go's entry
points, restated at the methods the model's entry points call: each conjunct is the corresponding
entry point's contract with the model's composition (`modelMarshal`, `modelUnmarshal`, `Clone`'s
`PbModelClone`, `Size`'s `PbModelSize`) peeled off, which the proofs of the five theorems check. The
evidence that the generated methods agree with protobuf-go is the model's (`model.go`'s header:
`models/internal/pbgenrand`, the per-package generated tests, `models/internal/pbmodeltest`), and
that the instance's encoder is protobuf-go's is the instance's (`enc_ok`, its vectors). The size-cache
witness `fresh` (with its contract `PbFreshOk`: persistent, the cached `PbModelSize(true)` the size, the
cached append the encoding) is restated from the three cached axioms it replaced (`proto.SizePbFresh`,
`MarshalAppendCachedPb`, `MarshalCachedPb`, theorems since 2026-12-03). At `walpb.Record` it is defined
(`recFresh`, a flag in `recHidden`'s invariant), and at `raftpb.Entry` and `raftpb.HardState` (`entFresh`,
`hsFresh`: the flag in raft's `pbMsg`, whose carrier these types have, `PbLevelCells.lean`; `HardState`'s
since 2026-12-03), and at `walpb.Snapshot` (`snapFresh`: the flag of `snapHidden`, raft's `pbMsg`, and
its conf state's; the first type with a message field, its carrier holding
the conf state's, since 2026-12-03), and at `raftpb.Message` (`msgFresh`: the flag of the
message's `pbMsg` with its recursive carrier and every nested level's; since
2026-12-03, pb37-h-msgcar), and at QuePaxa's `ClientBatch` (`cbFresh`: the flag of `cbHidden`, raft's `pbMsg`
since 2026-12-03, with its nested carrier, and each message's; pb37-h-cb). (Until then `ClientBatch`'s invariant left
its `sizeCache` unconstrained. The cached `PbModelSize(true)` reads the top level's own cache, so even a type with
no message field needed a carrier, `HardState` until 2026-12-03: a GooseLang term that opened its invariant and
stored a wrong cache would refute the cached size, and, at `Message`, the cached append's `err = nil`.)
The conjunct is true of every program whose only stores to a
`sizeCache` are the generated `PbModelSize`'s, reached through the shapes `PbCacheFresh.lean` lists
(its global argument: a `PbModelSize(false)` refreshes every level of a frozen message, which then
stays fresh), kept by `etc/cachedsize-check.py`: `sizeCache` is unexported, and in the translations
only the generated methods store it. It is not valid against arbitrary GooseLang code that opens the
hidden-field invariant (review of 2026-12-03, F1: `/shared/tmp/zeldovich-proving-3/pb37/review-pbreg/review.md`).

**Checked at every registered type** (six; QuePaxa's `ClientBatch` since 2026-12-03, `pbClientBatchC_codecOk`,
`QuePaxa/Proof/raxos/proto/client/PbClientBatchCodecOk.lean`, closed over its callees' proofs in
`PbClientBatchCodecOkLinked.lean`, its round trip `cbDecodeC_enc` and decoded size bound `cbDecodeC_size`; the
first type with proto3 strings, whose UTF-8 check `pbcodec.ValidUTF8` is proved). The raft and WAL types: `pbRecordC_codecOk` (`wal/walpb/PbRecordCodecOk.lean`), `pbHsC_codecOk`
(`wal/RaftModel/PbHardStateCodecOk.lean`, since 2026-12-03), `pbEntryC_codecOk`
(`raft/v3/PbEntryCodecOk.lean`), `pbSnapC_codecOk` (`wal/walpb/PbSnapshotCodecOk.lean`, since
2026-12-03) and `pbMessageC_codecOk` (rafthttp's `PbMessageCodecOk.lean`, closed over raft's `Link` in
`PbMessageCodecOkLinked.lean`, since 2026-12-03, its decoder conjunct `pbMessageC_unmarshalOk_of` through the
content-level round trip `msgDecodeC_msgEncC` and the decoded size bound `msgDecodeC_size`) prove `PbCodecOk` at
`walpb.Record`'s, `raftpb.HardState`'s, `raftpb.Entry`'s, `walpb.Snapshot`'s and `raftpb.Message`'s registered
instances from their methods' proved specs, without this axiom (each under its packages' generated `Assumptions`,
which this axiom's statement does not take: retiring it needs them, `notes/decisions.md`; `ClientBatch`'s takes
`raxos.proto.client`'s and `models.lab/pbcodec`'s).

**Retirement (S5).** Once every registered type's `PbCodecOk` is proved (S3d: one theorem per type,
from its methods' proofs, as `walpb.Record`'s; at every other type only after its `roC`'s invariant gains
per-level cache ghost state, a refresh witness with what fixes the level's size, as `recHidden`'s: the cached
`PbModelSize(true)` reads even a type's top level; `notes/decisions.md`, "protobuf-go's size cache:
`pbCacheFresh` defined", for the design and why raft's `pbMsg` needs a per-type carrier, and "raft's
`pbMsg` with a size-cache flag", for the carrier class), `pbModelOf` becomes a definition (a match on the Go
type over the proved instances), each registration `rfl`, and `pbRegistryOk` a theorem by cases.
-/
module

public import RaftNoAx.Proof.google_golang_org.protobuf.proto.PbCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- **Every registered message type's generated methods meet `PbCodecOk`** (interim, until S5: see
the file header). -/
axiom pbRegistryOk [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics] :
    ∀ I : PbTypeC GF, pbModelOf GF I.data.ty = some I → PbCodecOk I

end EtcdGrove
end Perennial
