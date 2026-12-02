/-
**The size-cache freshness witness of a registered message type** (#37 S3; DRAFT for review, branch
`pb37-cached`, design (B), 2026-12-02; design (A), an exclusive owner's token, is the branch's first
commit): the vocabulary of `proto.SizePbFresh.spec` and `proto.MarshalAppendCachedPb.spec`, over the
instance's field `PbModelC.cacheFreshW` (`InvProto.lean`).

- `pbCacheFreshOk I`: the instance defines the witness (else both specs are vacuous at its type).
- `pbCacheFresh I l c` (persistent): every level of the frozen message at `l` holding `c` holds
  `cacheStore` of its size, now and forever: `proto.Size` gives it on `roC` alone, a `UseCachedSize`
  marshal needs it.

**Why freshness, once reached, is forever (the global argument).** Fix a frozen message and one of its
levels `L` (any object reachable through message fields, possibly shared with other messages, frozen
too). The fields under `L` never change, so `L`'s size `n` is fixed. Every store into `L`'s
`sizeCache` is made by protobuf-go's `sizePointerSlow` (`internal/impl/encode.go:118-129`) at the end of
a recomputation of `L`:
1. uncached (`proto.Size`, the size pass of a default `proto.Marshal`/`MarshalAppend`): every level
   below is recomputed from the fields, so it stores `cacheStore n`;
2. under `UseCachedSize`, when `L`'s cache reads 0 (`:52-60`): the children's sizes are read from their
   caches (`sizePointer`, `codec_field.go:159-161`, `:410-417`), so it stores `cacheStore n` iff every
   child cache it read was fresh.
So a stale store (not `cacheStore n`) needs a stale read in a case-2 recomputation. Case 2 happens only
in the calls our specs offer under `UseCachedSize`, each of which reads only levels already refreshed:
- `proto.MarshalAppendCachedPb` (this draft): requires its root's `pbCacheFresh`, so every level it
  reads was refreshed before the call started;
- the marshal pass of default `proto.Marshal` and of `MarshalOptions{}.MarshalAppend`
  (`proto/encode.go:184-193`: an uncached size pass, then the marshal with `MarshalUseCachedSize`):
  every level it reads was refreshed by its own size pass, which completed first. The specs:
  `proto.MarshalPb`, `proto.MarshalAppendPb` (rafthttp's `msgAppV2Encoder.encode`), `proto.Marshal`
  (`mvccpb.KeyValue`), `proto.MarshalIRR`, `proto.MarshalUser`, `proto.MarshalRole`,
  `proto.MarshalConfChange`, `proto.MarshalConfChangeV2`, `proto.MarshalBootConfChange`;
- `proto.MarshalAppendCachedRecord` (`walpb.Record`, `UseCachedSize` on `roC` alone): `Record` has no
  message field, so its only recomputation reads no cache (it stores `cacheStore n`), and its cached
  top-level read only sizes the buffer (`proto/encode.go:189-192`), storing nothing;
- no spec offers `MarshalOptions{UseCachedSize: true}.Size` or `.Marshal`, or `UseCachedSize` at another
  type, on `roC` alone.
Take the earliest stale store into any level after that level was refreshed: its recomputation read a
child refreshed before the read (by the bullets above), and stale at the read, so a stale store into
that child came earlier, after its refresh: a contradiction. Hence a refreshed level stays fresh, a
shared level included (each sharer's calls read it only after it was refreshed), and `proto.Size`'s walk
refreshes every level of its root before returning, giving the witness.

**What this excludes** is exactly #37's D-A race: a `UseCachedSize` call that reads a cache stored
before freezing (sized, then written) and stores a stale-derived parent after another thread's `Size`
refreshed it (`models/internal/pbcachetest`: `TestConcurrentDefaultMarshalOverStaleChild`,
`TestCachedSizeConcurrentStaleExcluded`). No spec offers such a call.

**Why a field of `PbModelC`** and not a definition here over `levels`/`tree`: the witness is the ghost
state `roC`'s invariant keeps each level's cache under, which only the instance knows (`levels` lists
each level's schema and unknown fields, `tree` the model's store: neither has the levels' addresses or
sizes). It is an `Option`, `none` by default, so that a type whose instance does not define it gets
vacuous specs rather than a `False` post (a spec on `roC` alone returning `False` would claim `Size`
never returns).
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto
public import Proof.google_golang_org.protobuf.proto.PbCache

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The instance defines the freshness witness** (see the file header). -/
def pbCacheFreshOk (I : PbTypeC GF) : Prop := I.data.cacheFreshW.isSome

/-- **Every level of the frozen message at `l` holding `c` is fresh, for good** (see the file header):
the instance's witness, made persistent; `False` at a type without one. -/
def pbCacheFresh (I : PbTypeC GF) (l : Loc) (c : I.data.C) : IProp GF :=
  iprop(<pers> (match I.data.cacheFreshW with
    | some W => W l c
    | none => iprop(False)))

instance pbCacheFresh_persistent (I : PbTypeC GF) (l : Loc) (c : I.data.C) :
    Persistent (pbCacheFresh I l c) := by
  unfold pbCacheFresh; infer_instance

end defs

end EtcdGrove
end Perennial
