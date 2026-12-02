/-
**The cache token of a registered message type** (#37 S3, the cache mode `excl` of `PbCache.lean`;
DRAFT for review, branch `pb37-cached`, 2026-12-02): the vocabulary of `proto.SizePbExcl.spec` and
`proto.MarshalAppendCachedPb.spec`, over the instance's field `PbModelC.cacheExcl` (`InvProto.lean`).

- `pbCacheTok I l c`: the owner's hold on the size caches of the frozen message at `l` holding `c`,
  nothing known of their values (what freezing an owned message gives, per instance).
- `pbCacheFresh I l c`: the same, with every level's cache holding `cacheStore` of its size, as
  `proto.Size` leaves it (`nestedFresh` of the levels, top level included): what a `UseCachedSize`
  marshal needs, and gives back.

**Why a field of `PbModelC`** (`cacheExcl`) and not a definition here over `levels`/`tree`: the token
names the heap cells of every level's `sizeCache` and the ghost state `roC`'s invariant keeps them
under, which only the instance knows (`levels` lists each level's schema and unknown fields, `tree`
the model's store: neither has the levels' addresses or sizes). It defaults to `False`, so no existing
instance changes and no type offers a cached marshal until its instance defines the token.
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

/-- **The owner's cache token** of the frozen message at `l` holding `c` (see the file header). -/
def pbCacheTok (I : PbTypeC GF) (l : Loc) (c : I.data.C) : IProp GF :=
  iprop(∃ fresh : Bool, I.data.cacheExcl l c fresh)

/-- **The owner's cache token, every level fresh** (see the file header). -/
def pbCacheFresh (I : PbTypeC GF) (l : Loc) (c : I.data.C) : IProp GF :=
  I.data.cacheExcl l c true

/-- A fresh token is a token. -/
theorem pbCacheFresh_tok (I : PbTypeC GF) (l : Loc) (c : I.data.C) :
    pbCacheFresh I l c ⊢ pbCacheTok I l c := by
  unfold pbCacheFresh pbCacheTok
  iintro H
  iexists true
  iexact H

end defs

end EtcdGrove
end Perennial
