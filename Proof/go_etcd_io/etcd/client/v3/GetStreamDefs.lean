/-
**What `kv.GetStream`'s channel carries** (#101 item 7, 2026-12-22): the per-element fact of
`kv.GetStream.spec`'s SPSC channel (`RangeStream.lean`'s `rangeStreamElem`), over the range stream `γs`
the goroutine receives from. A chunk at position `j` whose `RangeResponse` holds `c` was the `j`th
message `m` received on `γs` (`m.resp = some c`, `monoListIdxOwn γs.down j m`), with the caller's fact
`G γs j m` of it (what the stream's specification gives of every message). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.RangeStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeRangeStream

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The fact of `kv.GetStream`'s chunk at position `j` holding `c`** (see the file header). -/
def getStreamF (G : StreamNames → Nat → EtcdPb.RangeStreamRespC → IProp GF) (γs : StreamNames)
    (j : Int) (c : EtcdPb.RangeRespC) : IProp GF :=
  iprop(∃ m : EtcdPb.RangeStreamRespC, ⌜m.resp = some c⌝ ∗ monoListIdxOwn γs.down j.toNat m ∗
    G γs j.toNat m)

end defs

end EtcdGrove
end Perennial
