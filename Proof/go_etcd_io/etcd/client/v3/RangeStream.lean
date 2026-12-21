/-
**The streamed `Get`'s channel** (#101 item 7, 2026-12-21): the vocabulary of `GetStreamToGetResponse`'s spec
(`client/v3/kv.go`). `kv.GetStream` returns a `GetStreamChan` (`<-chan RangeStreamResponse`) that its goroutine
alone sends on and closes: an SPSC channel (Perennial's `isSpsc`, `Chan/Idioms/Spsc.lean`), whose element at
position `j` is `rangeStreamElem F j`: either a chunk (`closeErr` nil) whose `RangeResponse` is frozen at some
content `c` with the caller's fact `F j c` (the goroutine's `RangeStreamResponse{RangeResponse:
resp.RangeResponse}`), or a terminal error (`closeErr` not nil: `RangeStreamResponse{closeErr: ...}`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.RangeRespMerge
public import Perennial.Golang.Theory.Chan.Idioms.Spsc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance rangeStreamResponse_countable [GooseExts] :
    Pos.Countable go_etcd_io.etcd.client.v3.RangeStreamResponse :=
  .ofInjective (fun x => Pos.Countable.encode (x.RangeResponse', x.closeErr'))
    (by intro a b h; have h := Pos.encode_inj h; cases a; cases b; simp_all)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The streamed `Get`'s element at position `j`**: a chunk whose `RangeResponse` is frozen at a content
`c` the caller's `F j c` holds of, or a terminal error. -/
def rangeStreamElem (F : Int → EtcdPb.RangeRespC → IProp GF) (j : Int)
    (v : go_etcd_io.etcd.client.v3.RangeStreamResponse) : IProp GF :=
  iprop((⌜v.closeErr' = interface.nil⌝ ∗
      ∃ c : EtcdPb.RangeRespC, EtcdPb.rangeRespRoC v.RangeResponse' c ∗ F j c) ∨
    ⌜v.closeErr' ≠ interface.nil⌝)

end defs

end EtcdGrove
end Perennial
