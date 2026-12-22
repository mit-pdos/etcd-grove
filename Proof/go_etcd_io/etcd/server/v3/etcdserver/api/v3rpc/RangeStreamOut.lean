/-
**The gRPC layer's streamed range** (auth-mediation M3, 2026-11-21; #101 item 7, 2026-12-21): what
`kvServer.RangeStream`'s caller gives for each chunk (`rangeFillPre`: the stream's `Send` precondition,
once the service's `header` filled the chunk's header, `headerFillingRangeStream.Send`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace v3rpc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A chunk as the gRPC layer's wrapper takes it** (I-R; #101 item 7, ledger 2026-12-21 handler stage
(1)): the `*pb.RangeStreamResponse` `resp`, its `RangeResponse` `rr` not nil and its header `h`
(read-only), and the stream's `Send` precondition `Ψ resp`: at once when there is no header, and once the
header's ids are filled by the service's header of the cluster `cid` and member `mid` (`hdrFilled`) when
there is one, its ids owned until then (`hdrW`). What `headerFillingRangeStream.Send` takes. -/
def rangeFillPre (cid mid : w64) (Ψ : Loc → IProp GF) (resp : Loc) : IProp GF :=
  iprop(∃ rr h : Loc,
    structFieldRef etcdserverpb.RangeStreamResponse go!"RangeResponse" resp ↦□ rr ∗ ⌜rr ≠ null⌝ ∗
    structFieldRef etcdserverpb.RangeResponse go!"Header" rr ↦□ h ∗
    ((⌜h = null⌝ ∗ Ψ resp) ∨ (hdrW h ∗ (hdrFilled h cid mid -∗ Ψ resp))))

end defs

end v3rpc

end EtcdGrove
end Perennial
