/-
`clientv3.GetStreamToGetResponse(stream)` (`client/v3/kv.go`; #101 item 7, the streamed `Get`): over the streamed
`Get`'s SPSC channel (`RangeStream.lean`: each element a chunk whose `RangeResponse` is frozen at a content the
caller's `F` holds of, or a terminal error), from its consumer's start. Either a terminal error was received
(returned, with a nil response), or the channel closed with no error: the returned `*GetResponse` is a fresh
`RangeResponse` (`proto.Merge`'s destination, `rangeRespDecSt`) holding the fold `rangeRespMergeC` of the chunks
received, in order, from the empty message, with the caller's facts `F j c_j` of each, and the channel's close
resource `R`. SpecPlan's `GetStreamToGetResponse.spec` states it over the cluster's stream protocol (`streamAt`);
this one is the step below it, over the channel only (`notes/specs-only/ledger.md`, 2026-12-21). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.RangeStream

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev GetStreamToGetResponse.spec : Prop :=
  ∀ (γ : SpscNames) (ch : Loc) (F : Int → EtcdPb.RangeRespC → IProp GF)
    (R : List go_etcd_io.etcd.client.v3.RangeStreamResponse → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isSpsc γ ch (rangeStreamElem F) R ∗
      spscConsumer γ ([] : List go_etcd_io.etcd.client.v3.RangeStreamResponse) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.GetStreamToGetResponse)) (Val #ch))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜err = interface.nil⌝ ∗
        ∃ (vs : List go_etcd_io.etcd.client.v3.RangeStreamResponse) (cs : List EtcdPb.RangeRespC),
          R vs ∗ ⌜vs.length = cs.length⌝ ∗
          ([∗list] j ↦ c ∈ cs, F (j : Int) c) ∗
          EtcdPb.rangeRespDecSt resp (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty)) ∨
      (⌜resp = null⌝ ∗
        ∃ (vs : List go_etcd_io.etcd.client.v3.RangeStreamResponse)
          (v : go_etcd_io.etcd.client.v3.RangeStreamResponse),
          spscConsumer γ (vs ++ [v]) ∗ ⌜err = v.closeErr' ∧ err ≠ interface.nil⌝) }}

end spec

end EtcdGrove
end Perennial
