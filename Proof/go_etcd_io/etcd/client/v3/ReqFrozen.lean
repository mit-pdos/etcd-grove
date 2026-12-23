/-
**A decoded `RangeRequest` is a frozen protobuf message** (2026-12-22): what `pbRangeRequest`'s `recv`
(`InvKVConn.lean`) gives besides the fields the server's KV code reads, `EtcdPb.rangeReqRoC` at some wire content
(every field read-only, the hidden cells `state`/`sizeCache` in protobuf's invariant, `pbMsg`), so that the server can
size and print a request it still holds. The other KV requests' models have it already (`KVRequestCodec.lean`,
`TxnReqCodec.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A decoded message's hidden cells and nil unknown fields go into protobuf's invariant.** -/
theorem pbMsg_alloc_nil (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (E : CoPset) :
    (l.[T, go!"state"] ↦ st ∗ l.[T, go!"sizeCache"] ↦ sc ∗ l.[T, go!"unknownFields"] ↦ slice.nil : IProp GF) ⊢
      |={E}=> pbMsg T l [] := by
  iintro ⟨H1, H2, H3⟩
  ihave H4 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  iapply (pbMsg_alloc T l st sc slice.nil [] E (ufWire_nil _))
  iframe
  iexact H4

theorem rangeReqRoC_of_is (r : Loc) (o : OpFull) :
    txn.rangeRequestIs r o ∗ pbMsg etcdserverpb.RangeRequest r [] ⊢
      ∃ c : RangeReqC, rangeReqRoC (GF := GF) r c := by
  unfold txn.rangeRequestIs
  iintro ⟨⟨%Hnn, %ksl, %esl, %k, %e, %rev, %limit, %order, %target, %ser, %ko, %co, %minM, %maxM, %minC, %maxC,
    #HK, #Hk, #HE, #He, #HL, #HR, #HSO, #HST, #HS, #HKO, #HCO, #H1, #H2, #H3, #H4, -⟩, #Hm⟩
  iexists (⟨k, e, limit, rev, order, target, ser, ko, co, minM, maxM, minC, maxC, []⟩ : RangeReqC)
  unfold rangeReqRoC rangeReqCells rangeReqFields
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists ksl, esl
    iframe HK Hk HE He HL HR HSO HST HS HKO HCO H1 H2 H3 H4
  isplitr
  · iexact Hm
  · ipureintro; exact ufWire_nil _

end defs

end EtcdGrove
end Perennial
