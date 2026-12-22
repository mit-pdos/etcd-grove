/-
**A decoded KV request is a frozen protobuf message** (2026-12-22, `v3rpc.logUnaryRequestStats`'s proof): what the
request models' `recv` (`InvKVConn.lean`) gives besides the fields the server's KV code reads, so that `proto.Size`
and the stringers of a request the server still holds after its handler can be called: the message's `*RoC` at some
wire content (every field read-only, the hidden cells `state`/`sizeCache` in protobuf's invariant, `pbMsg`). The
lemmas here make it of the read-only predicates (`txn.rangeRequestIs`, ...) and the message's `pbMsg`, a level at a
time, and read the unknown fields (`pbUfRo`, `reqOpUfRo`, `txnReqUfRo`) back off it. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest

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

/-- A frozen message's unknown fields, read-only. -/
theorem pbMsg_ufRo (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) :
    pbMsg (GF := GF) T l uf ⊢ pbUfRo T l uf := by
  unfold pbMsg pbUfRo
  iintro ⟨-, H, -⟩
  iexact H

/-- A frozen message's hidden cells. -/
theorem pbMsg_cacheInv (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) :
    pbMsg (GF := GF) T l uf ⊢ ∃ γ, pbCacheInv T l uf γ := by
  unfold pbMsg pbCacheInv
  iintro ⟨H, -, -⟩
  iexact H

/-! ## One level at a time -/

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

theorem putReqRoC_of_is (p : Loc) (o : OpFull) :
    txn.putRequestIs p o ∗ pbMsg etcdserverpb.PutRequest p [] ⊢ ∃ c : PutReqC, putReqRoC (GF := GF) p c := by
  unfold txn.putRequestIs
  iintro ⟨⟨%Hnn, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #HK, #Hk, #HV, #Hv, #HL, #HP, #HI, #HJ, -⟩, #Hm⟩
  iexists (⟨k, v, lease, pk, iv, il, []⟩ : PutReqC)
  unfold putReqRoC putReqCells putReqFields
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists ksl, vsl
    iframe HK Hk HV Hv HL HP HI HJ
  isplitr
  · iexact Hm
  · ipureintro; exact ufWire_nil _

theorem delRangeReqRoC_of_is (d : Loc) (o : OpFull) :
    txn.deleteRangeRequestIs d o ∗ pbMsg etcdserverpb.DeleteRangeRequest d [] ⊢
      ∃ c : DelRangeReqC, delRangeReqRoC (GF := GF) d c := by
  unfold txn.deleteRangeRequestIs
  iintro ⟨⟨%Hnn, %ksl, %esl, %k, %e, %pk, #HK, #Hk, #HE, #He, #HP, -⟩, #Hm⟩
  iexists (⟨k, e, pk, []⟩ : DelRangeReqC)
  unfold delRangeReqRoC delRangeReqCells delRangeReqFields
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists ksl, esl
    iframe HK Hk HE He HP
  isplitr
  · iexact Hm
  · ipureintro; exact ufWire_nil _

/-- A comparison's operand (`compareUnionAt`) as the frozen message's oneof. -/
theorem cmpTUAt_of_union (u : GoInterface) (cm : CmpModel)
    (hu : ∀ (t : go.GoType) (w : Loc), u = interface.mkOk t #w → w ≠ null) :
    compareUnionAt (GF := GF) u cm ⊢ ∃ tu : Option CmpTU, cmpTUAt u DFrac.discard DFrac.discard tu := by
  unfold compareUnionAt
  split
  · iintro ⟨-, ⟨%h, -⟩ | ⟨%w, %vsl, %h, #HV, #Hv⟩⟩
    · iexists none; unfold cmpTUAt; ipureintro; exact h
    · iexists some (.value cm.val)
      unfold cmpTUAt
      iexists w, vsl
      iframe HV Hv
      ipureintro; exact ⟨h, hu _ _ h⟩
  · iintro ⟨-, ⟨%h, -⟩ | ⟨%w, %h, #HV⟩⟩
    · iexists none; unfold cmpTUAt; ipureintro; exact h
    · iexists some (.version cm.num)
      unfold cmpTUAt
      iexists w
      iframe HV
      ipureintro; exact ⟨h, hu _ _ h⟩
  · iintro ⟨-, ⟨%h, -⟩ | ⟨%w, %h, #HV⟩⟩
    · iexists none; unfold cmpTUAt; ipureintro; exact h
    · iexists some (.createRevision cm.num)
      unfold cmpTUAt
      iexists w
      iframe HV
      ipureintro; exact ⟨h, hu _ _ h⟩
  · iintro ⟨-, ⟨%h, -⟩ | ⟨%w, %h, #HV⟩⟩
    · iexists none; unfold cmpTUAt; ipureintro; exact h
    · iexists some (.modRevision cm.num)
      unfold cmpTUAt
      iexists w
      iframe HV
      ipureintro; exact ⟨h, hu _ _ h⟩
  · iintro ⟨-, ⟨%h, -⟩ | ⟨%w, %h, #HV⟩⟩
    · iexists none; unfold cmpTUAt; ipureintro; exact h
    · iexists some (.lease cm.num)
      unfold cmpTUAt
      iexists w
      iframe HV
      ipureintro; exact ⟨h, hu _ _ h⟩

theorem cmpRoC_of_is (p : Loc) (cm : CmpModel) :
    txn.compareIs p cm ∗ pbMsg etcdserverpb.Compare p [] ⊢ ∃ c : CmpC, cmpRoC (GF := GF) p c := by
  unfold txn.compareIs
  iintro ⟨⟨%Hnn, %ksl, %esl, %e, %u, #HR, #HT, #HK, #Hk, #HE, #He, -, #HU, #Hu, %Hw, -⟩, #Hm⟩
  icases cmpTUAt_of_union u cm Hw $$ Hu with ⟨%tu, #Htu⟩
  iexists (⟨cm.op.code, cm.target.code, cm.key, e, tu, []⟩ : CmpC)
  unfold cmpRoC cmpCells cmpFields
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists ksl, esl, u
    iframe HR HT HK Hk HE He HU Htu
  isplitr
  · iexact Hm
  · ipureintro; exact ufWire_nil _

/-! ## The unknown fields of a frozen transaction -/

theorem cmpsRoC_ufRo : ∀ (ps : List Loc) (cs : List CmpC),
    ([∗list] q;c ∈ ps;cs, cmpRoC (GF := GF) q c) ⊢ [∗list] q;c ∈ ps;cs, pbUfRo etcdserverpb.Compare q c.uf :=
  fun ps cs => BigSepL2.bigSepL2_mono fun _ _ => by
    unfold cmpRoC
    iintro ⟨-, -, H, -⟩
    iapply pbMsg_ufRo $$ H

mutual
theorem reqOpRoC_ufRo (l : Loc) : ∀ c : ReqOpC, reqOpRoC (GF := GF) l c ⊢ reqOpUfRo l c
  | ⟨o, uf⟩ => by
    simp only [reqOpRoC, reqOpUfRo]
    iintro ⟨-, ⟨%iv, #HR, H⟩, #Hm, -⟩
    isplitr
    · iapply pbMsg_ufRo $$ Hm
    iexists iv
    iframe HR
    iapply reqOpURo_ufRo iv o $$ H
theorem reqOpURo_ufRo (iv : GoInterface) : ∀ o : Option ReqOpU, reqOpURo (GF := GF) iv o ⊢ reqOpUUfRo iv o
  | none => by simp only [reqOpURo, reqOpUUfRo]; iintro H; iexact H
  | some (.range r) => by
    simp only [reqOpURo, reqOpUUfRo, rangeReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.put r) => by
    simp only [reqOpURo, reqOpUUfRo, putReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.delRange r) => by
    simp only [reqOpURo, reqOpUUfRo, delRangeReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.txn t) => by
    simp only [reqOpURo, reqOpUUfRo]
    iintro ⟨%w, %q, %h, #HW, H⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply txnReqRoC_ufRo q t $$ H
theorem txnReqRoC_ufRo (l : Loc) : ∀ t : TxnReqC, txnReqRoC (GF := GF) l t ⊢ txnReqUfRo l t
  | .mk cs ss fs uf => by
    simp only [txnReqRoC, txnReqUfRo]
    iintro ⟨-, ⟨⟨%s1, %ps1, #A1, #A2, A3⟩, ⟨%s2, %ps2, #B1, #B2, B3⟩, ⟨%s3, %ps3, #C1, #C2, C3⟩⟩, #Hm, -⟩
    isplitr
    · iapply pbMsg_ufRo $$ Hm
    isplitl [A3]
    · iexists s1, ps1
      iframe A1 A2
      iapply cmpsRoC_ufRo $$ A3
    isplitl [B3]
    · iexists s2, ps2
      iframe B1 B2
      iapply reqOpsRoC_ufRo ps2 ss $$ B3
    · iexists s3, ps3
      iframe C1 C2
      iapply reqOpsRoC_ufRo ps3 fs $$ C3
theorem reqOpsRoC_ufRo : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsRoC (GF := GF) ps cs ⊢ reqOpsUfRo ps cs
  | [], [] => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
  | q :: qs, c :: cs => by
    simp only [reqOpsRoC, reqOpsUfRo]
    iintro ⟨H1, H2⟩
    isplitl [H1]
    · iapply reqOpRoC_ufRo q c $$ H1
    · iapply reqOpsRoC_ufRo qs cs $$ H2
  | [], _ :: _ => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
  | _ :: _, [] => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
end

end defs

end EtcdGrove
end Perennial
