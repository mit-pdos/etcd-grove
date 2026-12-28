/-
**Decoded `*pb.RangeResponse`s and `*pb.DeleteRangeResponse`s are their caller's to keep or to freeze** (K-a2, 2026-12-28): the
receive side of the registered reply models `pbRangeResponse`, `pbDeleteRangeResponse` (`InvKVConn.lean`) from the decoder's own
objects (`EtcdPb.rangeRespDecW`, `EtcdPb.delRangeRespDecC`: every cell owned), as `TxnRespRecv.lean`; and the two models as
protobuf's codec (`..._codecAt`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnRespRecv

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A decoded `DeleteRangeResponse` is the caller's copy of the registered model** (`pbDeleteRangeResponse`'s `recvOwn`):
its previous key-values' `Key` fields kept, or the message frozen whole, for sending on. -/
theorem delRespDecC_recvOwn (l : Loc) (c : DelRangeRespC) (hs : c.header.isSome = true) :
    delRangeRespDecC (GF := GF) l c ⊢ |={⊤}=> (⌜l ≠ null⌝ ∗
      (client.delRespMsgK l (delRespToM c) ∧ (|={⊤}=> delRespSend l (delRespToM c)))) := by
  unfold delRangeRespDecC delRangeRespDecSt
  iintro ⟨⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩, %Hu⟩
  obtain ⟨hu0, hu1, hu2⟩ := Hu
  imod (optHdrDec_freeze v.Header' c.header hu1 ⊤) $$ Hh with #Hh
  imod (kvsDecSt_choice client.kvIsK kvDecSt_keep ps c.prevKvs hu2) $$ Hks with Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, dl, ss, us, sc⟩
  simp only at Hd ⊢
  subst Hd
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Deleted with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKvs with #F3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplit
  · unfold client.delRespMsgK
    isplitr
    · ipureintro; exact Hl0
    iexists ph, ss, ps
    simp only [delRespToM]
    iframe F1 F2 F3 Hps
    isplitr
    · iapply (optHdr_hdrFull ph c.header hs)
      iexact Hh
    unfold client.kvsIsK
    iapply (and_elim_l (PROP := IProp GF)) $$ Hks
  · imod (and_elim_r (PROP := IProp GF)) $$ Hks with #Hks
    imod pbMsg_alloc etcdserverpb.DeleteRangeResponse l st sc us c.uf ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.DeleteRangeResponse.ty) c.uf
          rw [pbSchemaOf_delRangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold delRespSend
    iexists c
    isplitr
    · unfold delRangeRespRoC delRangeRespSubs
      isplitr
      · ipureintro; exact Hl0
      isplitr
      · iexists ph, ss, ps
        iframe F1 F2 F3 Hps Hh Hks
      iframe Hpb
      ipureintro; exact hu0
    · ipureintro; exact ⟨rfl, hs⟩

/-- **A decoded `RangeResponse` is the caller's copy of the registered model** (`pbRangeResponse`'s `recv` and `recvOwn`):
its `Kvs` cells and its key-values' `Key` fields kept, or the message frozen whole, for sending on. -/
theorem rangeRespDecW_recvOwn (l : Loc) (c : RangeRespC) (hs : c.header.isSome = true) :
    rangeRespDecW (GF := GF) l c ⊢ |={⊤}=> (rangeRespRecv l (rangeRespToM c) ∗
      (EtcdGrove.rangeRespKvsOwn l (rangeRespToM c) ∧ (|={⊤}=> rangeRespSend l (rangeRespToM c)))) := by
  unfold rangeRespDecW rangeRespDecSt
  iintro ⟨⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩, %Hu⟩
  obtain ⟨hu0, hu1, hu2⟩ := Hu
  imod (optHdrDec_freeze v.Header' c.header hu1 ⊤) $$ Hh with #Hh
  imod (kvsDecSt_choice client.kvIsK kvDecSt_keep ps c.kvs hu2) $$ Hks with Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, ss, mo, co, us, sc⟩
  obtain ⟨h1, h2⟩ := Hd
  simp only at h1 h2 ⊢
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Kvs with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ More with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Count with #F4
  imodintro
  isplitr
  · unfold rangeRespRecv
    isplitr
    · ipureintro; exact Hl0
    iexists ph
    simp only [rangeRespToM]
    iframe F1 F3 F4
    iapply (optHdr_hdrFull ph c.header hs)
    iexact Hh
  isplit
  · unfold EtcdGrove.rangeRespKvsOwn
    iexists ss, ps
    simp only [rangeRespToM]
    iframe F2 Hps
    unfold client.kvsIsK
    iapply (and_elim_l (PROP := IProp GF)) $$ Hks
  · imod (and_elim_r (PROP := IProp GF)) $$ Hks with #Hks
    imod ownSlice_persist _ _ _ $$ Hps with #Hps
    imod pbMsg_alloc etcdserverpb.RangeResponse l st sc us c.uf ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.RangeResponse.ty) c.uf
          rw [pbSchemaOf_rangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold rangeRespSend
    iexists c
    isplitr
    · unfold rangeRespRoC rangeRespSubs
      isplitr
      · ipureintro; exact Hl0
      isplitr
      · iexists ph, ss, ps
        iframe F1 F2 F3 F4 Hps Hh Hks
      iframe Hpb
      ipureintro; exact hu0
    · ipureintro; exact ⟨rfl, hs⟩

/-- **The registered `pbDeleteRangeResponse` is protobuf's codec at `pbDelRangeRespC`** (no hypothesis). -/
theorem pbDeleteRangeResponse_codecAt :
    (pbDeleteRangeResponse (GF := GF)).CodecAtE delRespRepEnc pbDelRangeRespC pbDelRangeRespO delRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbDelRangeRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    change delRespSend l m ⊢ _
    unfold delRespSend
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := delRangeRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbDelRangeRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨Hu, hs⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      simp only [pbDeleteRangeResponse]
      unfold delRespSend
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hs⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.DeleteRangeResponse)) ⊢ delRangeRespAny l
    unfold delRangeRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbDelRangeRespC_ufValid c').2 hu') heq.symm
    exact delRespDecC_recvOwn l c (by rw [← hcc]; exact hs')

/-- **The registered `pbRangeResponse` is protobuf's codec at `pbRangeRespC`** (no hypothesis). -/
theorem pbRangeResponse_codecAt :
    (pbRangeResponse (GF := GF)).CodecAtE rangeRespRepEnc pbRangeRespC pbRangeRespO rangeRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbRangeRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    change rangeRespSend l m ⊢ _
    unfold rangeRespSend
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := rangeRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbRangeRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨Hu, hs⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      simp only [pbRangeResponse]
      unfold rangeRespSend
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hs⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.RangeResponse)) ⊢ rangeRespAny l
    unfold rangeRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbRangeRespC_ufValid c').2 hu') heq.symm
    exact rangeRespDecW_recvOwn l c (by rw [← hcc]; exact hs')

end defs

end EtcdGrove
end Perennial
