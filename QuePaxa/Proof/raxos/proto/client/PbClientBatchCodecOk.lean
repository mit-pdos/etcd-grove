/-
**`PbCodecOk` at QuePaxa's `client.ClientBatch`** (#37 S5, 2026-12-03, pb37-h-cb): `pbClientBatchC_codecOk`, from
the specs of `ClientBatch`'s generated methods (`QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModel*.lean`),
as walpb `Snapshot`'s (`Proof/go_etcd_io/etcd/server/v3/storage/wal/walpb/PbSnapshotCodecOk.lean`). The witness
is `cbCodecFresh` (`PbClientBatch.lean`: the batch's flag and its messages', with `sync/atomic`'s
initialization); the round trip `cbDecodeC_enc` and the decoded size bound `cbDecodeC_size`
(`PbClientBatchWire.lean`). Closed over its callees' proofs in `PbClientBatchCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelAppend
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelIsInit
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelIsNil
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelUnmarshal
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelClone

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

theorem pbClientBatchC_blank (l : Loc) :
    (pbClientBatchC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.proto.client.ClientBatch)) := rfl

theorem pbClientBatchC_ufValid (c : CbC) :
    (pbClientBatchC (GF := GF)).data.ufValid c ↔ c.ufOk := Iff.rfl

theorem pbClientBatchC_marshals (c : CbC) :
    (pbClientBatchC (GF := GF)).data.marshals ((pbClientBatchC (GF := GF)).data.modelOf c) ↔
      batchOk c.model.batch := Iff.rfl

/-- A batch that marshals has every string valid UTF-8. -/
theorem batchOk_utf8 (c : CbC) (h : batchOk c.model.batch) :
    models_lab.pbcodec.utf8Valid c.id = true ∧ ∀ s ∈ c.msgs, models_lab.pbcodec.utf8Valid s.str = true := by
  obtain ⟨-, hid, hcmds⟩ := h
  refine ⟨(strOk_iff _).1 hid, fun s hs => (strOk_iff _).1 (hcmds s.str ?_)⟩
  simp only [CbC.model, CbM.batch, List.mem_map]
  exact ⟨s, hs, rfl⟩

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`client.ClientBatch`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbClientBatchC_codecOk
    (wp_Size : raxos.proto.client.ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raxos.proto.client.ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raxos.proto.client.ClientBatch.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raxos.proto.client.ClientBatch.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : raxos.proto.client.ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : raxos.proto.client.ClientBatch.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbClientBatchC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbClientBatchC_ty, pbClientBatchC_roC, pbClientBatchC_blank, pbClientBatchC_size]
  refine ⟨by go_type_set, by go_type_set, cbCodecFresh,
    ⟨fun l c => cbCodecFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : CbC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    iunfold cbCodecFresh at Hfr
    icases Hfr with ⟨#Hfr, #Hat⟩
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true), fresh: the encoding
  · intro l (c : CbC) b bs hm hlen
    have hv := batchOk_utf8 c hm
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    iunfold cbCodecFresh at Hfr
    icases Hfr with ⟨#Hfr, #Hat⟩
    ihave Hfr' : iprop(if true then cbFresh l c else True) $$ [Hfr]
    · simp only [↓reduceIte]
      iexact Hfr
    wp_apply (wp_Append l c b bs true true (fun _ => rfl) hv.1 hv.2 hlen) $$ [$Hat $Hro $Hfr' $Hb $Hcap]
      as %b' ⟨Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the batch fresh
  · intro l (c : CbC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => h)) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    · iintro %h
      iunfold cbCodecFresh
      iframe Hat
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : CbC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : CbC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    -- the round trip: an encoding of a batch that marshals, its levels valid, decodes back to it
    have hrt : ∀ c₀ : CbC, batchOk c₀.model.batch → c₀.ufOk → bs = cbEnc c₀ → cbDecodeC bs = some c₀ := by
      intro c₀ hm hu he
      subst he
      exact cbDecodeC_enc c₀ hu (batchOk_utf8 c₀ hm) (by unfold cbSize; omega)
    cases hc : cbDecodeC bs with
    | none =>
      simp only
      icases Hr with %Herr
      isplitr
      · ipureintro
        rintro ⟨c₀, hm, hu, he⟩
        rw [hrt c₀ hm hu he] at hc
        cases hc
      · iintro %h
        exact absurd h Herr
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      iintro %_
      iexists c
      isplitl [Hm]
      · simp only [pbClientBatchC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show cbDecode bs = some c.model
        simp only [cbDecode, hc, Option.map_some]
      · have := cbDecodeC_size hc
        show cbSize c ≤ 2 * bs.length
        omega
      · exact cbDecodeC_ufOk hc
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : CbC)
    wp_start_folded as #Hro
    ihave %Hu := cbRoC_uf l c $$ Hro
    wp_apply (wp_Clone l c) $$ [$Hro] as %l' Hown
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbClientBatchC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, Hu, fun _ => rfl⟩

end proof

end Perennial
