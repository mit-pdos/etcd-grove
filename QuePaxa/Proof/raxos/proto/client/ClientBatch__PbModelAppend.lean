/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelAppend.lean`: the sender's tag and varint if
non-zero; each message's tag, its size (`ClientBatch_SingleMessage.PbModelSize(cached)`, exact: under its
witness when cached) as the length prefix, its encoding (`PbModelAppend`), whose length is that size, so the
check passes (as `ConfChangeV2`'s changes, `ConfChangeV2__PbModelAppend.lean`); the id's tag and bytes if
non-empty, valid UTF-8; the unknown fields (frozen beside the invariant).
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelAppend
public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelSize
public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelAppend
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelSize
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

/-- The sender's part of `cbEnc`. -/
def cbSenderEnc (x : w64) : List w8 := if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x)

/-- The messages' part of `cbEnc`. -/
def cbMsgsEnc (ms : List CbSingleC) : List w8 :=
  (ms.map fun s => Wire.tag 2 2 ++ varintEnc (cbSingleSize s) ++ cbSingleEnc s).flatten

/-- The id's part of `cbEnc`. -/
def cbIdEnc (id : GoString) : List w8 := if id = [] then [] else Wire.tag 3 2 ++ Wire.FVal.payload (.len id)

theorem cbMsgsEnc_snoc (ms : List CbSingleC) (s : CbSingleC) :
    cbMsgsEnc (ms ++ [s]) = cbMsgsEnc ms ++ (Wire.tag 2 2 ++ varintEnc (cbSingleSize s) ++ cbSingleEnc s) := by
  simp [cbMsgsEnc]

/-- **`cbEnc` part by part**, as the generated `PbModelAppend` writes it. -/
theorem cbEnc_unfold (c : CbC) : cbEnc c = cbSenderEnc c.sender ++ cbMsgsEnc c.msgs ++ cbIdEnc c.id ++ c.uf := by
  have h1 : fVarint 1 (sint.Z c.sender) = cbSenderEnc c.sender := by
    rw [fVarint_wire]
    unfold cbVarF cbSenderEnc
    by_cases h : c.sender = 0
    · simp [h, Wire.encFields]
    · have h' : ¬ uint.nat c.sender = 0 := fun e => h ((cb_uint_nat_eq_zero _).1 e)
      simp [h, h', Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]
  have h2 : (c.msgs.map (fun s => fBytes 2 (cbSingleEnc s))).flatten = cbMsgsEnc c.msgs := by
    unfold cbMsgsEnc
    congr 1
    apply List.map_congr_left
    intro s _
    simp [fBytes, tag_eq_wire, varint_eq_varintEnc, cbSingleEnc_length]
  have h3 : fStr 3 c.id = cbIdEnc c.id := by
    unfold fStr cbIdEnc
    split
    · rfl
    · simp [fBytes, tag_eq_wire, varint_eq_varintEnc, Wire.FVal.payload]
  rw [cbEnc, h1, h2, h3]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 16000000 in
theorem raxos.proto.client.ClientBatch.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_SizeS : raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendS : raxos.proto.client.ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l c b bs cached fr hcf hvid hvms hlen
  wp_start as ⟨#Hro, Hfr, Hb, Hcap⟩
  ihave #Hm := Hro
  iunfold cbRoC at Hm
  icases Hm with ⟨%ms, %ps, %Hl, #HS, #HM, #HMs, #Hss, #HI, #Hpb, %Hlv, -⟩
  ihave ⟨-, Hfrs⟩ := cbFresh_split l c ms ps fr $$ HM HMs Hfr
  ihave #Hfrs := Hfrs
  iunfold cbHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hss
  ihave %Hsl := ownSlice_len _ _ _ $$ HMs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rw [cbEnc_unfold]
  have hsz := cbSize_eq c
  -- `Sender`
  wp_if_destruct
  · wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
    (try wp_auto)
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
    (try wp_auto)
    sorry
  sorry

end proof

end Perennial
