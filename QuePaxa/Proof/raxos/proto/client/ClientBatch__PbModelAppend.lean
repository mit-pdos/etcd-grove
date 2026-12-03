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
      rw [if_neg h', if_neg h]
      simp only [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload, List.append_nil]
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
  all_goals first
    | (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       (try wp_auto)
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
       (try wp_auto))
    | (try wp_auto)
  -- the messages
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ c.msgs.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ cbSenderEnc c.sender ++ cbMsgsEnc (c.msgs.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hb Hcap Hk]
    · first
        | (have hs0 : c.sender = 0 := by
             first | assumption | (rw [‹c.sender = W64 0›]; rfl)
           iexists 0, b, _
           simp only [List.take_zero, cbMsgsEnc, List.map_nil, List.flatten_nil, List.append_nil,
             cbSenderEnc, hs0, ↓reduceIte]
           iframe
           isplitr
           · ipureintro; omega
           iexact Hk)
        | (have hs0 : ¬ c.sender = 0 := by
             first | assumption | (intro h; exact ‹¬ c.sender = W64 0› (by rw [h]; rfl))
           iexists 0, _, _
           simp only [List.take_zero, cbMsgsEnc, List.map_nil, List.flatten_nil, List.append_nil,
             cbSenderEnc, hs0, ↓reduceIte, ← List.append_assoc]
           try simp only [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl]
           iframe b
           iframe
           try (ipureintro; omega))
    wp_for HI
    by_cases hj : j < c.msgs.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ms.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ps[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨s, hs⟩ : ∃ s, c.msgs[j]? = some s := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ s p => cbSingleRoC (GF := GF) p s) hs hx $$ Hss
      wp_apply (wp_load_slice_index (V := Loc) ms (sint.Z (W64 (j : Int))) ps DFrac.discard x h0) $$ [] as -
      · iframe HMs; ipureintro; rw [hsj]; exact hx
      try wp_auto
      ihave #Hxf := cbFresh_lookup ps c.msgs j x s hx hs fr $$ Hfrs
      wp_apply (wp_SizeS x s _ fr hcf) $$ [$Hx $Hxf] as %k ⟨%Hkk, -⟩
      have hsle := cbSingleSize_le_cbSize c s (List.mem_of_getElem? hs)
      have hk : sint.Z k = cbSingleSize s := Hkk (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      (try wp_auto)
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (wp_AppendS x s b2 _ _ (hvms s (List.mem_of_getElem? hs))) $$ [$Hx $Hb $Hcap]
        as %b3 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlb : sint.Z b2.len + (cbSingleEnc s).length = sint.Z b3.len := by
        obtain ⟨h2, h2'⟩ := Hb2l
        obtain ⟨h3, h3'⟩ := Hb3l
        simp only [List.length_append] at h2 h3
        have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
        have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
        omega
      have hm : b3.len - b2.len = k := lenCheck_ne b3.len b2.len k _ hlb Hb2l.2
        (by rw [cbSingleEnc_length]; exact hk)
      have huk : uint.nat k = cbSingleSize s := uintOfSintZ k _ hk
      simp only [hm, _root_.decide_true, Bool.not_true]
      wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      have hlist : bs ++ cbSenderEnc c.sender ++ cbMsgsEnc (c.msgs.take (j + 1)) =
          bs ++ cbSenderEnc c.sender ++ cbMsgsEnc (c.msgs.take j) ++ Wire.tag (uint.nat (W64 2)) (uint.nat (W64 2)) ++
            varintEnc (uint.nat k) ++ cbSingleEnc s := by
        rw [List.take_add_one, hs, Option.toList_some, cbMsgsEnc_snoc, huk]
        simp only [List.append_assoc]
        rfl
      rw [hlist]
      simp only [List.append_assoc, show uint.nat (W64 2) = 2 from rfl]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j ms.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = c.msgs.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- `Id`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      all_goals first
        | (have hid : c.id ≠ [] := by
             have : c.id.length ≠ 0 := by word
             intro h; rw [h] at this; exact this rfl
           (try wp_auto)
           wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b7 ⟨Hb, Hcap, Hk1⟩
           ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1]
           (try wp_auto)
           wp_apply wp_AppendString $$ [$Hb $Hcap] as %b8 ⟨Hb, Hcap, Hk1⟩
           ihave Hk := sliceKeep_trans b _ b8 Hwf.1 $$ [$Hk $Hk1]
           (try wp_auto)
           wp_apply wp_ValidString
           rw [hvid]
           (try wp_auto)
           simp only [cbIdEnc, hid, ↓reduceIte, show uint.nat (W64 3) = 3 from rfl,
             show uint.nat (W64 2) = 2 from rfl])
        | (have hid : c.id = [] := by
             have : c.id.length = 0 := by word
             exact List.eq_nil_of_length_eq_zero this
           (try wp_auto)
           simp only [cbIdEnc, hid, ↓reduceIte, List.append_nil])
      -- the unknown fields, then the result
      all_goals
        wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
        (try wp_auto)
        iapply HΦ
        simp only [List.append_assoc]
        iframe

end proof

end Perennial
