/-
The proof of `EncInput` (`Spec/.../dist/kvremote/EncInput.lean`): every field, in order (the nodes in a loop over `encNode`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.EncInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encROpt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encCmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encNode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]

theorem EncInput.wp_proof (wp_Int : Enc.Int.spec (GF := GF) (hG := hG)) (wp_Str : Enc.Str.spec (GF := GF) (hG := hG)) (wp_encROpt : encROpt.spec (GF := GF) (hG := hG)) (wp_encCmps : encCmps.spec (GF := GF) (hG := hG)) (wp_encTOps : encTOps.spec (GF := GF) (hG := hG)) (wp_encNode : encNode.spec (GF := GF) (hG := hG)) (wp_Bool : Enc.Bool.spec (GF := GF) (hG := hG)) :
    EncInput.spec (GF := GF) (hG := hG) := by
  intro x m
  wp_start as #Hx
  iunfold EtcdGrove.etcd_txnlin.inOwn at Hx
  icases Hx with ⟨%Hf, #Hc, #Ht, #Hl, %ns, #Hns, #Hbig⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Hf
  ihave %Hnl := ownSlice_len $$ Hns
  ihave %Hbl := BigSepL2.bigSepL2_length $$ Hbig
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  ihave He : ownEnc «$r0_ptr» [] $$ [«$r0»]
  · unfold ownEnc
    iexists slice.nil
    iframe
    isplitl []
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply wp_Int _ _ x.Kind' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Str _ _ x.Key' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Str _ _ x.Val' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Str _ _ x.End' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Int _ _ x.Ign' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_encROpt _ _ x.Opt' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_encCmps _ _ x.Cmps' m.cmps DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Hc
  try wp_auto
  wp_apply wp_encTOps _ _ x.Then' m.thn DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Ht
  try wp_auto
  wp_apply wp_encTOps _ _ x.Else' m.els DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Hl
  try wp_auto
  wp_apply wp_Int _ _ x.Subs'.len $$ [He] as He
  · iframe
  try wp_auto
  irename : (in_ptr ↦ x : IProp GF) => Hinp
  ihave HI : (∃ (i : w64) (n0 : lib.txnwork.Node),
      "i" ∷ i_ptr ↦ i ∗ "n" ∷ n_ptr ↦ n0 ∗
      "He" ∷ ownEnc «$r0_ptr» (([] ++ encU64 x.Kind' ++ encStr x.Key' ++ encStr x.Val' ++ encStr x.End' ++ encU64 x.Ign' ++ roptBytes x.Opt' ++ cmpsBytes m.cmps ++ tOpsBytes m.thn ++ tOpsBytes m.els ++ encU64 x.Subs'.len) ++ (m.subs.take (sint.nat i)).flatMap nodeBytes) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z x.Subs'.len⌝ : IProp GF) $$ [i n He]
  · iexists W64 0, _
    rw [show sint.nat (W64 0) = 0 from rfl]
    simp only [List.take_zero, List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z x.Subs'.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ns (sint.nat i) as y
    list_elem m.subs (sint.nat i) as ym
    wp_apply wp_load_slice_index x.Subs' (sint.Z i) ns DFrac.discard y Hi.1 $$ [Hns] as _
    · isplit
      · iexact Hns
      · ipureintro; exact Hy_lookup
    ihave #Hy := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => EtcdGrove.etcd_txnlin.nodeOwn (GF := GF) a b)
      Hy_lookup Hym_lookup $$ Hbig
    try wp_auto
    wp_apply wp_encNode _ _ y ym $$ [He] as He
    · iframe; iexact Hy
    try wp_auto
    wp_for_post
    iframe
    iexists i + W64 1, _
    rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one, Hym_lookup]
    simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ← List.append_assoc]
    iframe
    ipureintro; constructor <;> word
  have hle : m.subs.length ≤ sint.nat i := by word
  rw [List.take_of_length_le hle]
  try wp_auto
  wp_apply wp_Bool _ _ x.Prev' $$ [He] as He
  · iframe
  try wp_auto
  unfold ownEnc
  icases He with ⟨%s, He, Hs, -⟩
  try wp_auto
  iapply HΦ
  have hlen : x.Subs'.len = W64 m.subs.length := by word
  rw [h1, h2, h3, h4, h5, h6, h7, hlen] at *
  simp only [inputBytes, ← List.append_assoc, List.nil_append] at *
  iexact Hs

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
