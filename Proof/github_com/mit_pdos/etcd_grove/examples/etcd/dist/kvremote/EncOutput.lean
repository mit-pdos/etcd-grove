/-
The proof of `EncOutput` (`Spec/.../dist/kvremote/EncOutput.lean`): every field, in order (the results in a loop over `encTRes`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.EncOutput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTRes
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encKVs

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

theorem EncOutput.wp_proof (wp_Bool : Enc.Bool.spec (GF := GF) (hG := hG)) (wp_Int : Enc.Int.spec (GF := GF) (hG := hG)) (wp_I64 : Enc.I64.spec (GF := GF) (hG := hG)) (wp_encTRes : encTRes.spec (GF := GF) (hG := hG)) (wp_encKVs : encKVs.spec (GF := GF) (hG := hG)) :
    EncOutput.spec (GF := GF) (hG := hG) := by
  intro x m
  wp_start as #Hx
  iunfold EtcdGrove.etcd_txnlin.outOwn at Hx
  icases Hx with ⟨%Hf, ⟨%ns, #Hns, #Hbig⟩, #Hk, #Hp⟩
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
  wp_apply wp_Bool _ _ x.Err' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Int _ _ x.Fail' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_I64 _ _ x.Rev' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_I64 _ _ x.N' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Bool _ _ x.Ok' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Int _ _ x.Res'.len $$ [He] as He
  · iframe
  try wp_auto
  ihave HI : (∃ (i : w64) (r0 : lib.txnwork.TRes),
      "i" ∷ i_ptr ↦ i ∗ "r" ∷ r_ptr ↦ r0 ∗
      "He" ∷ ownEnc «$r0_ptr» (([] ++ encBool x.Err' ++ encU64 x.Fail' ++ encU64 x.Rev' ++ encU64 x.N' ++ encBool x.Ok' ++ encU64 x.Res'.len) ++ (m.res.take (sint.nat i)).flatMap tResBytes) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z x.Res'.len⌝ : IProp GF) $$ [i r He]
  · iexists W64 0, _
    rw [show sint.nat (W64 0) = 0 from rfl]
    simp only [List.take_zero, List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z x.Res'.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ns (sint.nat i) as y
    list_elem m.res (sint.nat i) as ym
    wp_apply wp_load_slice_index x.Res' (sint.Z i) ns DFrac.discard y Hi.1 $$ [Hns] as _
    · isplit
      · iexact Hns
      · ipureintro; exact Hy_lookup
    ihave #Hy := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => EtcdGrove.etcd_txnlin.tresOwn (GF := GF) a b)
      Hy_lookup Hym_lookup $$ Hbig
    try wp_auto
    wp_apply wp_encTRes _ _ y ym $$ [He] as He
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
  have hle : m.res.length ≤ sint.nat i := by word
  rw [List.take_of_length_le hle]
  wp_apply wp_encKVs _ _ x.KVs' m.kvs DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Hk
  try wp_auto
  wp_apply wp_I64 _ _ x.Count' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_Bool _ _ x.More' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_encKVs _ _ x.Prev' m.prev DFrac.discard $$ [He] as ⟨He, -⟩
  · iframe; iexact Hp
  try wp_auto
  unfold ownEnc
  icases He with ⟨%s, He, Hs, -⟩
  try wp_auto
  iapply HΦ
  have hlen : x.Res'.len = W64 m.res.length := by word
  rw [h1, h2, h3, h4, h5, h6, h7, hlen] at *
  simp only [outputBytes, kvsBytes, ← List.append_assoc, List.nil_append] at *
  iexact Hs

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
