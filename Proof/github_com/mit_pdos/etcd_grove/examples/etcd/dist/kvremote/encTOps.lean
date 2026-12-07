/-
The proof of `encTOps` (`Spec/.../dist/kvremote/encTOps.lean`): the length, then each element's bytes.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTOp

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

theorem encTOps.wp_proof (wp_Int : Enc.Int.spec (GF := GF) (hG := hG)) (wp_encTOp : encTOp.spec (GF := GF) (hG := hG)) :
    encTOps.spec (GF := GF) (hG := hG) := by
  intro e bs sl xs dq
  wp_start as ⟨He, Hs⟩
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  ihave %Hl := ownSlice_len $$ Hs
  try wp_auto
  wp_apply wp_Int _ _ sl.len $$ [He] as He
  · iframe
  try wp_auto
  ihave HI : (∃ (i : w64) (o0 : TOp),
      "i" ∷ i_ptr ↦ i ∗ "o" ∷ o_ptr ↦ o0 ∗ "Hs" ∷ sl ↦*{dq} xs ∗
      "He" ∷ ownEnc e (bs ++ encU64 sl.len ++ (xs.take (sint.nat i)).flatMap tOpBytes) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len⌝ : IProp GF) $$ [i o Hs He]
  · iexists W64 0, _
    rw [show sint.nat (W64 0) = 0 from rfl]
    simp only [List.take_zero, List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem xs (sint.nat i) as x
    wp_apply wp_load_slice_index sl (sint.Z i) xs dq x Hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Hx_lookup
    try wp_auto
    wp_apply wp_encTOp _ _ x $$ [He] as He
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists i + W64 1, _
    rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one, Hx_lookup]
    simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ← List.append_assoc]
    iframe
    ipureintro; constructor <;> word
  · have hle : xs.length ≤ sint.nat i := by word
    rw [List.take_of_length_le hle] at *
    iapply HΦ
    iframe
    have hlen : sl.len = W64 xs.length := by word
    simp only [tOpsBytes, ← List.append_assoc, ← hlen]
    iexact He

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
