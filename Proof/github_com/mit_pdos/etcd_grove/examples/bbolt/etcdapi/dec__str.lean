/-
Lean-first (no Rocq counterpart).

The proof of `dec.str`: `u64` of the length, then the bytes (too few: the flag cleared, `""`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__str
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__u64
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem dec.str.wp_proof (wp_u64 : dec.u64.spec (GF := GF) (hG := hG)) :
    dec.str.spec (GF := GF) (hG := hG) := by
  intro d dq bs ok
  wp_start as Hd
  ihave %Hbl : ⌜bs.length < 2 ^ 63⌝ $$ [Hd]
  · unfold decOwn
    icases Hd with ⟨%sl, -, Hsl⟩
    ihave %Hlen := ownSlice_len $$ Hsl
    ipureintro; rw [Hlen.1]; word
  try wp_auto
  wp_apply wp_u64 $$ [$Hd] as %n ⟨%rest1, %ok1, Hd, %Hn⟩
  unfold decOwn
  icases Hd with ⟨%sl, Hd, Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  obtain ⟨Hsuf1, Hok1, H8⟩ := u64_dec_facts Hn
  have Hdec : ∀ (y rest : List w8), bs = encStr y ++ rest →
      n = W64 y.length ∧ rest1 = y ++ rest ∧ ok1 = ok ∧ y.length < 2 ^ 63 := by
    intro y rest h
    obtain ⟨h8, hn, hd, hy⟩ := encStr_dec h Hbl
    obtain ⟨hn', hr, hok⟩ := H8 h8
    exact ⟨hn'.trans hn, hr.trans hd, hok, hy⟩
  have Hsl1 : uint.Z sl.len = rest1.length := by rw [Hlen.1]; word
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    iexists rest1, false
    iframe
    ipureintro
    refine ⟨Hsuf1, (fun h => by cases h), fun y rest h => ?_⟩
    exfalso
    obtain ⟨hn, hr, -, hy⟩ := Hdec y rest h
    have : uint.Z n = y.length := by rw [hn]; word
    have : y.length ≤ rest1.length := by rw [hr]; simp
    omega
  · have hnle : uint.Z n ≤ uint.Z sl.len := Int.not_lt.1 Hif
    have hsn : sint.Z n = uint.Z n := by word
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len := by
      refine ⟨by decide, ?_, ?_⟩ <;> word
    try wp_auto
    rw [ite_eq_left ⟨hb.1, hb.2.1, Int.le_trans hb.2.2 Hwf.2⟩]
    icases (ownSlice_slice (W64 0) n sl dq rest1 hb).1 $$ Hsl with ⟨-, Hmid, Hrest⟩
    wp_apply wp_bytes_to_string _ _ dq $$ Hmid as Hmid
    try wp_auto
    rw [ite_eq_left ⟨hb.2.1, hb.2.2, Hwf.2⟩]
    try wp_auto
    iapply HΦ
    iexists rest1.drop (sint.nat n), ok1
    iframe
    ipureintro
    refine ⟨(List.drop_suffix _ _).trans Hsuf1, Hok1, fun y rest h => ?_⟩
    obtain ⟨hn, hr, hok, hy⟩ := Hdec y rest h
    have hnn : sint.nat n = y.length := by rw [hn]; unfold sint.nat; word
    refine ⟨?_, ?_, hok⟩
    · simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero, hnn, hr,
        List.take_left']
    · rw [hnn, hr, List.drop_left' rfl]

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
