/- Lean-first (no Rocq counterpart).

`epaxosnet.port`'s proof, on a valid address `a = host ++ ":" ++ digits` (`addrOk_shape`): the loop from
the last byte down meets no colon among the digits, then the colon, where `scw.Decimal(addr[i+1:], 65535)`
reads the digits (`scw.Decimal`'s spec, a callee; until 2026-12-02 the driver's own copy,
`decimal`) back to the port (`decNat_portNat`).
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.port
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.Decimal
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.AddrFacts
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open epaxos_dist Net EtcdGrove.etcd_dist

theorem port.wp_proof (wp_Decimal : github_com.mit_pdos.etcd_grove.examples.lib.scw.Decimal.spec (GF := GF) (hG := hG)) :
    port.spec (GF := GF) (hG := hG) := by
  intro a ha
  obtain ⟨hs, -, -, -⟩ := addrOk_shape ha
  have hd := colon_not_mem_decimalNat (portNat a)
  have hdec := decNat_portNat ha
  have hple := (portNat_le ha).2
  obtain ⟨h, hh⟩ : ∃ h, hostOf a = h := ⟨_, rfl⟩
  obtain ⟨ds, hds⟩ : ∃ ds, fmt.decimalNat (portNat a) = ds := ⟨_, rfl⟩
  rw [hh, hds] at hs
  rw [hds] at hd hdec
  have hlen : a.length = h.length + 1 + ds.length := by rw [hs]; simp; omega
  have hdl : ds.length ≤ 5 := by
    rw [← hds]; exact fmt.length_decimalNat_le (portNat a) 5 (by decide) (by omega)
  have hal : a.length < 2 ^ 32 := by
    have := Net.addrOk_length ha; omega
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
  ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜(h.length : Int) ≤ sint.Z i ∧ sint.Z i < a.length⌝ : IProp GF) $$ [i]
  · iexists _
    iframe
    ipureintro
    have e : sint.Z (W64 (a.length : Int) - W64 1) = a.length - 1 := by word
    rw [e]; omega
  wp_for HI
  have h0 : 0 ≤ sint.Z i := by omega
  rw [decide_eq_true (show sint.Z (W64 0) ≤ sint.Z i by simpa using h0)]
  simp only [↓reduceIte]
  wp_auto
  have hn : sint.nat i < a.length := by
    have : sint.nat i = (sint.Z i).toNat := rfl
    omega
  obtain ⟨b, hb⟩ : ∃ b, a[sint.nat i]? = some b := ⟨_, List.getElem?_eq_getElem hn⟩
  simp only [h0, ↓reduceIte, hb]
  wp_auto
  by_cases hc : b = W8 58
  · subst hc
    -- the colon: it is the host's end
    have hi : sint.nat i = h.length := by
      rcases Nat.lt_or_ge h.length (sint.nat i) with hgt | hle
      · apply False.elim
        have : a[sint.nat i]? = ds[sint.nat i - h.length - 1]? := by
          rw [hs, List.getElem?_append_right (by omega)]
          rw [show sint.nat i - h.length = (sint.nat i - h.length - 1) + 1 by omega]
          rfl
        rw [hb] at this
        exact hd (List.mem_of_getElem? this.symm)
      · have : sint.nat i = (sint.Z i).toNat := rfl
        omega
    simp only [decide_true]
    wp_auto
    have hlw : sint.Z (W64 (a.length : Int)) = a.length := by word
    have hi1 : sint.Z (i + W64 1) = (h.length : Int) + 1 := by
      have : sint.nat i = (sint.Z i).toNat := rfl
      word
    have hs1 : 0 ≤ sint.Z (i + W64 1) := by omega
    have hs2 : sint.Z (i + W64 1) ≤ sint.Z (W64 (a.length : Int)) := by omega
    have hs3 : sint.Z (W64 (a.length : Int)) ≤ a.length := by omega
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    simp only [hs1, hs2, hs3, _root_.and_self, ↓reduceIte]
    have hdrop : List.take (sint.nat (W64 (a.length : Int)) - sint.nat (i + W64 1))
        (List.drop (sint.nat (i + W64 1)) a) = ds := by
      have e : sint.nat (i + W64 1) = h.length + 1 := by
        show (sint.Z (i + W64 1)).toNat = _; omega
      have e2 : sint.nat (W64 (a.length : Int)) = a.length := by
        show (sint.Z (W64 (a.length : Int))).toNat = _; omega
      rw [e, e2, hlen, show h.length + 1 + ds.length - (h.length + 1) = ds.length by omega, hs,
        show h ++ (58 : w8) :: ds = (h ++ [(58 : w8)]) ++ ds by simp, List.drop_left' (by simp),
        List.take_length]
    rw [hdrop]
    wp_apply wp_Decimal as %n %ok %Hn
    have hm : decimalM ds (uint.nat (W64 65535)) = some (portNat a) := by
      rw [show uint.nat (W64 65535) = 65535 by rfl]
      exact (decimalM_iff ds 65535 (portNat a) (by decide)).2 ⟨hdec, hple⟩
    rw [hm] at Hn
    cases ok
    · simp at Hn
    simp only [Option.some.injEq, ↓reduceIte] at Hn
    have hn : n = W64 (portNat a : Int) := by
      have : uint.nat n = uint.nat (W64 (portNat a : Int)) := by rw [Hn]; word
      word
    subst hn
    try wp_auto
    wp_for_post
    iapply HΦ; itrivial
  · simp only [decide_eq_false hc]
    wp_auto
    wp_for_post
    iframe
    iexists _
    iframe
    ipureintro
    have hgt : (h.length : Int) < sint.Z i := by
      rcases Int.lt_or_le (h.length : Int) (sint.Z i) with hlt | hle
      · exact hlt
      apply False.elim
      have hi : sint.nat i = h.length := by
        have : sint.nat i = (sint.Z i).toNat := rfl
        omega
      rw [hi, hs] at hb
      simp at hb
      exact hc (hb.symm)
    have e : sint.Z (i - W64 1) = sint.Z i - 1 := by word
    rw [e]; omega

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
