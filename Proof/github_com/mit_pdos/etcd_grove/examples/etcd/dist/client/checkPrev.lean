/- Lean-first (no Rocq counterpart). The proof of `checkPrev` (#101 item 11): the loop over the
pointers; at a non-nil one, the inner loop over the events before it computes the key's record
(`prevVars`: `putsRec` of the events so far, in the four variables), and the premise's `*KeyValue`
holds it, so no test fails. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkPrev

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.cache.v3 etcdstart

section pure
variable [GooseExts]

/-- `checkPrev`'s variables after the events `n` of them (`ver`, `create`, `last`, `val`) hold the
record `o` (`putsRec`): none, the zero values; some, its fields, its version positive and at most
`n`, no lease. -/
def prevVars (n : Nat) (o : Option KVRec) (ver create last : w64) (val : GoString) : Prop :=
  match o with
  | none => ver = W64 0 ∧ create = W64 0 ∧ last = W64 0 ∧ val = []
  | some r => ver = r.version ∧ create = r.createRev ∧ last = r.modRev ∧ val = r.value ∧
      r.lease = W64 0 ∧ 0 < sint.Z ver ∧ sint.Z ver ≤ n

/-- `prevVars` of no record does not depend on the count (stated so that no check compares two
counts). -/
theorem prevVars_none (n : Nat) (ver create last : w64) (val : GoString) :
    prevVars n none ver create last val ↔ (ver = W64 0 ∧ create = W64 0 ∧ last = W64 0 ∧ val = []) :=
  Iff.rfl

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxRecDepth 16384 in
theorem checkPrev.wp_proof : checkPrev.spec (GF := GF) (hG := hG) := by
  intro esl psl evs ps hlen
  wp_start as ⟨#He, #Hp, #Hpre⟩
  ihave %Hel := ownSlice_len $$ He
  ihave %Hpl := ownSlice_len $$ Hp
  wp_auto
  rename_i iu_ptr
  ihave HI : (∃ (j : w64) (p0 : Loc) (iu : w64),
      "i" ∷ i_ptr ↦ j ∗ "p" ∷ p_ptr ↦ p0 ∗ "iu" ∷ iu_ptr ↦ iu ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z psl.len⌝ : IProp GF) $$ [-HΦ evs]
  · iexists W64 0, _, _
    iframe
    ipureintro; constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z psl.len := ⟨Hj.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ps (sint.nat j) as p
    wp_apply wp_load_slice_index psl (sint.Z j) ps DFrac.discard p Hj.1 $$ [Hp] as -
    · iframe #; ipureintro; exact Hp_lookup
    (try wp_auto)
    wp_if_destruct
    · -- `nil`: allowed
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _, _
      iframe
      ipureintro; constructor <;> word
    -- the event and the premise's record
    obtain ⟨x, hx⟩ : ∃ x, evs[sint.nat j]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 Hp_lookup).1)⟩
    ihave ⟨%rc, %Hrc, #Hkv⟩ := Hpre $$ %(sint.nat j) %x %p %hx %Hp_lookup %Hif
    icases kvValAt_elim $$ Hkv with ⟨%keySl, %valSl, #HkF, #HkS, #HcF, #HmF, #HvrF, #HvF, #HvS, #HlF⟩
    have hxl : evs[(sint.Z j).toNat]? = some x := hx
    have hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z esl.len := by
      refine ⟨Hj.1, ?_⟩
      have h1 : (sint.Z esl.len).toNat = evs.length := Hel.1.symm
      have h2 : (sint.Z psl.len).toNat = ps.length := Hpl.1.symm
      have h3 := Hel.2; have h4 := Hpl.2
      omega
    icases ownSlice_elem_acc (sint.Z j) x esl DFrac.discard evs Hj.1 hxl $$ He with ⟨#Hx, -⟩
    icases (github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Event.Event_access_load_Key
        (sliceIndexRef wev (sint.Z j) esl) x DFrac.discard).access_strict $$ Hx with ⟨#HxK, -⟩
    (try wp_auto)
    ihave IJ : (∃ (k : w64) (ver create last : w64) (val : GoString),
        "j" ∷ j_ptr ↦ k ∗ "ver" ∷ ver_ptr ↦ ver ∗ "create" ∷ create_ptr ↦ create ∗
        "last" ∷ last_ptr ↦ last ∗ "val" ∷ val_ptr ↦ val ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z j ∧
          prevVars (sint.nat k) (putsRec x.Key' (evs.take (sint.nat k))) ver create last val⌝ :
        IProp GF) $$ [j ver create last val]
    · iexists W64 0, W64 0, W64 0, W64 0, []
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, putsRec_nil]
      exact ⟨rfl, rfl, rfl, rfl⟩
    wp_for IJ
    wp_if_destruct
    all_goals (try (replace Hif : sint.Z k < sint.Z j := by simpa using Hif))
    all_goals (try (replace Hif : ¬ sint.Z k < sint.Z j := by simpa using Hif))
    all_goals (try simp only [if_decide_bool_eq_false, if_decide_bool_eq_true, Hif, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte, ite_true, ite_false])
    all_goals iterate 8 ((try wp_auto); (try rw [if_pos hbj]))
    · -- the inner loop: event `k`
      have Hk2 := Hif
      obtain ⟨y, hy⟩ : ∃ y, evs[sint.nat k]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by have := Hel.1; word)⟩
      have hyl : evs[(sint.Z k).toNat]? = some y := hy
      icases ownSlice_elem_acc (sint.Z k) y esl DFrac.discard evs Hk.1 hyl $$ He with ⟨#Hy, -⟩
      icases (github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Event.Event_access_load_Key
          (sliceIndexRef wev (sint.Z k) esl) y DFrac.discard).access_strict $$ Hy with ⟨#HyK, -⟩
      icases (github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Event.Event_access_load_Rev
          (sliceIndexRef wev (sint.Z k) esl) y DFrac.discard).access_strict $$ Hy with ⟨#HyR, -⟩
      icases (github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Event.Event_access_load_Val
          (sliceIndexRef wev (sint.Z k) esl) y DFrac.discard).access_strict $$ Hy with ⟨#HyV, -⟩
      have htake : evs.take (sint.nat (k + W64 1)) = evs.take (sint.nat k) ++ [y] := by
        rw [show sint.nat (k + W64 1) = sint.nat k + 1 by word, List.take_add_one, hy]; rfl
      obtain ⟨hk0, hkj, hpv⟩ := Hk
      have hbk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z esl.len := by
        refine ⟨hk0, ?_⟩
        have h1 : (sint.Z esl.len).toNat = evs.length := Hel.1.symm
        have h2 : (sint.Z psl.len).toNat = ps.length := Hpl.1.symm
        have h3 := Hel.2; have h4 := Hpl.2
        have := Hj.2; omega
      iterate 8 ((try wp_auto); (try rw [if_pos hbj]); (try rw [if_pos hbk]))
      iterate 8 ((try wp_auto); (try rw [if_pos hbj]); (try rw [if_pos hbk]))
      wp_if_destruct
      · -- the same key
        have Hkey := Hif
        have hstep : putsRec x.Key' (evs.take (sint.nat (k + W64 1))) =
            putsStep x.Key' (putsRec x.Key' (evs.take (sint.nat k))) y := by
          rw [htake, putsRec_snoc]
        iterate 8 ((try wp_auto); (try rw [if_pos hbj]); (try rw [if_pos hbk]))
        wp_if_destruct
        · -- the key's first put
          iterate 8 ((try wp_auto); (try rw [if_pos hbj]); (try rw [if_pos hbk]))
          wp_for_post
          iframe
          iexists k + W64 1, _, y.Rev', y.Rev', y.Val'
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [hstep]
          unfold putsStep
          rw [if_pos Hkey]
          revert hpv
          cases putsRec x.Key' (evs.take (sint.nat k)) with
          | none =>
            intro _
            exact ⟨by word, rfl, rfl, rfl, rfl, by word, by word⟩
          | some r =>
            intro hpv
            exfalso
            obtain ⟨-, -, -, -, -, hp0, -⟩ := hpv
            first | (rw [Hif] at hp0; revert hp0; word) | (revert hp0; word) | simp at hp0
        · iterate 8 ((try wp_auto); (try rw [if_pos hbj]); (try rw [if_pos hbk]))
          wp_for_post
          iframe
          iexists k + W64 1, ver + W64 1, create, y.Rev', y.Val'
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [hstep]
          unfold putsStep
          rw [if_pos Hkey]
          revert hpv
          cases putsRec x.Key' (evs.take (sint.nat k)) with
          | none =>
            intro hpv; exfalso; exact Hif hpv.1
          | some r =>
            intro hpv
            obtain ⟨hv, hc, -, -, hl, hp0, hpn⟩ := hpv
            exact ⟨by rw [hv], hc, rfl, rfl, rfl, by word, by word⟩
      · -- another key
        iterate 8 ((try wp_auto); (try rw [if_pos hbj]); (try rw [if_pos hbk]))
        wp_for_post
        iframe
        iexists k + W64 1, ver, create, last, val
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [htake, putsRec_snoc]
        unfold putsStep
        rw [if_neg Hif]
        revert hpv
        cases putsRec x.Key' (evs.take (sint.nat k)) with
        | none => intro hpv; rw [prevVars_none] at hpv ⊢; exact hpv
        | some r =>
          intro hpv
          dsimp only [prevVars] at hpv ⊢
          obtain ⟨hv, hc, hl, hvl, hle, hp0, hpn⟩ := hpv
          exact ⟨hv, hc, hl, hvl, hle, hp0, by word⟩
    -- the checks
    have Hk2 := Hif
    obtain ⟨hk0, hkj, hpv⟩ := Hk
    have hkeq : sint.nat k = sint.nat j := by word
    rw [hkeq, Hrc] at hpv
    obtain ⟨hv, hc, hl, hvl, hle, hp0, -⟩ := hpv
    subst hv hc hl hvl
    (try wp_auto)
    repeat (first
      | (rw [if_pos hbj]; (try wp_auto))
      | (wp_apply wp_bytes_to_string keySl (KVRec.toKv x.Key' rc).key DFrac.discard $$ [HkS] as -;
          iframe #; (try wp_auto))
      | (wp_apply wp_bytes_to_string valSl (KVRec.toKv x.Key' rc).value DFrac.discard $$ [HvS] as -;
          iframe #; (try wp_auto))
      | (wp_if_destruct; exfalso; first
          | (rw [Hif] at hp0; revert hp0; word)
          | (simp_all [KVRec.toKv]; done)))
    simp only [hle, decide_true, Bool.not_true]
    (try wp_auto)
    wp_for_post
    iframe
    iexists j + W64 1, _, _
    iframe
    ipureintro; constructor <;> word
  · (try wp_auto)
    iapply HΦ; itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
