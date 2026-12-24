/-
Proof of `Spec/go_etcd_io/etcd/client/v3/internal/resolver/EtcdManualResolver__state.lean`, over the
translated code (#81 group D, 2026-12-03). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver__state
public import Spec.go_etcd_io.etcd.client.v3.internal.endpoint.Interpret

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-! The range loop over the endpoints is proved by `wp_slice_for_range_ro`, at the `slice.forRange`
it is about, not unfolded by `wp_auto`. -/
attribute [-instance] pure_wp_slice_for_range

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads** (`for i, x := range s { body }`): `P i` holds
before the `i`-th iteration, and the body ends normally. (A copy of
`Proof/go_etcd_io/raft/v3/DescribeConfChange.lean`'s, which this package does not import.) -/
private theorem wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.internal.resolver.Assumptions]

open google_golang_org.grpc.resolver (Address Endpoint)

/-- An endpoint of one address among `eps`, read-only. -/
private def epOk (eps : List GoString) (e : Endpoint) : IProp GF :=
  iprop(∃ ads : List Address, e.Addresses' ↦*□ ads ∗ ⌜∀ a ∈ ads, grpcAddrIn eps a⌝)

private instance epOk_persistent (eps : List GoString) (e : Endpoint) :
    Persistent (epOk (GF := GF) eps e) := by
  unfold epOk; infer_instance

private theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i)]
  simp [List.getElem?_set_self h]

/-- `state()` makes `eps` endpoints (`make`), then fills the `i`-th with the one address of
`Interpret(endpoints[i])` (`ep` itself, a plain endpoint); its state has those endpoints, no
addresses and the resolver's service config. -/
theorem resolver.EtcdManualResolver.state.wp_proof
    (wp_Interpret : endpoint.Interpret.spec (GF := GF) (hG := hG)) :
    resolver.EtcdManualResolver.state.spec (GF := GF) (hG := hG) := by
  intro rv eps
  wp_start as ⟨#Hsl, #Hsc, %Hpl⟩
  ihave #Hep : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.endpoint $$ []
  · iPkgInit
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_apply (wp_slice_make2 (V := Endpoint) rv.endpoints'.len) as %esl ⟨Hes, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  wp_apply (wp_slice_for_range_ro (V := GoString) _ rv.endpoints' eps DFrac.discard _
    (fun i => iprop(∃ es : List Endpoint, esl ↦* es ∗ ⌜es.length = eps.length⌝ ∗
      ([∗list] e ∈ es.take i, epOk eps e) ∗ (∃ x : GoString, ep_ptr ↦ x) ∗
      (∃ k : w64, i_ptr ↦ k) ∗ eps_ptr ↦ esl))) $$ Hsl [Hes ep i eps]
  · iexists _
    iframe Hes eps
    isplitr
    · ipureintro; simp [Hlen.1]
    isplitr
    · simp only [List.take_zero]
      iapply BigSepL.bigSepL_nil.2
      itrivial
    isplitl [ep]
    · iexists _; iexact ep
    iexists _; iexact i
  · imodintro
    iintro %k %x %hx ⟨%es, Hes, %Hesl, #Hdone, ⟨%x0, Hep⟩, ⟨%k0, Hi⟩, Heps⟩ Hsl'
    have hk : k < eps.length := (List.getElem?_eq_some_iff.1 hx).1
    have hxe : x = eps[k] := ((List.getElem?_eq_some_iff.1 hx).2).symm
    have hplain := Hpl.2 x (List.mem_of_getElem? hx)
    wp_auto
    wp_apply wp_Interpret $$ []
    · iframe #
      ipureintro; exact ⟨hplain.1, hplain.2.1, hplain.2.2.1⟩
    try wp_auto
    wp_apply (wp_slice_literal (V := Address))
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    try wp_auto
    ihave %Hesl2 := ownSlice_len _ _ _ $$ Hes
    have hc : 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) < sint.Z esl.len := by
      obtain ⟨h1, h2⟩ := Hesl2
      constructor <;> word
    simp only [hc, and_self, ↓reduceIte]
    imod ownSlice_persist _ _ _ $$ Hasl with #Hasl
    wp_apply (wp_store_slice_index (t := Endpoint.ty) esl (sint.Z (W64 (k : Int))) es _) $$ [Hes]
      as Hes
    · iframe; ipureintro; obtain ⟨h1, h2⟩ := Hesl2; constructor <;> word
    have hkk : (sint.Z (W64 (k : Int))).toNat = k := by word
    rw [hkk]
    try wp_auto
    isplitr
    · ipureintro; rfl
    iframe Hsl'
    iexists _
    iframe Hes Heps
    isplitr
    · ipureintro; rw [List.length_set]; exact Hesl
    rw [take_set_succ es k _ (by omega)]
    isplitr
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hdone
      unfold epOk
      iexists _
      iframe Hasl
      ipureintro
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      refine ⟨?_, rfl, rfl, rfl⟩
      exact List.mem_of_getElem? hx
    isplitl [Hep]
    · iexists _; iexact Hep
    iexists _; iexact Hi
  · iintro ⟨%es, Hes, %Hesl, #Hdone, -, -, Heps⟩ -
    rw [← Hesl, List.take_length]
    imod ownSlice_persist _ _ _ $$ Hes with #Hes
    wp_auto
    iapply HΦ
    unfold grpcStateOk
    iexists [], es
    iframe Hes Hsc
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; intro a ha; cases ha
    iapply BigSepL.bigSepL_mono (Φ := fun _ e => epOk (GF := GF) eps e) ?_ $$ Hdone
    intro k e _
    unfold epOk
    exact .rfl

end proof

end EtcdGrove
end Perennial
