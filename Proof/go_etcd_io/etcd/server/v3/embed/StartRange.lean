/-
A range over a nil map, over the map of one serving context, and over `sctxs` after `sctx.close()`: `StartEtcd`'s deferred function and `Close` range so.
(p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (serveCtx)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- A range over a nil map. -/
theorem embed.range_nil (body : GoFunc) (key_type elem_type : go.GoType) :
    {{ (True : IProp GF) }}
      (App (App (Val (map.forRange key_type elem_type)) (Val #map.nil)) (Val #body))
    {{ RET executeVal; True }} := by
  wp_start
  iapply HΦ
  itrivial

private theorem lookup_singleton_isSome' (k x : GoString) (v : Loc) :
    (({[k := v]} : GMap GoString Loc) !! x).isSome ↔ x = k := by
  by_cases h : k = x
  · subst h; simp
  · have h' : ¬ x = k := fun e => h e.symm
    simp [h, h']

/-- The map of one key has size 1. -/
theorem embed.size_single (k : GoString) (v : Loc) : GMap.size ({[k := v]} : GMap GoString Loc) = 1 :=
  GMap.size_eq_length _ [k] (by simp) fun x => by rw [lookup_singleton_isSome']; simp

/-- A range over the map of the one key `k`: the body runs once. -/
theorem embed.range_single (P Q : IProp GF) (body : GoFunc) (mref v : Loc) (k : GoString) (dq : DFrac)
    (Φ : val → IProp GF) (h : P ⊢ WP (App (App (Val #body) (Val #k)) (Val #v)) {{ w, ⌜w = executeVal⌝ ∗ Q }}) :
    mref ↦${dq} ({[k := v]} : GMap GoString Loc) ∗ P ∗ (mref ↦${dq} ({[k := v]} : GMap GoString Loc) ∗ Q -∗ Φ executeVal) ⊢
      WP (App (App (Val (map.forRange go.string (go.GoType.PointerType serveCtx.ty))) (Val #mref)) (Val #body)) {{ Φ }} := by
  iintro ⟨Hm, HP, HΦ⟩
  iapply wp_map_for_range (K := GoString) (V := Loc) (fun _ (i : Int) => if i = 0 then P else iprop(⌜0 < i⌝ ∗ Q)) _ _ _ mref _ dq $$ Hm
  iintro %keys ⟨%Hmem, %Hlen, %Hnd⟩
  have h1 : keys = [k] := by
    have hm : ∀ x, x ∈ keys ↔ x = k := by
      intro x; rw [Hmem x, lookup_singleton_isSome']
    match keys, Hnd, hm with
    | [], _, hm => exact absurd ((hm k).2 rfl) (by simp)
    | [a], _, hm => rw [(hm a).1 (by simp)]
    | a :: b :: l, hnd, hm =>
      have ha := (hm a).1 (by simp); have hb := (hm b).1 (by simp)
      subst ha; subst hb; simp at hnd
  subst h1
  rw [← Hlen]
  isplitl [HP]
  · simp only [↓reduceIte]; iexact HP
  isplitr
  · imodintro
    iintro %i %key %w ⟨%Hk, %Hw⟩ HP
    have hi : i.toNat = 0 := by have := (List.getElem?_eq_some_iff.1 Hk).1; simpa using this
    rw [hi] at Hk
    obtain rfl : k = key := by simpa using Hk
    obtain rfl : v = w := by simpa [GMap.lookup_singleton] using Hw
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_left rfl]
      iapply wp_mono
      rotate_left
      · iapply h $$ HP
      iintro %w ⟨%hw, HQ⟩
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; exact hw
      rw [ite_eq_right (by decide)]
      iframe HQ
      ipureintro; decide
    · rw [ite_eq_right h0]
      icases HP with ⟨%hp, -⟩
      exfalso; omega
  rw [ite_eq_right (by simp)]
  iintro ⟨-, HQ⟩ Hm
  iapply HΦ
  iframe

/-- A range over the closed serving contexts, whose body keeps `P`. -/
theorem embed.range_closed (P : IProp GF) (body : GoFunc) (u : _root_.Perennial.net.url.URL) (sctxs : Loc) (Φ : val → IProp GF)
    (h : ∀ (k : GoString) (sc : Loc), embed.isClosedCtx sc ∗ P ⊢ WP (App (App (Val #body) (Val #k)) (Val #sc)) {{ w, ⌜w = executeVal⌝ ∗ P }}) :
    embed.ownSctxs embed.isClosedCtx u sctxs ∗ P ∗ (embed.ownSctxs embed.isClosedCtx u sctxs ∗ P -∗ Φ executeVal) ⊢
      WP (App (App (Val (map.forRange go.string (go.GoType.PointerType serveCtx.ty))) (Val #sctxs)) (Val #body)) {{ Φ }} := by
  iintro ⟨Hm, HP, HΦ⟩
  iunfold embed.ownSctxs at Hm
  icases Hm with (%hn | ⟨%sc, Hm, #Hc⟩)
  · subst hn
    wp_apply embed.range_nil
    iapply HΦ
    iframe HP
    unfold embed.ownSctxs
    ileft; ipureintro; rfl
  iapply embed.range_single iprop(embed.isClosedCtx sc ∗ P) P body sctxs sc u.Host' _ Φ (h _ sc) $$ [$Hm $Hc $HP HΦ]
  iintro ⟨Hm, HP⟩
  iapply HΦ
  iframe HP
  unfold embed.ownSctxs
  iright; iexists sc; iframe Hm Hc

end proof

end EtcdGrove
end Perennial
