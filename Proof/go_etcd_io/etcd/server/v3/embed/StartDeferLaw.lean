/-
Proof of the rules of `StartEtcd`'s deferred function (`StartDefer.lean`), and a range over the map of one serving context. (p2-su-start, 2026-12-25)
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartDefer
public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__close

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

theorem embed.startDefer.lawOk_holds : embed.startDefer.lawOk (GF := GF) (hG := hG) := by
  intro eP errP servingP e
  iintro %Φ ⟨e, err⟩ HΦ
  unfold embed.startDefer
  cases hd : decide (e = null)
  all_goals
    wp_auto
    iapply HΦ
    iframe

theorem embed.startDefer.lawFail_holds (Lp Lc : GoInterface → IProp GF) (wp_close : embed.serveCtx.close.spec (GF := GF) (hG := hG))
    (wp_Close : embed.Etcd.Close.lawEarly (GF := GF) (hG := hG) Lp) :
    embed.startDefer.lawFail (GF := GF) (hG := hG) Lp Lc := by
  intro eP errP servingP e err c us u hne herr
  iintro %Φ ⟨#Hpkg, e, err, serving, He⟩ HΦ
  unfold embed.startDefer
  iunfold embed.ownEtcdEarly at He
  iNamed He
  icases Esctxs with ⟨%sctxs, Esctxs, Hm⟩
  cases err with
  | nil => exact absurd rfl herr
  | ok ei => ?_
  rw [decide_eq_false hne]
  wp_auto
  -- the serving contexts, if there are any
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗ eP ↦ e ∗ embed.ownSctxs embed.isClosedCtx u sctxs)) $$ [e sctx Hm]
  · iunfold embed.ownSctxs at Hm
    icases Hm with (%hn | ⟨%sc, Hm, Hc⟩)
    · subst hn
      wp_apply embed.range_nil
      iframe e
      isplitr
      · ipureintro; rfl
      unfold embed.ownSctxs
      ileft; ipureintro; rfl
    iapply embed.range_single iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ sctx_ptr ↦ null ∗
      embed.ownServeCtx Lc c.logger' u sc) (embed.isClosedCtx sc) $$ [$Hm sctx Hc e]
    rotate_left
    · iframe Hpkg sctx Hc
      iintro ⟨Hm, Hc⟩
      isplitr
      · ipureintro; rfl
      iframe e
      unfold embed.ownSctxs
      iright; iexists sc; iframe
    iintro ⟨#Hpkg, sctx, Hc⟩
    wp_auto
    wp_apply wp_close Lc c.logger' u sc $$ [Hc] as Hc
    · iframe Hc
      try iPkgInit
    try wp_auto
    iframe Hc
    ipureintro; rfl
  iintro %w ⟨%hw, e, Hm⟩
  subst hw
  wp_auto
  wp_apply wp_Close e c us u $$ [Ecfg Emu Eonce Estop Eserver Eerrc Emetrics Etracing Epeers Eclients Esctxs Hm]
  · iframe #
    unfold embed.ownEtcdEarly
    simp only [named]
    iframe Ecfg Emu Eonce Estop Eserver Eerrc Emetrics Etracing Epeers Eclients; iframe #
    iexists sctxs; iframe Esctxs Hm
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
