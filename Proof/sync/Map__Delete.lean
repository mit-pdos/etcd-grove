/-
The proof of `Spec/sync/Map__Delete.lean`, over the translated body of Perennial's Go model of `Delete`
(`goose/model/overlay/sync/map.go`): `h := m.head.Load(); mapCheckKey(key)`, then
`for !m.head.CompareAndSwap(h, &mapEntry{key: key, deleted: true, next: h}) { h = m.head.Load() }`.
It takes effect at the compare-and-swap that succeeds, where the atomic update commits with `M` without
`k` (the deletion heads the list); a load or a failed compare-and-swap aborts it.
-/
module

public import Spec.sync.Map__Delete
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sync.Assumptions]

theorem sync.Map.Delete.wp_proof : sync.Map.Delete.spec (GF := GF) (hG := hG) := by
  intro m k Φ
  iintro #Hinit HAU
  rw [method_unfold]
  wp_call
  wp_auto
  wp_apply_core (sync.atomic.Pointer.wp_Load (T' := _root_.Perennial.sync.mapEntry) _ (syncMapHead m)
    (DFrac.own 1)) $$ [] [-]
  · iPkgInit
  iapply (syncMap_load_abort m (fun M => M.delete k) Φ) $$ HAU
  iintro %h HAU
  wp_auto
  wp_apply wp_mapCheckKey
  ihave HI : (∃ h : Loc, "h" ∷ h_ptr ↦ h ∗
      "HAU" ∷ (AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
        <{ syncMapOwn (hG := hG) m (M.delete k), COMM Φ #() }>) : IProp GF) $$ [h HAU]
  · iexists h
    iframe
  wp_for HI
  ipersist «$a1»
  wp_apply_core (sync.atomic.Pointer.wp_CompareAndSwap (T' := _root_.Perennial.sync.mapEntry) _
    (syncMapHead m) h «$a1_ptr») $$ [] [-]
  · iPkgInit
  iapply (syncMap_cas m h «$a1_ptr» ⟨k, interface.nil, true⟩ (fun M => M.delete k)
    (fun es => by simp [mapDenote]) Φ) $$ HAU
  · simp only [mapEntVal]
    iexact «$a1»
  · iintro HΦ
    simp only [_root_.decide_true]
    wp_auto
    simp only [intoVal_eq_iff, Bool.false_eq_true, decide_false, _root_.decide_true, ↓reduceIte]
    wp_auto
    iexact HΦ
  · iintro HAU %h' %Hne
    simp only [Hne, decide_false]
    wp_auto
    simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply_core (sync.atomic.Pointer.wp_Load (T' := _root_.Perennial.sync.mapEntry) _ (syncMapHead m)
      (DFrac.own 1)) $$ [] [-]
    · iPkgInit
    iapply (syncMap_load_abort m (fun M => M.delete k) Φ) $$ HAU
    iintro %h'' HAU
    wp_auto
    wp_for_post
    iframe
    iexists h''
    iframe

end proof

end EtcdGrove
end Perennial
