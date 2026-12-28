/-
**Closing a listener that is served** (#102 item 6, 2026-12-24): `l.Close()` from any thread, any number of times, by
`net`'s proved `Listener.Close` (`Net/Spec/net/Listener__Close.lean`) over the closer's view of the listener's state
(`netListenerClosable`, sealed: this file may `import all` it, `etc/import-all.txt`). It says nothing of the error: a second `Close` returns one.
-/
module

public import Proof.net.ListenerServe
import all Proof.net.ListenerServe
public import Net.Spec.net.Listener__Close

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std Iris.ProofMode Net

section close
variable [GooseExts] [GooseSemantics] [GooseInterp] [hX : HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

omit [HasExt netExt] package_sem' in
/-- A `*TCPListener` names one listener. -/
theorem lisAt_agree (t : Loc) (l₁ l₂ : w64) (x₁ x₂ : GoInterface) :
    net.lisAt (GF := GF) t l₁ x₁ ∗ net.lisAt t l₂ x₂ ⊢ ⌜l₁ = l₂⌝ := by
  unfold net.lisAt net.lisFd net.fdAt
  iintro ⟨⟨%n₁, -, ⟨%f₁, %c₁, %r₁, #Ht₁, %v₁, %h₁, #Hf₁, -, -⟩, -, -⟩,
    ⟨%n₂, -, ⟨%f₂, %c₂, %r₂, #Ht₂, %v₂, %h₂, #Hf₂, -, -⟩, -, -⟩⟩
  ihave %ht := typedPointsto_agree_wand t _ _ _ _ $$ Ht₁ Ht₂
  injection ht with hf _
  subst hf
  ihave %hv := typedPointsto_agree_wand f₁ _ _ _ _ $$ Hf₁ Hf₂
  subst hv
  ipureintro; exact h₁.1.symm.trans h₂.1

omit [HasExt netExt] package_sem' in
/-- A listener's state is exclusive. -/
theorem netLis_excl (hL : NetLocalGS GF) (l : w64) (a b : GoString) (o p : Bool) :
    netLis hL l a o ∗ netLis hL l b p ⊢ (False : IProp GF) := by
  letI := hL.allG
  unfold netLis
  iintro ⟨H1, H2⟩
  ihave %H := ghostMapElem_valid_2 l hL.γlis (.own 1) (.own 1) (a, o) (b, p) $$ H1 H2
  exact absurd H.1 (Iris.ORA.not_valid_excl_op_left (x := DFrac.own (1 : Qp)))

omit [HasExt netExt] package_sem' in
/-- **The right to serve a listener is exclusive**: no listener is served twice. -/
theorem netListenerServe_excl (l : GoInterface) (a b : GoString) :
    netListenerServe (hG := hG) l a ∗ netListenerServe (hG := hG) l b ⊢ |={⊤}=> False := by
  unfold netListenerServe netLisCloser
  iintro ⟨⟨%hX₁, %t₁, %lv₁, %x₁, %γ₁, %h₁, #Hl₁, -, #Hi₁, -, Hγ₁⟩,
    ⟨%hX₂, %t₂, %lv₂, %x₂, %γ₂, %h₂, #Hl₂, -, #Hi₂, -, Hγ₂⟩⟩
  obtain rfl : hX₁ = hX₂ := Subsingleton.elim _ _
  have ht : t₁ = t₂ := by
    have h := h₁.symm.trans h₂
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
    exact go.intoVal_inj h
  subst ht
  ihave %hlv := lisAt_agree t₁ lv₁ lv₂ x₁ x₂ $$ [$Hl₁ $Hl₂]
  subst hlv
  by_cases hγ : γ₁ = γ₂
  · subst hγ
    ihave %hbad := ghostVar_valid_2 γ₁ () 1 () 1 $$ Hγ₁ Hγ₂
    exfalso
    have h1 := hbad.1
    rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind
  have hd := ndot_ne_disjoint (nroot.@"net_listener_serve") hγ
  have hsub : (↑(netServeN γ₂) : CoPset) ⊆ ⊤ \ ↑(netServeN γ₁) := by
    intro p hp
    exact Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => hd p ⟨h, hp⟩⟩
  imod Hi₁ $$ %⊤ %CoPset.subseteq_top with ⟨%o₁, H₁, -⟩
  imod Hi₂ $$ %(⊤ \ ↑(netServeN γ₁)) %hsub with ⟨%o₂, H₂, -⟩
  iexfalso
  iapply netLis_excl $$ [$H₁ $H₂]

/-- `l.Close()` of a listener that may be served. -/
theorem wp_Close_closable (wp_Close : net.Listener.Close.spec (GF := GF) (hG := hG)) (l : GoInterface)
    (li : GoInterfaceOk) (hl : l = GoInterface.ok li) (a : GoString) :
    {{ netListenerClosable (hG := hG) l a }}
      (App (Val #(methods li.ty go!"Close" li.v)) (Val #()))
    {{ (err : GoInterface), RET #err; True }} := by
  subst hl
  wp_start_folded as Hl
  iunfold netListenerClosable at Hl
  icases Hl with ⟨%hX', %t, %lv, %x, %γ, %hl, #Hla, #Hat, #Hc⟩
  iunfold netLisCloser at Hc
  obtain rfl : hX = hX' := Subsingleton.elim _ _
  simp only [interface.mkOk, GoInterface.ok.injEq] at hl
  subst hl
  wp_apply (wp_Close t lv x a (fun _ => iprop(True))) $$ [] as %err -
  · iframe Hla
    isplitl []
    · iapply netLisAt_on $$ Hat
    ihave Ho : (|={⊤, ⊤ \ ↑(netServeN γ)}=> ∃ o, netLis (extLocalGS netExt (L := hG.goose_localGS)) lv a o ∗
        (netLis (extLocalGS netExt (L := hG.goose_localGS)) lv a false ={⊤ \ ↑(netServeN γ), ⊤}=∗ True)) $$ []
    · iapply Hc $$ %⊤ %CoPset.subseteq_top
    imod Ho with ⟨%o, Hk, Hclose⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists o
    iframe Hk
    iintro %res %- Hk
    imod Hmask
    imod Hclose $$ Hk with -
    imodintro
    itrivial
  iapply HΦ; itrivial

end close

end EtcdGrove
end Perennial
