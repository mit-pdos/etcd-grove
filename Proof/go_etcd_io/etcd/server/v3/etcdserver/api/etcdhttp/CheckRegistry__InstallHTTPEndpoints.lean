/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/CheckRegistry__InstallHTTPEndpoints.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__InstallHTTPEndpoints
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__installRootHTTPEndpoint
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__RootPath
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__runHealthChecks
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newHealthHandler
public import Spec.path.Join
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

attribute [-instance] pure_wp_slice_for_range

/-- One registered `HandlerFunc`. -/
private theorem regsOk_one (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pat : GoString) (f : GoFunc) :
    (□ ∀ pats : List GoString, http.handlerFnFor H a Rs pats pat f) ⊢
      etcdhttp.healthRegsOk H a Rs [(pat, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)] := by
  unfold etcdhttp.healthRegsOk
  iintro #Hf !> %reg %hreg %pats
  rw [List.mem_singleton] at hreg
  subst hreg
  iapply http.handlerFor_HandlerFunc
  iapply Hf

private theorem regsOk_append (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF)
    (hs hs' : List (GoString × GoInterface)) :
    etcdhttp.healthRegsOk H a Rs hs ∗ etcdhttp.healthRegsOk H a Rs hs' ⊢ etcdhttp.healthRegsOk H a Rs (hs ++ hs') := by
  unfold etcdhttp.healthRegsOk
  iintro ⟨#H1, #H2⟩ !> %reg %hreg
  rcases List.mem_append.1 hreg with h | h
  · iapply H1; ipureintro; exact h
  · iapply H2; ipureintro; exact h

set_option maxHeartbeats 4000000 in
theorem etcdhttp.CheckRegistry.InstallHTTPEndpoints.wp_proof
    (hHdl : http.Handle_spec (GF := GF))
    (hCtx : http.ReqContextCtx_spec (GF := GF))
    (hInst : etcdhttp.CheckRegistry.installRootHTTPEndpoint.spec (GF := GF) (hG := hG))
    (hRoot : etcdhttp.CheckRegistry.RootPath.spec (GF := GF) (hG := hG))
    (hRun : etcdhttp.CheckRegistry.runHealthChecks.spec (GF := GF) (hG := hG))
    (hNew : etcdhttp.newHealthHandler.spec (GF := GF) (hG := hG))
    (hJoin : path.Join.spec (GF := GF) (hG := hG)) :
    etcdhttp.CheckRegistry.InstallHTTPEndpoints.spec (GF := GF) (hG := hG) := by
  intro _ _ _ H a Rs V reg mux lg ct m regs hnot hnots hproto hprotos
  wp_start as ⟨#Hlg, #Hreg, Hmux⟩
  unfold http.Handle_spec at hHdl
  unfold http.ReqContextCtx_spec at hCtx
  ihave #Hreg' := Hreg
  iunfold etcdhttp.healthRegOk at Hreg'
  icases Hreg' with ⟨%mp, #Hct, #Hmpf, #Hm, %Hnames, -⟩
  obtain ⟨Hctok, Hkok⟩ := Hnames
  ihave #Hpath : isPkgInit (PROP := IProp GF) pkg_id.path $$ []
  · iPkgInit
  wp_auto
  ipersist reg
  ipersist lg
  ipersist mux
  wp_apply (wp_map_len_lt (K := GoString) (V := GoFunc)) $$ Hm as ⟨-, %Hlen⟩
  wp_apply (wp_slice_make3 (V := GoString)) as %sl0 ⟨Hsl, Hcap, -⟩
  (try wp_auto)
  -- the names, in the map's order
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (fun (keys : List GoString) (i : Int) => iprop(∃ (x : GoString) (sl : GoSlice),
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗ "k" ∷ k_ptr ↦ x ∗ "checkNames" ∷ checkNames_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* (keys.take i.toNat) ∗
      "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1))) $$ Hm
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [k checkNames Hsl Hcap]
  · iexists _, _
    simp only [named]
    iframe k checkNames Hcap
    isplitr
    · ipureintro; exact Int.le_refl _
    iExactEq Hsl; simp
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    wp_auto
    wp_apply wp_slice_literal (V := GoString) [key]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := GoString)) $$ [$Hsl $Hcap $Hlit] as %sl' ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists _, _
    simp only [named]
    have Htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega]
      rw [List.take_add_one, Hkey]; rfl
    rw [Htake]
    iframe
    ipureintro; omega
  iintro HP -
  iNamed HP
  rw [Int.toNat_natCast, ← Hklen, List.take_length]
  ipersist Hsl
  (try wp_auto)
  -- the registry's endpoint
  have hS : (fun k => k ∈ keys) = (fun k => ((m !! k).isSome : Prop)) := funext fun k => propext (Hkset k)
  wp_apply hInst H a Rs V reg mux lg ct m regs sl keys (fun k hk => (Hkset k).1 hk) hnot (by rw [hS]; exact hproto)
    $$ [$Hmux] as ⟨%h0, Hmux, #Hh0⟩
  · iframe #
  (try wp_auto)
  -- one endpoint for each name
  wp_apply (membership.wp_slice_for_range_ro (V := GoString) _ sl keys DFrac.discard _
    (fun i => iprop(∃ (x : GoString) (hs : List (GoString × GoInterface)), checkName_ptr ↦ x ∗
      http.muxOwn mux (regs ++ hs) ∗
      ⌜∀ p, p ∈ hs.map Prod.fst ↔ p = etcdhttp.healthRoot ct ∨
        ∃ k ∈ keys.take i, p = etcdhttp.healthSub ct k⌝ ∗
      etcdhttp.healthRegsOk H a Rs hs))) $$ Hsl [checkName Hmux]
  · iexists _, _
    iframe checkName Hmux Hh0
    ipureintro
    intro p; simp
  · imodintro
    iintro %i %k %hx ⟨%x0, %hs, Hcn, Hmux, %Hhs, #Hok⟩ -
    have hkm : k ∈ keys := List.mem_of_getElem? hx
    have hk := (Hkset k).1 hkm
    have hkn := Hkok k hk
    have htake : keys.take (i + 1) = keys.take i ++ [k] := by rw [List.take_add_one, hx]; rfl
    have hfresh : k ∉ keys.take i := by
      intro hm
      have hi : i < keys.length := (List.getElem?_eq_some_iff.1 hx).1
      have hnd : (keys.take (i + 1)).Nodup := Hknodup.sublist (List.take_sublist _ _)
      rw [htake, List.nodup_append] at hnd
      exact hnd.2.2 k hm k (List.mem_singleton.2 rfl) rfl
    wp_auto
    wp_apply hRoot reg ct DFrac.discard $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoString)
    isplitr
    · ipureintro; rfl
    iintro %jl ⟨Hjl, -⟩
    (try wp_auto)
    simp only [show sint.nat (W64 (0 + 1)) = 1 by rfl, List.set_cons_succ, List.set_cons_zero]
    wp_apply hJoin _ [etcdhttp.healthRoot ct, k] (DFrac.own 1) (by
      have h1 := Hctok.2.1
      have h2 := hkn.2.1
      have h3 : (go!"/" : List w8).length = 1 := rfl
      simp only [etcdhttp.healthRoot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_append, List.length_cons, List.length_nil]
      omega) $$ [$Hjl] as %sub ⟨%Hsub, -⟩
    rw [etcdhttp.healthSub_join Hctok hkn] at Hsub
    subst Hsub
    (try wp_auto)
    ipersist check
    wp_apply hNew H a Rs (fun γk => V γk k) _ (etcdhttp.healthSub ct k) lg _
      (hkn.last _) (hprotos k hk) $$ [] as %f ⟨%Hf, #Hh⟩
    · iframe Hlg
      unfold etcdhttp.healthFnOk
      iintro !> %γk %r %R %rd %Φ' #HR HRs HΦ'
      wp_auto
      wp_apply hCtx r R rd $$ [] as %ctx #Hctx
      · iframe #
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoString)
      isplitr
      · ipureintro; rfl
      iintro %cl ⟨Hcl, -⟩
      (try wp_auto)
      wp_apply hRun Rs V γk reg ct m ctx _ [k] _ (fun k' hk' => by rw [List.mem_singleton.1 hk']; exact hk)
        $$ [$Hcl $HRs] as %h ⟨-, HRs, #Hv⟩
      · iframe #
      (try wp_auto)
      iapply HΦ' $$ HRs
      iapply etcdhttp.healthVerdict_one $$ Hv
    (try wp_auto)
    wp_apply hHdl mux (regs ++ hs) (etcdhttp.healthSub ct k) _ $$ [$Hmux] as Hmux
    · ipureintro
      refine ⟨etcdhttp.healthSub_lit Hctok hkn, http.handlerRegOk_func f Hf, ?_⟩
      rw [List.map_append]
      intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hnots k hk hm
      · rcases (Hhs _).1 hm with h | ⟨k', hk', h⟩
        · exact etcdhttp.healthSub_ne_root ct k h
        · rw [etcdhttp.healthSub_inj h] at hfresh; exact hfresh hk'
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe Hsl
    iexists _, (hs ++ [(etcdhttp.healthSub ct k, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)])
    rw [← List.append_assoc]
    iframe Hcn Hmux
    isplitr
    · ipureintro
      intro p
      rw [htake, List.map_append, List.mem_append, Hhs p]
      simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | ⟨k', hk', h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨k', Or.inl hk', h⟩
        · exact Or.inr ⟨k, Or.inr rfl, h⟩
      · rintro (h | ⟨k', hk' | hk', h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨k', hk', h⟩)
        · subst hk'; exact Or.inr h
    iapply regsOk_append
    iframe Hok
    iapply regsOk_one $$ Hh
  iintro ⟨%x0, %hs, Hcn, Hmux, %Hhs, #Hok⟩ -
  rw [List.take_length] at Hhs
  (try wp_auto)
  iapply HΦ
  iexists hs
  iframe Hmux Hok
  ipureintro
  intro p
  rw [Hhs p]
  constructor
  · rintro (h | ⟨k, hk, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, (Hkset k).1 hk, h⟩
  · rintro (h | ⟨k, hk, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, (Hkset k).2 hk, h⟩

end proof

end EtcdGrove
end Perennial
