/-
The proof of `grpc.ccResolverWrapper.update`
(`Spec/google_golang_org/grpc/ccResolverWrapper__update.lean`).
-/
module

public import Spec.google_golang_org.grpc.ccResolverWrapper__update
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Spec.google_golang_org.grpc.resolver.Address__Equal
public import Spec.google_golang_org.grpc.ccResolverWrapper__eagerDial

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [resolver_sem : google_golang_org.grpc.resolver.Assumptions]
variable [π : NetProtoGS]

theorem grpc.ccResolverWrapper.update.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_AddrEqual : resolver.Address.Equal.spec (GF := GF) (hG := hG))
    (wp_eagerDial : grpc.ccResolverWrapper.eagerDial.spec (GF := GF) (hG := hG)) :
    grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG) := by
  intro ccr cc addrs sl dq ads err
  wp_start as ⟨#Hccr, #Hdok, Hsl, %Hads⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hres : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver $$ []
  · iPkgInit
  ihave #Hccr0 := Hccr
  iunfold ccrOk at Hccr
  icases Hccr with ⟨#Hcc, #Hmu⟩
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold ccrLockInv at HR
  icases HR with ⟨%closed, %sl0, %ads0, %e0, %ch, %γc, Hclosed, Haddrs, Hsl0, Hcap0, %Hads0, Herr, Hnotify, Hbc⟩
  try wp_auto
  wp_if_destruct
  rotate_left
  · wp_apply wp_Unlock $$ [$Hmu $Hlk Hclosed Haddrs Hsl0 Hcap0 Herr Hnotify Hbc]
    · inext; iunfold ccrLockInv; iexists _, sl0, ads0, e0, ch, γc; iframe; ipureintro; exact Hads0
    try wp_auto
    iapply HΦ; iexact Hsl
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave IH : iprop(∃ (n : w64) (av : google_golang_org.grpc.resolver.Address) (slc : GoSlice)
      (adsc : List google_golang_org.grpc.resolver.Address),
      "i" ∷ i_ptr ↦ n ∗ "a" ∷ a_ptr ↦ av ∗ "Hsl" ∷ sl ↦*{dq} ads ∗
      "Haddrs" ∷ structFieldRef google_golang_org.grpc.ccResolverWrapper go!"addrs" ccr ↦ slc ∗
      "Hsl0" ∷ slc ↦* adsc ∗
      "Hcap0" ∷ ownSliceCap google_golang_org.grpc.resolver.Address slc (DFrac.own 1) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ ads.length ∧ ∀ a ∈ adsc, grpcAddrIn addrs a⌝)
      $$ [i a Hsl Haddrs Hsl0 Hcap0]
  · iexists W64 0, _, sl0, ads0
    simp only [named]
    iframe
    ipureintro
    exact ⟨by decide, by simp, Hads0⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < ads.length := by word
    obtain ⟨h, Hh⟩ : ∃ h, ads[sint.nat n]? = some h := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, by word⟩
    rw [ite_eq_left Hbnd]
    irename i => io
    wp_apply wp_load_slice_index sl (sint.Z n) _ dq h Hn.1 $$ [$Hsl] as Hsl
    · ipureintro; rw [show (sint.Z n).toNat = sint.nat n by rfl]; exact Hh
    have Hh_in : grpcAddrIn addrs h := Hads h (List.mem_of_getElem? Hh)
    rename_i io_ptr
    ihave %Hlen0 := ownSlice_len _ _ _ $$ Hsl0
    ihave IH2 : iprop(∃ (m : w64) (bv : google_golang_org.grpc.resolver.Address) (kv : Bool),
        "i" ∷ i_ptr ↦ m ∗ "b" ∷ b_ptr ↦ bv ∗ "known" ∷ known_ptr ↦ kv ∗ "a" ∷ a_ptr ↦ h ∗
        "Hsl0" ∷ slc ↦* adsc ∗ "%Hm" ∷ ⌜0 ≤ sint.Z m ∧ sint.nat m ≤ adsc.length⌝) $$ [i b known a Hsl0]
    · iexists W64 0, _, false
      simp only [named]
      iframe
      ipureintro
      exact ⟨by decide, by simp⟩
    wp_for IH2
    wp_if_destruct
    · have Hlt2 : sint.nat m < adsc.length := by word
      obtain ⟨h2, Hh2⟩ : ∃ h2, adsc[sint.nat m]? = some h2 := ⟨_, List.getElem?_eq_getElem Hlt2⟩
      have Hbnd2 : 0 ≤ sint.Z m ∧ sint.Z m < sint.Z slc.len := ⟨Hm.1, by word⟩
      rw [ite_eq_left Hbnd2]
      wp_apply wp_load_slice_index slc (sint.Z m) _ (DFrac.own 1) h2 Hm.1 $$ [$Hsl0] as Hsl0
      · ipureintro; rw [show (sint.Z m).toNat = sint.nat m by rfl]; exact Hh2
      have Hh2_in : grpcAddrIn addrs h2 := Hn.2.2 h2 (List.mem_of_getElem? Hh2)
      rw [MethodUnfold.method_unfold (t := go.GoType.PointerType google_golang_org.grpc.resolver.Address.ty)
        (m := go!"Equal")]
      wp_auto
      wp_apply wp_AddrEqual
      · ipureintro
        exact ⟨Hh_in.2.1, Hh2_in.2.1, Hh_in.2.2.1, Hh2_in.2.2.1, Hh_in.2.2.2, Hh2_in.2.2.2⟩
      have hm1 : sint.nat (m + W64 1) = sint.nat m + 1 := by word
      wp_if_destruct
      · wp_for_post
        iframe
        iexists m + W64 1, h2, true
        simp only [named]
        iframe
        ipureintro
        rw [hm1]; exact ⟨by word, by omega⟩
      · wp_for_post
        iframe
        iexists m + W64 1, h2, kv
        simp only [named]
        iframe
        ipureintro
        rw [hm1]; exact ⟨by word, by omega⟩
    · have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      cases kv
      · wp_auto
        wp_apply wp_slice_literal (V := google_golang_org.grpc.resolver.Address) [h]
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        wp_apply wp_slice_append $$ [$Hsl0 $Hcap0 $Hsl1] as %sl' ⟨Hsl0, Hcap0, -⟩
        try wp_auto
        wp_apply wp_fork $$ []
        · wp_apply wp_eagerDial ccr cc addrs h $$ [$Hpkg $Hccr0 $Hdok]
          · ipureintro; exact Hh_in
          ipureintro; exact isPanic_intoVal ()
        try wp_auto
        wp_for_post
        iframe
        iexists n + W64 1, h, sl', adsc ++ [h]
        simp only [named]
        iframe
        ipureintro
        rw [hn1]
        refine ⟨by word, by omega, ?_⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact Hn.2.2 a ha
        · rw [List.mem_singleton.mp ha]; exact Hh_in
      · wp_auto
        wp_for_post
        iframe
        iexists n + W64 1, h, slc, adsc
        simp only [named]
        iframe
        ipureintro
        rw [hn1]
        exact ⟨by word, by omega, Hn.2.2⟩
  · -- `ccr.addrs` is no longer nil once a state is reported
    wp_if_destruct
    all_goals try wp_if_destruct
    all_goals try
      (wp_apply wp_slice_literal (V := google_golang_org.grpc.resolver.Address) []
       isplitr
       · ipureintro; rfl
       iclear Hsl0 Hcap0
       iintro %sl1 ⟨Hsl0, Hcap0⟩
       wp_auto)
    all_goals try wp_if_destruct
    all_goals
      wp_apply wp_broadcast_chan_close ch γc _ $$ [$Hbc] as -
      · imodintro; itrivial
      try wp_auto
      wp_apply chan.wp_make1 (V := Unit) as %ch' %γch' ⟨#Hch', %_, Hoc⟩
      imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γch' ch' $$ Hch' Hoc with Hbc'
      try wp_auto
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hclosed Haddrs Hsl0 Hcap0 Herr Hnotify Hbc']
      · inext; iunfold ccrLockInv; iexists false, _, _, _, ch', γch'; iframe; ipureintro
        first | exact Hn.2.2 | (intro a ha; cases ha)
      try wp_auto
      iapply HΦ; iexact Hsl

end proof

end EtcdGrove
end Perennial
