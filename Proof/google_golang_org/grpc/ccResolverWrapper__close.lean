/-
The proof of `grpc.ccResolverWrapper.close`
(`Spec/google_golang_org/grpc/ccResolverWrapper__close.lean`): under `ccr.mu` (`ccrLockInv`), the
broadcast channel closed and a fresh one made, as `update`'s proof; then the built resolver's `Close`
(`grpcResolverBuilt`) gives the builder's state back.
-/
module

public import Spec.google_golang_org.grpc.ccResolverWrapper__close
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.ccResolverWrapper.close.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.ccResolverWrapper.close.spec (GF := GF) (hG := hG) := by
  intro ccr conn addrs S
  wp_start as Hpre
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  icases Hpre with (⟨%Hnil, HS⟩ | ⟨%Hnn, #Hccr, %r, Hr, Harm⟩)
  · subst Hnil
    wp_auto
    iapply HΦ
    iframe
    ileft; ipureintro; rfl
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hnn
  iunfold ccrOk at Hccr
  icases Hccr with ⟨#Hcc, #Hmu⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold ccrLockInv at HR
  icases HR with ⟨%closed, %sl0, %ads0, %e0, %ch, %γc, Hclosed, Haddrs, Hsl0, Hcap0, %Hads0, Herr,
    Hnotify, Hbc⟩
  try wp_auto
  wp_apply wp_broadcast_chan_close ch γc _ $$ [$Hbc] as -
  · imodintro; itrivial
  try wp_auto
  wp_apply chan.wp_make1 (V := Unit) as %ch' %γch' ⟨#Hch', %_, Hoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γch' ch' $$ Hch' Hoc with Hbc'
  try wp_auto
  wp_apply wp_Unlock $$ [$Hmu $Hlk Hclosed Haddrs Hsl0 Hcap0 Herr Hnotify Hbc']
  · inext; iunfold ccrLockInv; iexists true, sl0, ads0, e0, ch', γch'; iframe; ipureintro; exact Hads0
  try wp_auto
  icases Harm with (⟨%Hrn, HS⟩ | Hbuilt)
  · subst Hrn
    wp_auto
    iapply HΦ
    iframe
  · iunfold grpcResolverBuilt at Hbuilt
    icases Hbuilt with ⟨%ii, %Hii, -, HClose⟩
    subst Hii
    wp_auto
    wp_apply HClose
    iintro HS
    wp_auto
    iapply HΦ
    iframe
end proof

end EtcdGrove
end Perennial
