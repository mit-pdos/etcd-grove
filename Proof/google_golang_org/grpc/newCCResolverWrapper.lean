/-
The proof of `grpc.newCCResolverWrapper`
(`Spec/google_golang_org/grpc/newCCResolverWrapper.lean`).
-/
module

public import Spec.google_golang_org.grpc.newCCResolverWrapper
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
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
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.newCCResolverWrapper.wp_proof :
    grpc.newCCResolverWrapper.spec (GF := GF) (hG := hG) := by
  intro cc addrs
  wp_start
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_apply chan.wp_make1 (V := Unit) as %ch %γch ⟨#Hch, %_, Hoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γch ch $$ Hch Hoc with Hbc
  (try wp_auto)
  irename «$r0» => Hr
  generalize «$r0_ptr» = ccr at *
  icases typedPointsto_not_null_dup _ _ _ $$ Hr with ⟨Hr, %Hnn⟩
  iStructNamedPrefix Hr "f"
  ihave Hsl := ownSlice_nil (V := google_golang_org.grpc.resolver.Address) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := google_golang_org.grpc.resolver.Address) (GF := GF)
  imod sync.init_Mutex (ccrLockInv ccr addrs) ⊤ _ $$ fmu [fclosed faddrs ferr fnotify Hbc Hsl Hcap] with #Hm
  · inext
    iunfold ccrLockInv
    iexists false, slice.nil, [], GoInterface.nil, ch, γch
    iframe
    isplitl [Hsl]
    · iexact Hsl
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    intro a ha
    cases ha
  ipersist fcc
  imodintro
  iapply HΦ
  iframe
  isplitr
  · ipureintro; exact Hnn
  iunfold ccrOk
  iframe #

end proof

end EtcdGrove
end Perennial
