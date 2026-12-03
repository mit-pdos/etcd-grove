/-
The proof of `grpc.newRecvQueue` (`Spec/google_golang_org/grpc/newRecvQueue.lean`).
-/
module

public import Spec.google_golang_org.grpc.newRecvQueue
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

theorem grpc.newRecvQueue.wp_proof :
    grpc.newRecvQueue.spec (GF := GF) (hG := hG) := by
  intro I
  wp_start as HI
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iapply wp_fupd
  (try wp_auto)
  wp_apply chan.wp_make1 (V := Unit) as %ch %γch ⟨#Hch, %_, Hoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γch ch $$ Hch Hoc with Hbc
  (try wp_auto)
  irename «$r0» => Hq
  generalize «$r0_ptr» = q at *
  iStructNamed Hq
  ihave Hsl := ownSlice_nil (V := google_golang_org.grpc.recvMsg) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := google_golang_org.grpc.recvMsg) (GF := GF)
  imod sync.init_Mutex (recvQueueLockInv q I) ⊤ _ $$ mu [items signal Hbc HI Hsl Hcap] with #Hm
  · inext
    iunfold recvQueueLockInv
    iexists slice.nil, [], ch, γch
    simp only [named]
    iframe
    isplitl []
    · iexact Hsl
    iexact Hcap
  imodintro
  iapply HΦ
  iunfold isRecvQueue
  iexact Hm

end proof

end EtcdGrove
end Perennial
