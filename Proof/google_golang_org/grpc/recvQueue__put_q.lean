/-
The proof of `grpc.recvQueue.put`'s `spec_q` (`Spec/google_golang_org/grpc/recvQueue__put.lean`).
-/
module

public import Spec.google_golang_org.grpc.recvQueue__put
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

theorem grpc.recvQueue.put.wp_proof_q (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.recvQueue.put.spec_q (GF := GF) (hG := hG) := by
  intro q I m Q
  wp_start as ⟨#Hq, HU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isRecvQueue at Hq
  (try wp_auto)
  icases Hq with ⟨%γHq, #Hq⟩
  wp_apply wp_Lock $$ [$Hq] as ⟨Hlk, HR⟩
  iunfold recvQueueLockInv at HR
  iNamed HR
  wp_auto
  wp_apply wp_slice_literal (V := google_golang_org.grpc.recvMsg) [m]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
  try wp_auto
  ihave Hpb := Hbc
  wp_apply wp_broadcast_chan_close ch γ _ $$ [$Hpb] as -
  · imodintro; itrivial
  try wp_auto
  wp_apply chan.wp_make1 (V := Unit) as %ch' %γch' ⟨#Hch', %_, Hoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γch' ch' $$ Hch' Hoc with Hbc'
  try wp_auto
  imod HU $$ HI with ⟨HI, HQ⟩
  wp_apply wp_Unlock $$ [$Hq $Hlk Hitems Hsl Hcap Hsignal Hbc' HI]
  · inext
    iunfold recvQueueLockInv
    iexists sl', items ++ [m], ch', γch'
    simp only [named]
    iframe
  try wp_auto
  iapply HΦ
  iexact HQ

end proof

end EtcdGrove
end Perennial
