/-
The proof of `grpc.serverTransportStream.closeStream`
(`Spec/google_golang_org/grpc/serverTransportStream__closeStream.lean`): under `s.mu`, the handle's
law turns the state's meaning to `streamDone`'s and gives the queue's update for the end item, which
`recvQueue.put` makes; then the cancel function (`cancelFnOk`).
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__closeStream
public import Spec.google_golang_org.grpc.recvQueue__put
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
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.serverTransportStream.closeStream.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_put : grpc.recvQueue.put.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.closeStream.spec (GF := GF) (hG := hG) := by
  intro s err
  wp_start as ⟨#Hs, %herr⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvStreamH at Hs
  icases Hs with ⟨%q, %I, %cf, %E, #Hrecv, #Hq, #Hcancel, #Hcf, #Hmu, #Hlaw⟩
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold srvStateLk at HR
  icases HR with ⟨%st, Hst, HE⟩
  (try wp_auto)
  by_cases hd : st = W32 3
  · rw [decide_eq_true hd]
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hst HE]
    · inext
      iunfold srvStateLk
      iexists st
      iframe Hst HE
    (try wp_auto)
    iapply HΦ
    itrivial
  rw [decide_eq_false hd]
  have hpre : st ≠ W32 3 ∧ srvEndErr err := ⟨hd, herr⟩
  imod Hlaw $$ %st %err %hpre HE with ⟨HE, HU⟩
  rw [show google_golang_org.grpc.streamDone = #(W32 3) from rfl]
  (try wp_auto)
  wp_apply wp_put q I (endItem err) $$ [$Hq HU]
  · iexact HU
  (try wp_auto)
  wp_apply wp_Unlock $$ [$Hmu $Hlk Hst HE]
  · inext
    iunfold srvStateLk
    iexists W32 3
    iframe Hst HE
  (try wp_auto)
  iunfold cancelFnOk at Hcf
  wp_bind (App (Val #cf) (Val #()))
  iapply Hcf
  inext
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
