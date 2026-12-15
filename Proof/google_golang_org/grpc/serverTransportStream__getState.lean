/-
The proof of `grpc.serverTransportStream.getState`
(`Spec/google_golang_org/grpc/serverTransportStream__getState.lean`): a read of `s.state` under
`s.mu`, released by the deferred `Unlock`.
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__getState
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

theorem grpc.serverTransportStream.getState.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.getState.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hs
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvStreamH at Hs
  icases Hs with ⟨%q, %I, %cf, %E, -, -, -, -, #Hmu, -⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold srvStateLk at HR
  icases HR with ⟨%st, Hst, HE⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$Hmu $Hlk Hst HE]
  · inext
    iunfold srvStateLk
    iexists st
    iframe Hst HE
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
