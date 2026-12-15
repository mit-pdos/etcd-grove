/-
The proof of `grpc.clientTransportStream.Trailer`
(`Spec/google_golang_org/grpc/clientTransportStream__Trailer.lean`): under `s.mu`, the caller's update
gives the trailer map's read access, `metadata.MD.Copy.spec` (the value receiver) copies it, and the
update's second half gives the meaning back (as `Status`'s proof).
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__Trailer
public import Spec.google_golang_org.grpc.metadata.MD__Copy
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
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.clientTransportStream.Trailer.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Copy : metadata.MD.Copy.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.Trailer.spec (GF := GF) (hG := hG) := by
  intro s E Q
  wp_start as ⟨#Hmu, HU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hmd : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
  · iPkgInit
  iunfold cliStateMu at Hmu
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold cliStateLk at HR
  icases HR with ⟨%σ, H1, H2, H3, H4, H5, H6, H7, H8, H9, HE⟩
  imod HU $$ HE with ⟨%m, %V, %dq, %dv, Hm, Hvs, Hback⟩
  (try wp_auto)
  wp_apply (wp_Copy σ.trl m dq V dv) $$ [$Hm $Hvs] as %out ⟨Hm, Hvs, Hout⟩
  imod Hback $$ Hm Hvs with ⟨HE, HQ⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 HE]
  · inext
    iunfold cliStateLk
    iexists σ
    iframe
  (try wp_auto)
  icases Hout with ⟨%m', Hout, %Hk, Hvals⟩
  iapply HΦ
  iexists σ, m, m', V
  iframe
  ipureintro; exact Hk

end proof

end EtcdGrove
end Perennial
