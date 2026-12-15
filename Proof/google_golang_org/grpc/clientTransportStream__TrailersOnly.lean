/-
The proof of `grpc.clientTransportStream.TrailersOnly`
(`Spec/google_golang_org/grpc/clientTransportStream__TrailersOnly.lean`): `waitOnHeader`'s spec, then
the field read under `s.mu` (as `Status`'s proof), the caller's update run on the meaning.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__TrailersOnly
public import Spec.google_golang_org.grpc.clientTransportStream__waitOnHeader
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.clientTransportStream.TrailersOnly.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_waitOnHeader : grpc.clientTransportStream.waitOnHeader.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.TrailersOnly.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I ci cd Q
  wp_start as ⟨#Hs, #Hctx, #Hrst, HU, HQ⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #HsH : (cliStreamH s cs Svc Pc fs κ ent γ E I : IProp GF) $$ []
  · iexact Hs
  iunfold cliStreamH at Hs
  icases Hs with ⟨%γc, %addrs, %ics, %dopts, %Ok, #Hcc, #Hconn, #Hctxf, #Hmeth, #Hmax, #Hrecv,
    #Hhch, #Hdch, #Hca, #Hcis, #Hq, #Hcore, #Hbh, #Hbd, #Hwmu, #Hmu⟩
  iunfold cliStateMu at Hmu
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_waitOnHeader s cs Svc Pc fs κ ent γ E I ci cd $$ [HU] as -
  · iframe #
    iexact HU
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold cliStateLk at HR
  icases HR with ⟨%σ, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hch, HE⟩
  imod HQ $$ HE with ⟨HE, HQ⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
  · inext
    iunfold cliStateLk
    iexists σ
    dsimp only
    iframe
  (try wp_auto)
  iapply HΦ
  iexists σ
  iframe HQ
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
