/-
The proof of `grpc.serverTransport.Drain` (`Spec/google_golang_org/grpc/serverTransport__Drain.lean`):
a store of `draining` under `t.mu`.
-/
module

public import Spec.google_golang_org.grpc.serverTransport__Drain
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

theorem grpc.serverTransport.Drain.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.Drain.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ dd
  wp_start as #Ht
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, -, -, -, -, -, -, -, -, -, #Hmu, -⟩
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold srvConnLk at HR
  icases HR with ⟨%dr, %cl, %sp, Hdr, Hcl, Hsp, Hγ, Hbc, Hs⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hsp Hγ Hbc Hs]
  · inext
    iunfold srvConnLk
    iexists true, cl, sp
    iframe
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
