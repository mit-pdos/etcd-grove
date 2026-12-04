/-
The proof of `grpc.clientTransportStream.RecvCompress`
(`Spec/google_golang_org/grpc/clientTransportStream__RecvCompress.lean`): `waitOnHeader`'s spec, then the
field's read through the header channel's payload (`cliHdrP`).
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__RecvCompress
public import Spec.google_golang_org.grpc.clientTransportStream__waitOnHeader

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

theorem grpc.clientTransportStream.RecvCompress.wp_proof
    (wp_waitOnHeader : grpc.clientTransportStream.waitOnHeader.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.RecvCompress.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I ci cd
  wp_start as ⟨#Hs, #Hctx, #Hrst, HU⟩
  (try wp_auto)
  wp_apply wp_waitOnHeader s cs Svc Pc fs κ ent γ E I ci cd $$ [HU] as ⟨#HP, -⟩
  · iframe #
    iexact HU
  iunfold cliHdrP at HP
  icases HP with ⟨%v, #Hv⟩
  (try wp_auto)
  iapply HΦ
  iexact Hv

end proof

end EtcdGrove
end Perennial
