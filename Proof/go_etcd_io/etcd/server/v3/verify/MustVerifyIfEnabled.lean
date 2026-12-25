/-
Proof of `Spec/go_etcd_io/etcd/server/v3/verify/MustVerifyIfEnabled.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.verify.MustVerifyIfEnabled
public import Spec.go_etcd_io.etcd.server.v3.verify.VerifyIfEnabled

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.verify.Assumptions]

theorem srvverify.MustVerifyIfEnabled.wp_proofUnset (wp_VerifyIfEnabled : srvverify.VerifyIfEnabled.specUnset (GF := GF) (hG := hG)) :
    srvverify.MustVerifyIfEnabled.specUnset (GF := GF) (hG := hG) := by
  intro cfg
  wp_start as %Hoff
  wp_auto
  wp_apply wp_VerifyIfEnabled cfg $$ []
  · iframe #
    ipureintro; exact Hoff
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
