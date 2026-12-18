/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__Defrag.lean` (#92 landing 2a, plain mode):
`b.defrag()`, through its spec. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Defrag
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__defrag

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `b.Defrag()`: see the file header. -/
theorem backend.backend.Defrag.wp_proof
    (hD : backend.backend.defrag.spec (GF := GF) (hG := hG)) :
    backend.backend.Defrag.spec (GF := GF) (hG := hG) := by
  intro hT hR γ P W Pk Pkh Sv Pr Hk md b qo path J j h
  wp_start as ⟨#Hb, #Hcmt, #Htag, Hopen, Hwb, Hwb2, Hwb3, Hlt, Hrd, #Hok, Hpath, #Hbf, Hdir⟩
  try wp_auto
  wp_apply (hD γ P W Pk Pkh Sv Pr Hk md b qo path J j h) $$ [$Hb $Hcmt $Htag $Hopen $Hwb $Hwb2 $Hwb3 $Hlt $Hrd $Hok $Hpath $Hbf $Hdir]
    as %err ⟨Hopen, Hlt, Hrd, Hpath, Hdir⟩
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
