/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/newLoggableValueCompare.lean`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.newLoggableValueCompare

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem newLoggableValueCompare.wp_proof :
    newLoggableValueCompare.spec (GF := GF) (hG := hG) := by
  intro c cv x k
  wp_start as ⟨#Hro, #Hcv⟩
  iunfold Compare.textRoK at Hro
  icases Hro with ⟨%Hc, %b3, %bv, %b5, %uf, ⟨%f1, #H1⟩, ⟨%f2, #H2⟩, ⟨%f3, #H3, #Hb3⟩, -, ⟨%f5, #H5, #Hb5⟩, -, -, %Hk⟩
  iapply wp_fupd
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  ipersist «$r0»
  imodintro
  iapply HΦ
  unfold loggableValueCompare.textRoK
  isplitr
  · ipureintro; exact Hnn
  iexists _, b3, b5
  iframe #
  ipureintro; omega

end proof

end EtcdGrove
end Perennial
