/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/NewLoggablePutRequest.lean`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggablePutRequest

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

theorem NewLoggablePutRequest.wp_proof :
    NewLoggablePutRequest.spec (GF := GF) (hG := hG) := by
  intro r k
  wp_start as #Hro
  iunfold PutRequest.redactRoK at Hro
  icases Hro with ⟨%Hr, %ksl, %vsl, %b, %lease, %pk, %iv, %il, #H1, #Hb, #H2, #H3, #H4, #H5, #H6, %Hk⟩
  wp_auto
  wp_alloc l as Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  ipersist Hl
  wp_auto
  iapply HΦ
  unfold loggablePutRequest.textRoK
  isplitr
  · ipureintro; exact Hnn
  iexists _, b
  iframe #
  ipureintro; exact Hk

end proof

end EtcdGrove
end Perennial
