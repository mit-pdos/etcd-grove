/-
Proof of `Spec/go_etcd_io/etcd/api/v3/version/jsonSetErr.lean` (jsongen's generated code): a load, a
comparison with nil, a store of a fresh `*jsoncodec.Error`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.version.jsonSetErr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.api.v3 in
theorem version.jsonSetErr.wp_proof :
    version.jsonSetErr.spec (GF := GF) (hG := hG) := by
  intro e set
  wp_start as He
  iunfold etcdserverpb.errOwn at He
  icases He with ⟨%ev, He, %Hev⟩
  wp_auto
  cases ev with
  | nil =>
    wp_auto
    wp_alloc x as Hx
    wp_auto
    iapply HΦ
    iunfold etcdserverpb.errOwn
    iexists _
    iframe
    ipureintro; simp [interface.mkOk]
  | ok i =>
    wp_auto
    iapply HΦ
    iunfold etcdserverpb.errOwn
    iexists GoInterface.ok i
    iframe
    ipureintro
    simp

end proof

end EtcdGrove
end Perennial
