/-
Lean-first (no Rocq counterpart).

The proof of `etcdOptions`: one composite literal, whose fields are `etcdOptsM`'s and sync (`optsSyncs`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.etcdOptions

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem etcdOptions.wp_proof : etcdOptions.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  iapply HΦ
  unfold bbolt.optsAtSyncs
  isplitl
  · iexists _
    iframe
    ipureintro
    simp [bbolt.optsVal, bbolt.optsSyncs, bbolt.optsNoErr, etcdOptsM, bbolt.optsZero, bbolt.mapPopulate]
    word
  · ipureintro
    simp [bbolt.OptsM.ok, etcdOptsM, bbolt.optsZero, bbolt.loggerPtrOk, bbolt.mapPopulate]

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
