/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/Trace__SetStartTime.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__SetStartTime

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

theorem traceutil.Trace.SetStartTime.wp_proof :
    traceutil.Trace.SetStartTime.spec (GF := GF) (hG := hG) := by
  intro t e st
  wp_start as Ht
  iunfold traceutil.ownTrace at Ht
  icases Ht with ⟨%v, %ss, Ht, Hfs, Hss, Hcap, Hsf, %He, #Hlz, %Hspk⟩
  wp_auto
  iapply HΦ
  iunfold traceutil.ownTrace
  iexists _, _
  (try simp only)
  iframe
  (try iframe Hlz)
  ipureintro; exact ⟨He, Hspk⟩

end proof

end EtcdGrove
end Perennial
