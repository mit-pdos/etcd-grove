/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/Trace__LogIfLong.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__End
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__LogIfLong
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__LogWithStepThreshold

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

theorem traceutil.Trace.LogIfLong.wp_proof
    (hEnd : traceutil.Trace.End.spec (GF := GF) (hG := hG))
    (hLog : traceutil.Trace.LogWithStepThreshold.spec (GF := GF) (hG := hG)) :
    traceutil.Trace.LogIfLong.spec (GF := GF) (hG := hG) := by
  intro t e d
  wp_start as Ht
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  wp_auto
  -- (etcd-io/etcd#22774) `t.End()`
  ihave ⟨%v0, Ht0, %Hsp0, Hback⟩ := traceutil.ownTrace_split_end t e $$ Ht
  wp_apply hEnd t v0 _ $$ [Ht0] as Ht0
  · iframe Ht0; ipureintro; exact Hsp0
  ihave Ht := Hback $$ Ht0
  iunfold traceutil.ownTrace at Ht
  icases Ht with ⟨%v, %ss, Ht, Hfs, Hss, Hcap, Hsf, %He, #Hlz, %Hspk⟩
  (try wp_auto)
  wp_apply _root_.Perennial.time.wp_Since as %el -
  (try wp_auto)
  ihave %Hssl := ownSlice_len $$ Hss
  wp_if_destruct
  · (try wp_auto)
    have Hnz : ¬ sint.Z (v.steps'.len + W64 1) = 0 := by have := Hssl.2; word
    simp only [Hnz, ↓reduceIte]
    (try wp_auto)
    wp_apply hLog t e _ $$ [Ht Hfs Hss Hcap Hsf] as ⟨%v1, Ht1, %Hs1⟩
    · iframe #
      iunfold traceutil.ownTrace
      iexists _, _
      (try simp only)
      iframe
      (try iframe Hlz)
      ipureintro; exact ⟨He, Hspk⟩
    (try wp_auto)
    iapply HΦ
    iexists v1
    iframe Ht1
    ipureintro; exact Hs1
  · (try wp_auto)
    iapply HΦ
    iexists v
    iframe Ht
    ipureintro; exact Hspk

end proof

end EtcdGrove
end Perennial
