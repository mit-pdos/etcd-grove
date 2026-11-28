/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/toApply__notifyApplyCompleted.lean`. Lean-first
(pr-nocrash etcd#22223, 2026-11-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.toApply__notifyApplyCompleted

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem toApply.notifyApplyCompleted.wp_proof :
    toApply.notifyApplyCompleted.spec (GF := GF) (hG := hG) := by
  intro ta R
  wp_start as ⟨Hd, HR⟩
  iunfold taDoneAt at Hd
  icases Hd with ⟨%f, %c, #Hf, #Hc, Hd⟩
  iunfold taDoneOk at Hd
  icases Hd with ⟨%Hfc, %γc, %γt, Hcl⟩
  obtain ⟨Hfnil, Hcn⟩ := Hfc
  subst Hfnil
  wp_auto
  simp only [Hcn, decide_false, Bool.not_false, ↓reduceIte]
  wp_auto
  wp_apply wp_once_close c γc γt R $$ [$Hcl $HR]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
