/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRaftRestart.lean` (bootstrap restart S4-B,
2026-12-02): the switch's third case (`bwal.haveWAL`), then `bootstrapRaftFromWAL.spec`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRaftRestart
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRaftFromWAL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrapRaft.wp_proofRestart
    (hFW : bootstrapRaftFromWAL.spec (GF := GF) (hG := hG)) :
    bootstrapRaft.specRestart (GF := GF) (hG := hG) := by
  intro cfg c w dq bw dqm mt σ cs sdq edq Hhw
  wp_start as ⟨#Hpre, #Hσ, #Hzlg, Hw, Hm, Hsn, Hhs, Hes⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
  iStructNamedPrefix Hw "W"
  wp_auto
  rw [Hhw]
  try wp_auto
  ihave Hw : (w ↦{dq} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hwnn
    simp only [TypedPointsto.typedPointstoDef, Hhw]
    iframe
  wp_apply (hFW cfg w dq bw dqm mt σ cs sdq edq) $$ [Hw Hm Hsn Hhs Hes]
    as %r ⟨%bv, Hr, Hb, Hw, Hm, Hsn, Hes⟩
  · iframe Hw Hm Hsn Hhs Hes; iframe #
  try wp_auto
  iapply HΦ
  iexists bv
  iframe

end proof

end EtcdGrove
end Perennial
