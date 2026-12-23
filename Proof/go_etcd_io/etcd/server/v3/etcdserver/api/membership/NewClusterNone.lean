/-
Proof of `membership.NewCluster.specNone` (#85, 2026-12-04): the options, the struct
literal (two fresh maps, a fresh `DowngradeInfo`), split field by field.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterNone
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.newClusterOptsNone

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Keep the actual logger for callers that pass it to later cluster operations. -/
theorem membership.NewCluster.wp_proofNoneFields
    (hOpts : membership.newClusterOpts.specNone (GF := GF) (hG := hG)) (lg : Loc) (opts : GoSlice) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      zapLoggerOk lg ∗ opts ↦*□ ([] : List GoFunc) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewCluster)) (Val #lg)) (Val #opts))
  {{ (c : Loc), RET #c; ⌜c ≠ null⌝ ∗ ∃ rp dp : Loc,
    membership.rcLgAddr c ↦ lg ∗
    membership.rcLocalIDAddr c ↦ (W64 0 : w64) ∗
    membership.rcCidAddr c ↦ (W64 0 : w64) ∗
    membership.rcBeAddr c ↦ (GoInterface.nil : GoInterface) ∗
    membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"version" c ↦
      (null : Loc) ∗
    membership.memAt c 1 ∅ ∅ ∗
    membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ (∅ : GMap w64 Bool) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"downgradeInfo" c ↦
      dp ∗
    dp ↦ (go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk [] false) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"maxLearners" c ↦
      (W64 0 : w64) ∗
    membership.rcVersionChangedAddr c ↦ (null : Loc) }} := by
  wp_start as ⟨#Hlg, #Hopts⟩
  ihave %Hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  try wp_auto
  simp only [Hlgnn, decide_false]
  try wp_auto
  wp_apply hOpts opts $$ [] as %co Hml
  · iframe #
  try wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := Loc)) as %mp Hmp
  wp_apply (wp_map_make1 (K := w64) (V := Bool)) as %rp Hrp
  try wp_auto
  irename «$r0» => Hc
  generalize «$r0_ptr» = c at *
  ihave %Hcnn := typedPointsto_not_null $$ Hc
  iStructNamed Hc
  iapply HΦ
  isplitr
  · ipureintro; exact Hcnn
  unfold membership.memAt membership.memDom
  iexists rp, _
  iframe
  isplitr
  · ipureintro; exact ⟨fun _ => rfl, by simp only [GMap.map_size_empty]⟩
  iapply BigSepM.bigSepM_empty.2; itrivial

theorem membership.NewCluster.wp_proofNone
    (hOpts : membership.newClusterOpts.specNone (GF := GF) (hG := hG)) :
    membership.NewCluster.specNone (GF := GF) (hG := hG) := by
  intro lg opts
  iintro %Φ ⟨#Hpkg, #Hlg, Hopts⟩ HΦ
  wp_apply membership.NewCluster.wp_proofNoneFields hOpts lg opts $$ [$Hpkg $Hlg $Hopts]
    as %c ⟨%hn, %rp, %dp, Hclg, Hfields⟩
  iapply HΦ
  isplitr
  · ipureintro; exact hn
  iunfold membership.clusterOwned
  iexists lg, rp, dp
  iframe Hclg Hlg Hfields

end proof

end EtcdGrove
end Perennial
