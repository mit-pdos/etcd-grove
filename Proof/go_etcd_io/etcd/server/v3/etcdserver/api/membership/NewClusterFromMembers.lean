/-
Proof of `membership.NewClusterFromMembers.spec` (#85, 2026-12-04): `NewCluster` of no option, the
id's store, then the range over the members (the invariant: the members map of the first `i` records,
the others still owned).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterFromMembers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterNone

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.NewClusterFromMembers.wp_proof
    (hNC : membership.NewCluster.specNone (GF := GF) (hG := hG)) :
    membership.NewClusterFromMembers.spec (GF := GF) (hG := hG) := by
  intro lg id membs ls mms opts
  wp_start as ⟨#Hlg, #Hmembs, #Hopts, Hls⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hls
  try wp_auto
  wp_apply hNC lg opts $$ [] as %c ⟨%Hcnn, Hcl⟩
  · iframe #
  try wp_auto
  iunfold membership.clusterOwned at Hcl
  icases Hcl with ⟨%lgc, %rp, %dp, Hclg, #Hlgc, Hlid, Hcid, Hbe, Hmu, Hver, Hmem, Hrf, Hrm, Hdg,
    Hdgv, Hml, Hvc⟩
  try wp_auto
  wp_func_lits
  wp_apply (membership.wp_slice_for_range_ro (V := Loc) _ membs ls DFrac.discard _
    (fun i => iprop((∃ x : Loc, m_ptr ↦ x) ∗ c_ptr ↦ c ∗
      membership.memAt c 1 (membership.locsOfList (ls.take i) (mms.take i))
        (membership.memOfList (mms.take i)) ∗
      [∗list] l; mm ∈ ls.drop i; mms.drop i, membership.memberAt l 1 mm)))
    $$ Hmembs [m c Hmem Hls]
  · simp only [List.take_zero, List.drop_zero]
    isplitl [m]
    · iexists _; iexact m
    iframe c Hls
    rw [show membership.locsOfList ([] : List Loc) ([] : List apply.MemberM) = ∅ from rfl,
      show membership.memOfList ([] : List apply.MemberM) = ∅ from rfl]
    iexact Hmem
  · imodintro
    iintro %i %x %hx ⟨⟨%x0, Hm⟩, Hc, Hmem, Hls⟩ Hmembs
    have hi : i < ls.length := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨mm, hmm⟩ : ∃ mm, mms[i]? = some mm := ⟨mms[i], List.getElem?_eq_getElem (by omega)⟩
    rw [membership.drop_eq_cons_of_getElem? ls i x hx, membership.drop_eq_cons_of_getElem? mms i mm hmm]
    ihave ⟨Hl, Hls⟩ := BigSepL2.bigSepL2_cons.1 $$ Hls
    iunfold membership.memberAt at Hl
    icases Hl with ⟨%Hxnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, #Hcus⟩
    iunfold membership.memAt at Hmem
    icases Hmem with ⟨%mpm, Hmf, Hmap, %Hdom, Hmems⟩
    try wp_auto
    wp_apply (wp_mapInsert (K := w64) (V := Loc) _ mpm _ mm.id x) $$ [Hmap] as Hmap
    · iframe
    try wp_auto
    isplitr
    · ipureintro; rfl
    rw [membership.locsOfList_take_succ ls mms i x mm hx hmm, membership.memOfList_take_succ mms i mm hmm]
    iframe Hmembs Hc Hls
    isplitl [Hm]
    · iexists _; iexact Hm
    iunfold membership.memAt
    iexists mpm
    iframe Hmf Hmap
    isplitr
    · ipureintro; exact membership.memDom_insert _ _ _ _ _ Hdom
    iapply membership.memMembers_insert $$ [Hmems Hid Hpu Hil Hnm Hcu Hpus]
    iframe Hmems
    iunfold membership.memberAt
    isplitr
    · ipureintro; exact Hxnn
    iexists pu, cu
    iframe
    try iexact Hcus
  iintro ⟨⟨%x0, Hm⟩, Hc, Hmem, Hls⟩ Hmembs
  rw [List.take_length, Hlen, List.take_length]
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact Hcnn
  iunfold membership.clusterOwned
  iexists lgc, rp, dp
  iframe
  iframe #

end proof

end EtcdGrove
end Perennial
