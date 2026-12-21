/- Lean-first (no Rocq counterpart).

The proof of `callRange` through the namespace wrapper (`callRange_ns.spec`, etcd-grove#100): `cli.Get` is the
client's `KV` field's `Get`, the ordering view's (`kvOrdGet`, #101 item 8: the caller's checked update `getUpdO`;
the violation function's arm is `False`) at `rangeOpts(end, o)`'s options; on success the reply,
its keys stripped (owned `Key` fields, persisted: `rangeRespMsgK_persist`), passes `outEqual` against the
model's at the view of the state it was answered at (`range_ns_out`); on an error an unknown outcome.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallsNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsRefine
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsFrom
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewLaws
public import Proof.go_etcd_io.etcd.client.v3.ordering.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenWire
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpTree
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.client.v3.KVMembers
public import Perennial.Proof.context.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode client
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork go_etcd_io.etcd.server.v3.etcdserver
open EtcdGrove.etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem sortValid_rangeOpts (key e : GoString) (o : ROpt) (ho : optOkG o) :
    sortValid (opGetModel key (rangeOptsM e o)) = true := by
  obtain ⟨T, O, L, K⟩ := o
  obtain ⟨hT0, hT1, hO0, hO1, -⟩ := ho
  simp only at hT0 hT1 hO0 hO1
  unfold rangeOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;>
    rcases small5 T hT0 hT1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases small3 O hO0 hO1 with rfl | rfl | rfl <;>
    by_cases hl : 0 < sint.Z L <;> cases K <;>
    simp [hl, opFold, op_simps, withKeysOnlyM, withSortM, sortValid, sortOrderWire, sortTargetWire,
      zs0, zs1, zs2, zs3, zs4, zt0, zt1, zt2, zt3, zt4, zn0, zn1, zn2, zn3, zn4, zm0, zm2, zm3, zm4]

set_option maxHeartbeats 800000 in
theorem callRange_ns.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_rangeOpts : rangeOpts.spec (GF := GF) (hG := hG))
    (wp_kvsFrom : kvsFrom.spec (GF := GF) (hG := hG)) :
    callRange_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ Rf key e o Q hAs hk ho hsz
  wp_start as ⟨Hlt, #Hkc, #Hsn, #Hau⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold kvCliNs at Hkc
  icases Hkc with ⟨%v, #Hkvf, #Hview⟩
  iunfold kvOrdAt at Hview
  icases Hview with ⟨-, -, -, #HGet, -⟩
  iunfold kvOrdGet at HGet
  wp_auto
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %cctx %ccd %ccancel ⟨#Hccancel, #Hcctx, #Hcce, -⟩
  (try wp_auto)
  wp_apply wp_rangeOpts e o as %sl ⟨%R, HR, Hopts⟩
  · iframe #
  (try wp_auto)
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply HGet $$ %cctx %ccd %key %sl %(rangeOptsM e o) %R %Q [Hlt HR Hopts]
    as %resp %err ⟨Hlt, -, Hout⟩
  · iframe Hlt
    iframe #
    iframe HR
    iframe Hopts
    isplitl []
    · unfold sortNamesIf
      cases (opGetModel key (rangeOptsM e o)).base.sortSet
      · simp only [Bool.false_eq_true, ite_false]; ipureintro; trivial
      · simp only [ite_true]; iexact Hsn
    isplitl []
    · ipureintro
      refine ⟨rangeOptsM_ok e o, getModel_t key e o, by rw [(getModel_size key e o hk).1]; exact hk,
        sortValid_rangeOpts key e o ho, hsz, ?_⟩
      rw [rangeWireOf_pfx]
      exact (rangeW_ok key e o hk ho).serializable
    · iunfold getUpdO at Hau
      iexact Hau
  icases Hout with (Hout | ⟨-, #Hf⟩)
  rotate_left
  · iexfalso; iexact Hf
  (try wp_auto)
  wp_apply Hccancel
  iunfold getOutV at Hout
  iunfold rangeStOk at Hout
  icases Hout with (⟨%Herr, %m, Hm, %σ, HQ, %Hσ⟩ | ⟨%Herr, -⟩)
  · subst Herr
    obtain ⟨-, hok, hc, hrev, -, -⟩ := Hσ
    rw [rangeWireOf_pfx] at hok hc
    have hrd : (σ.at (σ.readRev ((rangeWireOf (opGetModel key (rangeOptsM e o))).pfx nsPfx).base.rev)).kvs = σ.kvs :=
      rangeW_reads σ key e o
    rw [hrd, ← rangeWireOf_pfx] at hok hc
    ihave Hm := rangeRespMsgK_persist resp (m.unpfx nsPfx.length) $$ Hm
    imod Hm
    iunfold rangeRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %ksl, %ps, #Hh, #Hhf, #Hk, #Hsl, #Hkvs, #Hmore, #Hcount⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    wp_apply (wp_kvsFrom ksl ps (m.unpfx nsPfx.length).kvs) as %out #Hout
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    iexists σ, rangeOutNs m
    isplitl [HQ]
    · have hs : (rangeWireOf (opGetModel key (rangeOptsM e o))).base.serializable = false :=
        (rangeW_ok key e o hk ho).serializable
      have hs2 : (rangeWireOf ((opGetModel key (rangeOptsM e o)).pfx nsPfx)).base.serializable = false := by
        rw [rangeWireOf_pfx]; exact hs
      simp only [hs2, Bool.false_eq_true, ite_false]
      iexact HQ
    simp only [rangeOutNs]
    isplitl
    · iapply outOwn_mk _ _ [] ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · simp only [zOut]; iapply BigSepL2.bigSepL2_nil.2; iempintro
      · iexact Hout
    ipureintro
    refine ⟨⟨rfl, rfl⟩, fun hns hg => ?_⟩
    exact range_ns_out σ key e o hk ho hns (goodSt_len _ hg) m hok hc hrev
  · cases err with
    | nil => exact absurd rfl Herr.1
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      ileft
      ipureintro; rfl

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
