/-
Lean-first (no Rocq counterpart).

The proof of `callRange`: `cli.Get` is `(*kv).Get` through the client's `KV` field (`ptr_Get_unfold`), by
`kv.Get.spec` at `rangeOpts(end, o)`'s options (with their resource `R`); then the output: on success the
reply's header revision, key-values (`kvsFrom`), count and `More`, which pass `outEqual` against the
model's (`range_out`); on an error an unknown outcome.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsFrom
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpTree
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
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

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

set_option maxHeartbeats 800000 in
theorem callRange.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_rangeOpts : rangeOpts.spec (GF := GF) (hG := hG))
    (wp_Get : kv.Get.spec (GF := GF) (hG := hG))
    (wp_kvsFrom : kvsFrom.spec (GF := GF) (hG := hG)) :
    callRange.spec (GF := GF) (hG := hG) := by
  intro cl api γ key e o Q hAs hk ho hsz
  wp_start as ⟨Hlt, #Hkc, #Hsn, #Hau⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold kvCli at Hkc
  icases Hkc with ⟨#Hkvf, #Hkv⟩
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
  wp_apply (wp_Get api γ false cctx ccd key sl (rangeOptsM e o) R Q) $$ [Hlt HR Hopts]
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
      exact ⟨rangeOptsM_ok e o, getModel_t key e o⟩
    isplitl []
    · imodintro
      icases Hau with (%HQ | Hau)
      · ileft; ipureintro; exact HQ
      · iright
        isplitl []
        · ipureintro; exact (rangeW_ok key e o hk ho).serializable
        · iexact Hau
    ipureintro; exact hsz
  (try wp_auto)
  wp_apply Hccancel
  icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hσ⟩ | ⟨%Herr, -⟩)
  · subst Herr
    obtain ⟨-, hok, hc, hrev, -, -⟩ := Hσ
    rw [rangeW_reads σ key e o] at hok hc
    iunfold rangeRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %ksl, %ps, #Hh, #Hhf, #Hk, #Hsl, #Hkvs, #Hmore, #Hcount⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    wp_apply (wp_kvsFrom ksl ps m.kvs) as %out #Hout
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    iexists σ, { zOut with rev := m.hdr.revision, kvs := m.kvs.map kvOfE, count := m.count, more := m.more }
    isplitl [HQ]
    · simp only [getModel_ser, Bool.false_eq_true, ite_false]
      iexact HQ
    isplitl
    · iapply outOwn_mk _ _ [] ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · simp only [zOut]; iapply BigSepL2.bigSepL2_nil.2; iempintro
      · iexact Hout
    ipureintro
    intro hg
    exact range_out σ key e o hk ho (goodSt_len σ hg) m hok hc hrev
  · cases err with
    | nil => exact absurd rfl Herr.1
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      ileft
      iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
