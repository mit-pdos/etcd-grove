/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart). (Strict M1, 2026-11-05: over
mvcc's API, `KV.Compact.contract` and `KV.Range.contract` at the KV's type, from `shapes.law`.)
-/
module
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiCompactChan

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__Compaction
public import Spec.context.TODO
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiLemmas
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3
open mvcc.api (MvccState)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

open go_etcd_io.etcd.server.v3.storage.mvcc
open srvApi mvcc.api

open apply (cmpLoanHalf cmpRight cmpCS cmpShare)

/-- The store chooses one update. Success gets the borrowed half and checks
the revision. An error can read the old revision with the thread's half. -/
private theorem compact_either (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (L : mvcc.Log) (c c0 : Int) (rev : w64) (hr : sint.Z rev < L.length) :
    apply.envAus E Ch ∗ wStQ E.γs E.stq L c ∗ cmpLoanHalf E c ∗ E.Cp (sint.Z rev) ⊢
      (cmpLoanHalf E c0 -∗ ⌜c0 = c⌝ ∗ auCompact E.γ rev (fun σ => iprop(⌜σ = stAt L c⌝ ∗
        wStQ E.γs E.stq L (apply.cmpRevAfter c rev) ∗ crOwn E.γs (apply.cmpRevAfter c rev)))) ∧
      auRead E.γ (fun σ => iprop(⌜σ = stAt L c⌝ ∗ (⌜sint.Z rev ≤ c⌝ -∗ wStQ E.γs E.stq L c ∗ cmpLoanHalf E c))) := by
  iintro ⟨#Henv,Hw,Ht,Hcp⟩
  iunfold apply.envAus at Henv
  icases Henv with ⟨-,#Hread,-,#Hcmp,-⟩
  isplit
  · iintro Hb
    iunfold cmpLoanHalf at Ht Hb
    icombine Hb Ht gives %he
    have hh := he.2
    subst c0
    isplitr; · ipureintro; rfl
    ihave Hcr := (ghostVar_split_half E.γs.cr (1 : Qp).half.half c).2 $$ [$Ht $Hb]
    iunfold crOwn at Hcmp
    iunfold crOwn
    iapply Hcmp $$ %L %c %rev %hr Hw Hcr Hcp
  · iapply Hread $$ %L %c %_ Hw [Ht]
    iintro Hw %_
    iframe Hw Ht

private theorem compact_deposit (E : apply.AEnv GF) (L : mvcc.Log) (c : Int) (rev : w64)
    (σ : MvccState) (Q P Post : IProp GF) :
    (⌜c < sint.Z rev⌝ -∗ Q ∗ cmpLoanHalf E (sint.Z rev) ={⊤}=∗ P ∗ Post) ∗ Q ∗
      ⌜σ = stAt L c⌝ ∗ ⌜σ.crev < sint.Z rev ∧ sint.Z rev ≤ (σ.rev : Int)⌝ ∗
      wStQ E.γs E.stq L (apply.cmpRevAfter c rev) ∗ crOwn E.γs (apply.cmpRevAfter c rev)
    ={⊤}=∗ P ∗ Post ∗ wStQ E.γs E.stq L (sint.Z rev) ∗ cmpLoanHalf E (sint.Z rev) := by
  iintro ⟨Hclose,HQ,%he,%hs,Hw,Hcr⟩
  subst σ
  have hlt : c < sint.Z rev := hs.1
  simp only [apply.cmpRevAfter, ite_eq_left hlt]
  iunfold crOwn at Hcr
  ihave ⟨Ht,Hb⟩ := (ghostVar_split_half E.γs.cr (1 : Qp).half.half (sint.Z rev)).1 $$ Hcr
  iunfold cmpLoanHalf at Hclose
  iunfold cmpLoanHalf
  imod Hclose $$ %hlt [$HQ $Hb] with ⟨HP,HPost⟩
  imodintro; iframe HP HPost Hw Ht

set_option maxHeartbeats 2000000 in
private theorem compact_locked (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (ty : go.GoType) (v : val) (h : mvcc.api.KV.Compact.loan (GF := GF) ty v)
    (trace : Loc) (rev : w64) (B : MvccStorage) (P Pre Q Post : IProp GF)
    (L : mvcc.Log) (c c0 : Int) (hr : sint.Z rev < L.length) (hf : E.f ≠ func.nil) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
     isMvcc (interface.mkOk ty v) E.γ ∗ mvccOpen E.γ ∗ ⌜trace ≠ null⌝ ∗
     ⌜1 ≤ sint.Z rev⌝ ∗ traceutil.ownTrace trace false ∗ mvccBackend E.γ (1 : Qp).half B P ∗ hookIs B E.f ∗
     Pre ∗ mvcc.api.hookRun P E.f Pre iprop(Q ∗ cmpLoanHalf E c0) (storageBL B) ∗
     (⌜c0 < sint.Z rev⌝ -∗ Q ∗ cmpLoanHalf E (sint.Z rev) ={⊤}=∗ P ∗ Post) ∗
     apply.envAus E Ch ∗ wStQ E.γs E.stq L c ∗ cmpLoanHalf E c ∗ E.Cp (sint.Z rev) }}
   (App (App (Val #(methods ty go!"Compact" v)) (Val #trace)) (Val #rev))
  {{ (ch : GoChan) (err : GoInterface), RET (PairV #ch #err);
     mvccOpen E.γ ∗ traceutil.ownTrace trace false ∗ mvccBackend E.γ (1 : Qp).half B P ∗
     wStQ E.γs E.stq L (apply.cmpRevAfter c rev) ∗ cmpLoanHalf E (apply.cmpRevAfter c rev) ∗
     ((⌜err = GoInterface.nil ∧ c < sint.Z rev⌝ ∗ Post ∗ compactChanOk ch) ∨
      (⌜sint.Z rev ≤ c⌝ ∗ globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ err ∗ Pre ∗ compactChanOk ch)) }} := by
  iintro %Φ ⟨Hpkg,Hmv,Hopen,Htr,%hpos,Htrc,HB,Hhk,HPre,Hrun,Hupd,Henv,Hw,Ht,Hcp⟩ HΦ
  ihave HAU := compact_either E Ch L c c0 rev hr $$ [$Henv $Hw $Ht $Hcp]
  iapply (h E.γ trace false rev (1 : Qp).half B P E.f Pre iprop(Q ∗ cmpLoanHalf E c0)
    iprop(Post ∗ wStQ E.γs E.stq L (sint.Z rev) ∗ cmpLoanHalf E (sint.Z rev)) iprop(True) iprop(True) iprop(Q ∗ ⌜c0 = c⌝)
    (fun σ => iprop(⌜σ = stAt L c⌝ ∗ wStQ E.γs E.stq L (apply.cmpRevAfter c rev) ∗ crOwn E.γs (apply.cmpRevAfter c rev)))
    (fun σ => iprop(⌜σ = stAt L c⌝ ∗ (⌜sint.Z rev ≤ c⌝ -∗ wStQ E.γs E.stq L c ∗ cmpLoanHalf E c))) hf)
    $$ [Hpkg Hmv Hopen Htr Htrc HB Hhk HPre Hrun Hupd HAU] [-]
  · ihave Hreq : storageReq B P iprop(True) iprop(True) $$ []
    · iapply storageReq_true
    iframe Hpkg Hmv Hopen Htr Htrc HB Hhk HPre Hrun Hreq
    isplitr; · ipureintro; exact hpos
    isplitl [Hupd]
    · iintro %σ %hs ⟨⟨HQ, %hc⟩, %he, Hw, Hcr⟩
      subst c0
      imod compact_deposit E L c rev σ Q P Post $$ [Hupd HQ Hw Hcr] with ⟨HP,HPost,Hw,Ht⟩
      · iframe Hupd HQ Hw Hcr; ipureintro; exact ⟨he,hs⟩
      imodintro; iframe HP HPost Hw Ht
      isplitr; · ipureintro; exact he
      iintro %hle
      have hlt : c < sint.Z rev := by subst σ; exact hs.1
      exfalso; omega
    iunfold auRead at HAU
    iunfold auCompact at HAU
    isplit
    · icases HAU with ⟨Hok, -⟩
      iintro ⟨HQ,Hb⟩
      icases Hok $$ Hb with ⟨%he, Hau⟩
      iframe HQ Hau; ipureintro; exact he
    icases HAU with ⟨-, He⟩; iexact He
  inext
  iintro %ch %err ⟨Hopen,Htrc,HB,%σ,⟨%he,Hback⟩,Hout⟩
  subst σ
  iapply HΦ
  iframe Hopen Htrc HB
  icases Hout with (⟨%hs,⟨HPost,Hw,Ht⟩,-,Hch⟩ | ⟨%hle,Herr,HPre,-,Hch⟩ | ⟨%hft,-⟩)
  · have hlt : c < sint.Z rev := hs.2.1
    simp only [apply.cmpRevAfter, ite_eq_left hlt]
    iframe Hw Ht
    ileft; iframe HPost Hch; ipureintro; exact ⟨hs.1,hlt⟩
  · change sint.Z rev ≤ c at hle
    icases Hback $$ %hle with ⟨Hw,Ht⟩
    simp only [apply.cmpRevAfter, ite_eq_right (Int.not_lt.mpr hle)]
    iframe Hw Ht
    iright; iframe Herr HPre Hch; ipureintro; exact hle
  · have hfut := hft.1
    simp only [stAt, MvccState.rev] at hfut
    exfalso; omega
private theorem compact_call (loan : Bool)
    (hloan : mvcc.api.compactLoan.law (GF := GF)) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (ty : go.GoType) (v : val) (ho : mvcc.api.KV.Compact.contract (GF := GF) ty v)
    (trace : Loc) (rev : w64) (B : MvccStorage) (P Pre Q Post : IProp GF)
    (L : mvcc.Log) (c : Int) (hr : sint.Z rev < L.length) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
     □ isMvcc (interface.mkOk ty v) E.γ ∗ mvccOpen E.γ ∗ ⌜trace ≠ null⌝ ∗
     ⌜1 ≤ sint.Z rev⌝ ∗ traceutil.ownTrace trace false ∗ mvccBackend E.γ (1 : Qp).half B P ∗ hookIs B E.f ∗
     cmpCS loan E P Pre Q Post (storageBL B) rev ∗
     apply.envAus E Ch ∗ wStQ E.γs E.stq L c ∗ cmpRight loan E c ∗ E.Cp (sint.Z rev) }}
   (App (App (Val #(methods ty go!"Compact" v)) (Val #trace)) (Val #rev))
  {{ (ch : GoChan) (err : GoInterface), RET (PairV #ch #err);
     mvccOpen E.γ ∗ traceutil.ownTrace trace false ∗ mvccBackend E.γ (1 : Qp).half B P ∗
     wStQ E.γs E.stq L (apply.cmpRevAfter c rev) ∗ cmpRight loan E (apply.cmpRevAfter c rev) ∗
     ((⌜err = GoInterface.nil ∧ c < sint.Z rev⌝ ∗ Post ∗ compactChanOk ch) ∨
      (⌜sint.Z rev ≤ c⌝ ∗ globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ err ∗ Pre ∗ compactChanOk ch)) }} := by
  unfold cmpCS cmpRight cmpShare
  cases loan
  · simp only [↓reduceIte]
    iintro %Φ ⟨Hpkg,#Hmv,Hopen,Htr,%hpos,Htrc,HB,Hhk,Hcs,#Henv,Hw,Ht,Hcp⟩ HΦ
    iunfold apply.envAus at Henv
    icases Henv with ⟨-,-,-,#Hcmp,-⟩
    iunfold csContractA at Hcs
    icases Hcs with ⟨Hpre,Hhr,Hfin⟩
    ihave Hcr : crOwn E.γs c $$ [Ht]
    · iunfold crOwn; iexact Ht
    ihave Hau := Hcmp $$ %L %c %rev %hr Hw Hcr Hcp
    iunfold auCompact at Hau
    iapply (ho E.γ trace false rev (1 : Qp).half B P E.f Pre Q Post iprop(True) iprop(True) _)
      $$ [Hpkg Hopen Htr Htrc HB Hhk Hpre Hhr Hfin Hau] [-]
    · ihave Hreq : storageReq B P iprop(True) iprop(True) $$ []
      · iapply storageReq_true
      iframe Hpkg Hmv Hopen Htr Htrc HB Hhk Hpre Hhr Hfin Hau Hreq
      ipureintro; exact hpos
    inext
    iintro %ch %err ⟨Hopen,Htrc,HB,%σ,⟨%he,Hw,Hcr⟩,Hout⟩
    subst σ
    iunfold crOwn at Hcr
    iapply HΦ
    iframe Hopen Htrc HB Hw Hcr
    icases Hout with (⟨%hs,HPost,-,Hch⟩ | ⟨%hle,Herr,HPre,-,Hch⟩ | ⟨%hft,-⟩)
    · ileft; iframe HPost Hch; ipureintro; exact ⟨hs.1,hs.2.1⟩
    · iright; iframe Herr HPre Hch; ipureintro; exact hle
    · have hfut := hft.1
      simp only [stAt, MvccState.rev] at hfut
      exfalso; omega
  · simp only [Bool.true_eq_false, ↓reduceIte]
    iintro %Φ ⟨Hpkg,#Hmv,Hopen,Htr,Hpos,Htrc,HB,Hhk,⟨Hpre,%hf,%c0,Hhr,Hfin⟩,Henv,Hw,Ht,Hcp⟩ HΦ
    ihave %h := hloan ty v E.γ $$ Hmv
    iapply (compact_locked E Ch ty v h trace rev B P Pre Q Post L c c0 hr hf)
      $$ [Hpkg Hopen Htr Hpos Htrc HB Hhk Hpre Hhr Hfin Henv Hw Ht Hcp] [-]
    · iframe Hpkg Hmv Hopen Htr Hpos Htrc HB Hhk Hpre Hhr Hfin Henv Hw Hcp
      iunfold cmpLoanHalf; iexact Ht
    inext
    iintro %ch %err H
    iapply HΦ
    iunfold cmpLoanHalf at H
    iexact H

/-- A range's result that is not `nil` is owned (whichever outcome; `CountOnly` false). -/
private theorem rangeOutcomeC_res (r : Loc) (err : GoInterface) (log : mvcc.Log) (rev : w64) (c : Int)
    (en : Bool) (k e : GoString) (ro : go_etcd_io.etcd.server.v3.storage.mvcc.RangeOptions)
    (hro : ro.CountOnly' = false) (hr : r ≠ null) :
    mvcc.rangeOutcomeC (GF := GF) r err log rev c en k e ro ⊢
      ∃ v : go_etcd_io.etcd.server.v3.storage.mvcc.RangeResult, r ↦ v := by
  unfold mvcc.rangeOutcomeC mvcc.rangeOutcome
  simp only [hro, Bool.false_eq_true, ↓reduceIte]
  iintro (⟨-, -, H⟩ | ⟨-, (⟨-, -, H⟩ | ⟨-, -, %Hn, -⟩ | ⟨-, -, %kvs, H, -⟩)⟩)
  · iexists _; iexact H
  · iexists _; iexact H
  · exact absurd Hn hr
  · iexists _; iexact H

theorem apply.applierV3backend.Compaction.wp_proof (loan : Bool)
    (hTODO : context.TODO.spec (GF := GF) (hG := hG))
    (hEnsure : traceutil.EnsureTrace.spec (GF := GF) (hG := hG))
    (hloan : mvcc.api.compactLoan.law (GF := GF))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG)) :
    apply.applierV3backend.Compaction.specAt (GF := GF) (hG := hG) loan := by
  intro E Ch p cr rev log crev Pre Q Post info
  wp_start as ⟨#Hb, #Hcr, %Hadm, HCp, Htt, Hpre, Hc⟩
  iunfold apply.applyTok at Htt
  icases Htt with Hmr
  iunfold apply.backendIs at Hb
  icases Hb with ⟨%opts, #Hopts, #Hok⟩
  ihave #Hok' := Hok
  iunfold apply.backendOptsOk at Hok'
  icases Hok' with ⟨#Hlg, #Hkv, %HkvE, #Haus, -⟩
  iunfold apply.mPreCmp at Hpre
  icases Hpre with ⟨⟨%cr0, Hw⟩, Hll, Hrd, -, %B, Hbk, Htk, #Hhk, Htie, Hcs⟩
  iunfold apply.cmpOwnAt at Hc
  icases Hc with ⟨Hopen, Hcro⟩
  icases apply.cmpRight_agree loan E log cr0 crev $$ [$Hw $Hcro] with ⟨%Hcc, Hw, Hcro⟩
  subst cr0
  ihave #Henv := Haus
  iunfold apply.envAus at Haus
  icases Haus with ⟨-, #HauR, -, -, -⟩
  iunfold apply.compactionIs at Hcr
  icases Hcr with ⟨%Hcrn, #Hrev⟩
  iStructNamed Hopts
  wp_auto
  ihave ⟨Hresp0, %Hrespn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  wp_apply hTODO
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨Hfl, Hflc⟩
  wp_auto
  ihave #Htu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  ihave #HlgN := zapLoggerOk_orNil _ $$ Hlg
  wp_apply hEnsure todoCtxVal mvcc.neverCd none false opts.Logger' _ _ $$ [Hfl Hflc $HlgN]
    as %ctx2 %trc ⟨⟨%Htrcnn, -⟩, Htrc, #Hct2, -, %vs2, #Hctx2tW, -⟩
  · isplitr
    · iapply traceutil.ctxTraceIs_todo
    isplitr
    · unfold traceutil.ownTraceOpt; itrivial
    iunfold traceutil.ownFields
    iexists _
    iframe Hfl Hflc
    ipureintro
    exact traceutil.fieldsWf_cons_int _ _ _ (.int64 _) _ traceutil.fieldsWf_nil
  ihave #Hctx0 : mvcc.txnCtx todoCtxVal mvcc.neverCd $$ []
  · iapply mvcc.txnCtx_todo
  ihave #Hctx2t := Hctx2tW $$ Hctx0
  -- `a.kv.Compact(trace, rev)`: `KV.Compact.contract` at the KV's type, by the builder's update
  iunfold apply.isApplyKV at Hkv
  icases Hkv with #Hkv
  icases txn.isMvcc_shape hsh opts.KV' E.γ $$ Hkv with ⟨%Hsh, -⟩
  obtain ⟨kty, kvv, Hkveq, -, -, -, -, hRangeC, -, -, hCompactC, -⟩ := Hsh
  have hRangeC := mvcc.api.KV.Range.contract_ctx _ _ hRangeC
  ihave #Hmi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave Hinit : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hmi
  icases Hinit with ⟨-, ⟨%ec, #HeC⟩, -⟩
  ihave Hkv' : □ mvcc.api.isMvcc (interface.mkOk kty kvv) E.γ $$ []
  · rw [← Hkveq]; imodintro; iexact Hkv
  icases Hkv' with #Hkv'
  rw [Hkveq]
  simp only [interface.mkOk]
  isimp only [show apply.bkRd B = mvcc.api.storageBL (mvcc.api.etcdStorage B) from (mvcc.api.storageBL_etcd B).symm] at Hcs
  wp_apply (compact_call loan hloan E Ch kty kvv hCompactC trc rev B (E.Pk B) Pre Q Post log crev Hadm.2)
    $$ [$Hopen $Htrc $Hbk $Hcs $Hw $Hcro $HCp]
    as %ch %err ⟨Hopen, Htrc, Hbk, Hw, Hcro, Hout⟩
  · iframe #
    ipureintro; exact ⟨Htrcnn,Hadm.1⟩
  icases Hout with (⟨⟨%Herr, %Hlt⟩, HPost, Hch⟩ | ⟨%Hle, #Herr, HPre, -⟩)
  · -- compacted: `KV.Range(ctx, "compaction", nil, {})` for the header
    subst Herr
    wp_auto
    -- the context `EnsureTrace` returned is never done (`TODO`'s, with the trace)
    ihave #Hnd : mvcc.neverDone
        ({ Values := vs2, Deadline := none, Done_gn := ⟨0, 0⟩, PDone := iprop(False) } :
          context.ContextDesc (IProp GF)) $$ []
    · unfold mvcc.neverDone; imodintro; iintro H; iexact H
    ihave #Hnd' : iprop(if true = true then mvcc.neverDone
        ({ Values := vs2, Deadline := none, Done_gn := ⟨0, 0⟩, PDone := iprop(False) } :
          context.ContextDesc (IProp GF)) else iprop(True)) $$ []
    · simp only [↓reduceIte]; iexact Hnd
    ihave ⟨%td, %Htd, #Hrc⟩ := mvcc.txnCtx_rangeCtx true ctx2 _ $$ Hctx2t Hnd'
    have htd : td = true := Htd rfl
    subst htd
    have hra : apply.cmpRevAfter crev rev = sint.Z rev := by
      unfold apply.cmpRevAfter; simp [Hlt]
    ihave HauR' := HauR $$ %log %(apply.cmpRevAfter crev rev)
      %(srvApi.wStQ E.γs E.stq log (apply.cmpRevAfter crev rev)) Hw []
    · iintro Hw; iexact Hw
    iunfold srvApi.auRead at HauR'
    wp_apply wp_string_to_bytes as %ksl ⟨Hks, -⟩
    imod ownSlice_persist _ _ _ $$ Hks with #Hks
    ihave #Hes : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    wp_apply (hRangeC E.γ ctx2 _ true ksl slice.nil _ []
        (zero_val go_etcd_io.etcd.server.v3.storage.mvcc.RangeOptions) _)
      $$ [$Hkv' $Hmr $HauR']
      as %rr %rerr ⟨Hmr, %Hrrn, %σr, ⟨-, Hw⟩, Hrout, -⟩
    · iframe #
    ihave ⟨%rv0, Hrr⟩ := rangeOutcomeC_res rr rerr σr.log _ σr.crev _ _ _ _ rfl (Hrrn rfl) $$ Hrout
    iapply wp_fupd
    wp_auto
    -- both literals' hidden cells into protobuf's invariant (#81 R-W D7, F1)
    ihave %Hhdrn := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamedPrefix Hresp0 "R"
    iStructNamedPrefix «$r0» "H"
    ihave Hu1 : (slice.nil ↦* ([] : List w8)) $$ []
    · iapply ownSlice_nil
    ihave Hu2 : (slice.nil ↦* ([] : List w8)) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.CompactionResponse _ _ _ _ [] _ (ufWire_nil _)
      $$ [Rstate RsizeCache RunknownFields Hu1] with #Hpb1
    · iframe
    imod pbMsg_alloc etcdserverpb.ResponseHeader _ _ _ _ [] _ (ufWire_nil _)
      $$ [Hstate HsizeCache HunknownFields Hu2] with #Hpb2
    · iframe
    ipersist RHeader
    imodintro
    iapply HΦ
    iunfold apply.applyTok
    iframe Hmr
    isplitl [Hw Htie Hbk Htk Hll Hrd]
    · iapply (apply.kvOwn_of_split E log B (apply.cmpRevAfter crev rev))
      iframe Hw Htie
      iunfold apply.kvRest; iframe Hbk Htk Hll Hrd Hhk
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hopen Hcro]
    · iunfold apply.cmpOwnAt; iframe
    isplitl [HClusterId HMemberId HRaftTerm HLeaderId HRevision Htrc]
    · simp only [apply.cmpAnswerIs, apply.chainCompacts, ↓reduceIte]
      ileft
      isplitr
      · ipureintro; simp [Hlt]
      isplitr [Htrc]
      · iunfold apply.cmpRespOk
        isplitr
        · ipureintro; exact Hrespn
        iexists _
        iframe RHeader Hpb1 Hpb2
        isplitr
        · ipureintro; exact Hhdrn
        isplitl [HClusterId HMemberId HRaftTerm HLeaderId]
        · iunfold apply.hdrFields
          iexists _, _, _, _
          iframe
        iexists _; iexact HRevision
      · iunfold apply.traceRes; iright; iexists false; iexact Htrc
    · iunfold apply.cmpChan; iintro -; iexact Hch
  · -- `ErrCompacted`: no response, no trace
    icombine HeC Herr gives %Hee
    subst Hee
    wp_auto
    have hra : apply.cmpRevAfter crev rev = crev := by
      unfold apply.cmpRevAfter; split <;> omega
    iapply HΦ
    iunfold apply.applyTok
    iframe Hmr
    isplitl [Hw Htie Hbk Htk Hll Hrd]
    · iapply (apply.kvOwn_of_split E log B (apply.cmpRevAfter crev rev))
      iframe Hw Htie
      iunfold apply.kvRest; iframe Hbk Htk Hll Hrd Hhk
    isplitl [HPre]
    · iright; iframe HPre; ipureintro; exact hra
    isplitl [Hopen Hcro]
    · iunfold apply.cmpOwnAt; iframe
    isplitr
    · simp only [apply.cmpAnswerIs, apply.chainCompacts, ↓reduceIte]
      iright
      isplitr
      · ipureintro; refine ⟨Hle, ?_, ?_, ?_⟩ <;> simp
      iunfold txn.errVarIs; iexists ec; iframe HeC; ipureintro; rfl
    · iunfold apply.cmpChan; iintro %Hlt; exact absurd Hlt (by omega)

end proof

end EtcdGrove
end Perennial
