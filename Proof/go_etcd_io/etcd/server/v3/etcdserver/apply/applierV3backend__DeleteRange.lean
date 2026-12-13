/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart). (Strict M1, 2026-11-05: over
txn's restated `DeleteRange.spec`, its updates built by the server's builders, `envAus`, as
`Put`'s.)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__DeleteRange
public import Spec.context.TODO
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.DeleteRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiLemmas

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

theorem apply.applierV3backend.DeleteRange.wp_proof
    (hTODO : context.TODO.spec (GF := GF) (hG := hG))
    (hDel : txn.DeleteRange.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.DeleteRange.spec (GF := GF) (hG := hG) := by
  intro E Ch p r rq o log F Pre Q Post info
  wp_start as ⟨#Hb, Hpre, #HF, Htt⟩
  iunfold apply.applyTok at Htt
  icases Htt with Hmr
  iunfold apply.deletePre at Hpre
  icases Hpre with ⟨%Hrq, #Hcp, #Hr, Hpre, %Tw, %Hwt⟩
  iunfold apply.mPreK at Hpre
  icases Hpre with ⟨⟨%c, Hw⟩, Hlive, Hard, Hres, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  iunfold apply.leasesLive at Hlive
  icases Hlive with ⟨%L, #Hknown, Hu, HltL, HWt⟩
  iunfold EtcdGrove.lease.lessorUserW at Hu
  icases Hu with ⟨Hown, Hrdo, Hrvk⟩
  ihave #Hb' := Hb
  iunfold apply.backendIs at Hb'
  icases Hb' with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨#Hlg, #Hkv, -, #Haus, #Hle, -⟩
  iunfold apply.isApplyLessor at Hle
  icases Hle with ⟨#Hle, -⟩
  iunfold txn.isTxnLessor at Hle
  icases Hle with ⟨-, %li, -, -, #Hwit⟩
  iunfold apply.envAus at Haus
  icases Haus with ⟨#HauB, -, #HauE, -, #Hfacts, #Hfloor⟩
  iunfold apply.isApplyKV at Hkv
  icases Hkv with #Hkv
  obtain ⟨hdel, hk, hlen⟩ := Hrq
  -- the writer's facts: its floor, its log's witness and reachability
  imod Hfloor $$ %log %c %F Hw HF with ⟨Hw, %HFl⟩
  imod Hfacts $$ %log %c Hw with ⟨Hw, -, #Hnx0, -, %Hreach⟩
  have h2 : 2 ≤ log.length := txn.reach_len (srvApi.stAt log c) Hreach.1
  have hstep : apply.backendStep rq log
      (.applied (mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) o)) false) := by
    unfold apply.backendStep; rw [hk]; exact ⟨o, hdel, rfl⟩
  -- ((S)) the hook for txn's `csA`; the closing wand runs on the commit's result, with `Post` in `R`; (d6 round (B) B1)
  -- the KV writer's close: the channel's input to the end builder, its output and the outcome (α) back
  iunfold apply.csContractK at Hcs
  icases Hcs with ⟨HPre, Htr, Hupd⟩
  -- the delete's updates (either outcome of its range read)
  ihave Hau : txn.delAUW E.γ E.win true o (mvcc.leaseItemsOf (mvcc.stateAfter log)) (E.Pk B) Q
      (fun σ ok => iprop((⌜σ = srvApi.stAt log c⌝ ∗
        srvApi.wStQ E.γs E.stq (mvcc.commitLog log (txn.delPend o σ ok)) c ∗ E.Wt E.win) ∗ Post))
      $$ [Hw HWt Hupd]
  · unfold txn.delAUW
    iapply (apply.beginAU_of_auBegin E.γ (srvApi.stAt log c))
    iapply HauB $$ %log %c %_ Hw
    iintro Hw
    isplitr
    · ipureintro; rfl
    iintro %ok %Hok #Hwit HQ
    ihave #Hwit' : Perennial.EtcdGrove.lease.winWit (mvcc.api.mvccLeases E.γ) E.win (mvcc.leaseItemsOf (mvcc.stateAfter
        (mvcc.commitLog log (txn.delPend o (srvApi.stAt log c) ok)))) $$ [Hwit]
    · rw [← txn.pendItems_commitLog]; simp only [srvApi.stAt] at *; iexact Hwit
    iapply apply.commitAU_of_auEnd
    cases ok
    · -- ((D1)) the context error's empty commit: not at the apply thread's context (`nd = true`)
      exact absurd (Hok rfl) (by decide)
    · simp only [txn.delPend, ↓reduceIte, srvApi.stAt]
      ihave Hnx := apply.certPre_backend_applied E rq log _ false hstep $$ Hcp
      icases Hnx with ⟨Hnx, HnxT⟩
      icases Hupd $$ HQ with ⟨%x, Hx, Hcl⟩
      ihave He := HauE $$ %log %c %_ %E.win %x Hw HWt Hx Hnx [HnxT]
        %(fun _ => apply.delWinTgt E.win rq o log Tw Hwt hdel hk) Hwit'
      · iintro -; iexact HnxT
      iapply srvApi.auEnd_wand $$ He
      iintro ⟨Hw, HWt, Ho⟩
      ihave HY : iprop(srvApi.wStQ E.γs E.stq (mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) o)) c ∗
        E.Wt E.win) $$ [Hw HWt]
      · iframe Hw HWt
      imod apply.csCloseK_commit (lg := false) (T := []) x _ ⟨_, by unfold apply.chainStep; exact hstep, trivial, fun h => absurd h (by decide), rfl⟩ $$ Hcl Ho
        with ⟨HP, HPost⟩
      imodintro
      isplitl [HP]
      · iexact HP
      isplitr [HPost]
      · isplitr
        · ipureintro; first | rfl | trivial
        iexact HY
      iexact HPost
  ihave Hkb : txn.kvBackend E.γ (1 : Qp).half B (E.Pk B) E.f $$ [Hbk Hhk]
  · iunfold txn.kvBackend; iframe Hbk Hhk
  -- (D67 step 3b, the chain) the contract's lent read is the storage's (`storageBL_etcd`)
  ihave Hcs : txn.csA (E.Pk B) E.f Pre Q (mvcc.api.storageBL B) $$ [HPre Htr]
  · iunfold txn.csA; rw [mvcc.api.storageBL_etcd]; iframe HPre Htr
  iStructNamed Hopts
  wp_auto
  wp_apply hTODO
  ihave #HlgN := zapLoggerOk_orNil _ $$ Hlg
  wp_apply (hDel todoCtxVal mvcc.neverCd true opts.Logger' opts.KV' E.γ r o (1 : Qp).half B (E.Pk B)
      Pre Q E.f none false L (mvcc.leaseItemsOf (mvcc.stateAfter log)) _ E.win)
      $$ [$Hkv $Hmr $Hr $Hown $Hwit $HlgN $Hkb $Hcs $Hau]
    as %resp %trace %err ⟨Hmr, Hkb, %Htrn, ⟨%te', Htrc⟩, -, %σ₀, -, Hout⟩
  · isplitl []
    · ipureintro; exact apply.delWinDrops E.win rq o log Tw Hwt hdel hk
    isplitr
    · iapply mvcc.txnCtx_todo
    isplitr
    · iapply traceutil.ctxTraceIs_todo
    isplitr
    · simp only [traceutil.ownTraceOpt]; itrivial
    simp only [↓reduceIte]; iapply mvcc.neverDone_neverCd
  iunfold txn.kvBackend at Hkb
  icases Hkb with ⟨Hbk, Hhk⟩
  iapply HΦ
  iunfold apply.applyTok
  iframe Hmr
  isplitr [Htrc]
  rotate_left
  · iunfold apply.traceRes; iright; iexists te'; iexact Htrc
  iapply apply.kvPostF_backend
  icases Hout with (⟨%Herr, ⟨⟨%Hσ, Hw⟩, HPost⟩, #Hresp, Hhdr, #Hrt, Hown⟩ | ⟨%Hnd, -⟩)
  · -- the delete committed
    subst Hσ
    simp only [txn.delPend, ↓reduceIte, srvApi.stAt] at *
    iexists (.applied (mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) o)) false)
    isplitr
    · ipureintro
      unfold apply.chainStep
      exact ⟨hstep, fun _ _ _ => HFl⟩
    simp only [apply.deleteAnswerIs, apply.deleteOutcomeIs, apply.noSpaceErrIs, apply.Outcome.logAfter,
      Bool.false_eq_true, ↓reduceIte, apply.appliedHdr]
    iframe Hres Hresp Hhdr Hrt
    isplitl []
    · ipureintro; exact ⟨Herr, h2, by unfold apply.delOk at hlen; omega⟩
    isplitl [Hw Hbk Htk Hhk Htie Hown Hrdo Hrvk Hard HltL]
    · iexists L
      isplitl []
      · ipureintro
        exact apply.leaseExactL_other L rq log _ (by rw [hk]; decide) (by rw [hk]; decide)
      iapply (apply.kvOwnAt_of_split E _ B c L)
      iframe Hw Htie Hbk Htk Hhk Hard
      isplitr [Hown Hrdo Hrvk HltL]
      · iapply apply.leasesKnown_commit_delete $$ Hknown
      iunfold EtcdGrove.lease.lessorUserW
      rw [txn.stateAfter_commitLog]
      iframe Hown Hrdo Hrvk HltL
    ileft; iexact HPost
  · -- the range read's context error: not at `context.TODO()` (`nd`)
    simp at Hnd

end proof

end EtcdGrove
end Perennial
