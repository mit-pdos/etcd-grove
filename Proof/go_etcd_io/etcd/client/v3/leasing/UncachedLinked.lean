/-
Operations that the leasing KV has to send to the underlying KV.
The usual Get postcondition allows a cached answer or a lease acquisition.
For a range or historical revision we can rule out both in the code, without
assuming anything about the state of the cache or other clients' writes.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

/-- Both paths (session not ready, cache refuses the op) return the answer
of the underlying Do. No acquisition, cache insertion or watch is needed. -/
theorem leasingKV.wp_get_uncached
    (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
    (lo : w64) (q : Qp) (hbad : isBadOpM o = true) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗
      isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      opFullAt opv o ∗ etcdReached lo ∗ ⌜o.t = W64 1 ∧ o.getServed ∧ opSizeOk o⌝ ∗ leasingOpen γ q ∗ threadTok }}
    (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"get"))
      (Val #(GoInterface.ok ctx))) (Val #opv))
  {{ (ret : Loc) (err : GoInterface), RET (PairV #ret #err);
      leasingOpen γ q ∗ threadTok ∗ kvGetAnswer [] lo o ret err }} := by
  wp_start as ⟨#Hlkv, #Hctx, #HctxC, #Hop, #Hlo, %Ho, Hopen, Htok⟩
  ihave #Hlkv' := Hlkv
  iunfold isLeasingKV at Hlkv'
  icases Hlkv' with ⟨%cl, %kv, %lctx, %lcs, %cancel, %osl, %Hpfx, #Hclf, #Hkvf, #Hpfxf, #Hctxf,
    #Hcancelf, #Hoslf, #HKV, #HDo, #HTxn, #HLC, #Hlctx, #Hlcc, #HlctxC, #Hcache, -⟩
  iapply wp_fupd
  iapply fupd_wp
  imod lkv_borrow lkv γ pfx $$ [Hlkv Htok] with ⟨Hrd, Hloan, Hlt, Hrest⟩
  · iframe #; iframe
  imodintro
  wp_auto
  ipersist lkv
  ipersist op
  ipersist ctx
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ipersist «do»
  iunfold isEtcdDoKV at HDo
  wp_apply leasingKV.wp_readySession lkv γ pfx $$ [$Hpkg $Hlkv $Hrd] as %b ⟨Hrd, -⟩
  cases b
  case' true =>
    simp only [Bool.not_true]
    wp_auto
    ihave #Hpeek := leasingX_peek (GF := GF) lkv γ
    ihave #HpeekR := lcPeek_R (leasingX lkv γ) iprop(True) (leasingSeen γ) $$ Hpeek
    wp_apply leaseCache.wp_Get (lkvLeases lkv) γ.lc pfx (leasingX lkv γ) iprop(True) (leasingSeen γ)
      ctx cs opv o $$ [$Hpkg $Hcache $Hrd $HpeekR $Hctx $Hop] as %ret %ok ⟨Hrd, -, Hres⟩
    icases Hres with (⟨%_, %Hret, %Hok⟩ | ⟨%Hgood, -⟩ | ⟨⟨%Hgood, -⟩, -⟩)
    all_goals first | subst Hret Hok | simp [hbad] at Hgood
  all_goals
    wp_auto
    wp_apply HDo $$ %ctx %cs %opv %o %lo [$Hlt $Hctx $HctxC $Hop $Hlo] as %r %err ⟨Hlt, #Hres⟩
    · ipureintro; exact Ho
    try wp_auto
    wp_apply v3.OpResponse.wp_Get $$ [$Hcv]
    try wp_auto
    imod lkv_giveBack lkv γ pfx $$ [Hlkv Hloan Hrd Hlt Hrest] with Htok
    · iframe #; iframe
    imodintro
    iapply HΦ
    iframe
    iframe #

/-- Public Get, with the same result as the underlying KV for any non-point
range (including WithFromKey) or a request with a positive revision. -/
theorem leasingKV.wp_Get_uncached
    (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (lo : w64) (q : Qp)
    (h : 0 < sint.Z (opGetModel key gs).base.rev ∨ (opGetModel key gs).base.rangeEnd ≠ []) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗
      isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      optsAt sl gs ∗ etcdReached lo ∗
      ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1 ∧ (opGetModel key gs).getServed ∧
        opSizeOk (opGetModel key gs)⌝ ∗
      leasingOpen γ q ∗ threadTok }}
    (App (App (App (Val (lkv @!! go.GoType.PointerType leasingKV.ty @!! go!"Get"))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #sl))
  {{ (ret : Loc) (err : GoInterface), RET (PairV #ret #err);
      leasingOpen γ q ∗ threadTok ∗ kvGetAnswer [] lo (opGetModel key gs) ret err }} := by
  wp_start as ⟨#Hlkv, #Hctx, #HctxC, #Hopts, #Hlo, %Hgs, Hopen, Htok⟩
  wp_auto
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_apply v3.wp_OpGet key sl gs $$ [$Hcv $Hopts] as %opv #Hop
  · ipureintro; exact Hgs.1
  wp_apply leasingKV.wp_get_uncached lkv γ pfx ctx cs opv (opGetModel key gs) lo q
    (decide_eq_true h) $$ [$Hpkg $Hlkv $Hctx $HctxC $Hop $Hlo $Hopen $Htok] as %ret %err H
  · ipureintro; exact Hgs.2
  iapply HΦ
  iexact H

/-- A branch with a write or a non-cacheable get cannot be evaluated locally. -/
def needsServer (os : List OpFull) : Prop :=
  ∃ o ∈ os, o.t ≠ W64 1 ∨ isBadOpM o = true

theorem needsServer.not_eval (st : LeaseCacheSt) {os : List OpFull} (h : needsServer os) :
    leaseEvalOk st os ≠ true := by
  obtain ⟨o, ho, hb⟩ := h
  intro he
  have hget := List.all_eq_true.mp he o ho
  rcases hb with h | h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
    exact h hget.1.1
  · simp [h] at hget

/-- The client has to use the underlying transaction when each possible
branch needs the server. With no comparisons only the then-branch matters,
in particular for single-op put and delete transactions. -/
theorem commitOutcome_uncached
    (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F F' : GoString → Option LeaseVal) (lo : w64) (b : LTxnBuild) (I : IProp GF)
    (Q : w64 → List EtcdKv → IProp GF) (resp : Loc) (err : GoInterface)
    (ht : needsServer b.thenOs) (he : b.cmps = [] ∨ needsServer b.elseOs)
    {tops eops : List TxnOp} (htops : b.thenOps = some tops) (heops : b.elseOps = some eops) :
    commitOutcome (GF := GF) γ pfx K F F' lo b I Q resp err ⊢
      serverOutcome γ pfx K F F' lo b (b.model tops eops) Q resp err := by
  unfold commitOutcome evalResult
  iintro (⟨-, ⟨%st, %ok, %hdr, %rsl, %ps, -, %h, -⟩, -⟩ | ⟨%ts, %es, %h, Hres⟩)
  · obtain ⟨hc, -, hop, -⟩ := h
    cases ok with
    | true => exact absurd hop (ht.not_eval st)
    | false =>
      rcases he with hempty | he
      · simp [hempty, leaseEvalCmps] at hc
      · exact absurd hop (he.not_eval st)
  · obtain ⟨rfl, rfl⟩ := And.intro (Option.some.inj (htops.symm.trans h.1))
      (Option.some.inj (heops.symm.trans h.2))
    iexact Hres

/-- Commit on this class of transactions gives the underlying contract with
the original user operations (`serverOutcome`, which gives the client's `txnCommitResult` by
`serverOutcome_result`, and the step of the caller's tokens). This holds even if other clients
acquire keys. -/
theorem txnLeasing.wp_Commit_uncached [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (b : LTxnBuild) (lo : w64)
    (K : GoString → Bool) (F : GoString → Option LeaseVal) (I : IProp GF)
    (Q : w64 → List EtcdKv → IProp GF)
    (ht : needsServer b.thenOs) (he : b.cmps = [] ∨ needsServer b.elseOs)
    {tops eops : List TxnOp} (htops : b.thenOps = some tops) (heops : b.elseOps = some eops) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing ∗
      ownTxnLeasing txn lkv γ pfx ctx cs b ∗ threadTok ∗
      etcdReached lo ∗ commitRight lkv γ pfx K F b I Q ∗
      ⌜(b.thenOs.length : Int) + b.elseOs.length < 2 ^ 63 ∧ b.sizeOk pfx ∧ b.putsOk⌝ ∗
      leasingToks γ K F ∗ ⌜ToksCover γ K (b.thenOs ++ b.elseOs)⌝ }}
    (App (Val (txn @!! go.GoType.PointerType txnLeasing.ty @!! go!"Commit")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      threadTok ∗ ∃ F' : GoString → Option LeaseVal, leasingToks γ K F' ∗
        serverOutcome γ pfx K F F' lo b (b.model tops eops) Q resp err }} := by
  iintro %Φ H HΦ
  iapply txnLeasing.wp_Commit txn lkv γ pfx ctx cs b lo K F I Q $$ H
  inext
  iintro %resp %err ⟨Htok, %F', HT, Hres⟩
  iapply HΦ
  iframe Htok
  iexists F'
  iframe HT
  iapply commitOutcome_uncached γ pfx K F F' lo b I Q resp err ht he htops heops $$ Hres

end proof

end leasing
end EtcdGrove
end Perennial
