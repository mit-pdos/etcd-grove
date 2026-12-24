/-
Lean-first (no Rocq counterpart).

The proof of `callTxn` (kvscw, #84, 2026-12-06): `topTx`, the timeout context, `cli.Txn` (`(*kv).Txn`
through the client's `KV` field), `If(cmpsFor ..)`, `Then`/`Else(opsOf ..)` (the
operations' transaction models by `txnOpsL_eq`, so the builder holds `txnOfIn m`), `Commit` at the
caller's update (`txn.Commit.spec`, a write sent once), `cancel`; on success `txnRes` of the taken
branch's responses (`respsOk_of_rel`: they answer the request), on an error `failOf` with the
description `Commit` gives (`refusalOut_*`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callTxn
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.topTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpsFor
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opsOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txnRes
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.failOf
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If
public import Spec.go_etcd_io.etcd.client.v3.txn__Then
public import Spec.go_etcd_io.etcd.client.v3.txn__Else
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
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

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork go_etcd_io.etcd.server.v3.etcdserver client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- `txn.Commit.spec`'s refusal arm for `t` at the description `d`. -/
def txnArm (Q : KVState → IProp GF) (t : TxnModel) (d : GoString) : IProp GF :=
  iprop((⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
      ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝) ∧
    ⌜d = go_etcd_io.etcd.cache.v3.dupKeyDesc ∨ d = go_etcd_io.etcd.cache.v3.tooManyOpsDesc →
      ∃ e : v3rpc.CheckErr, txnRefusal t = some e ∧ e.desc = d⌝)

set_option maxHeartbeats 1600000 in
theorem callTxn.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_topTx : topTx.spec (GF := GF) (hG := hG))
    (wp_cmpsFor : cmpsFor.spec (GF := GF) (hG := hG))
    (wp_opsOf : opsOf.spec (GF := GF) (hG := hG))
    (wp_Txn : kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG))
    (wp_txnRes : txnRes.spec (GF := GF) (hG := hG))
    (wp_failOf : failOf.spec (GF := GF) (hG := hG)) :
    callTxn.spec (GF := GF) (hG := hG) := by
  intro cl api γ x m Q hAs hchk hdepth hnest hsz
  wp_start as ⟨Hlt, #Hin, #Hkc, Hupd⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold kvCli at Hkc
  icases Hkc with ⟨#Hkvf, #Hkv⟩
  ihave #Hkv' := Hkv
  iunfold isKv at Hkv'
  icases Hkv' with ⟨%addrs, #Hko, -, -⟩
  wp_auto
  wp_apply wp_topTx x m as %t #Ht
  · iframe #
  (try wp_auto)
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %cctx %ccd %ccancel ⟨#Hccancel, #Hcctx, #Hcce, -⟩
  (try wp_auto)
  iunfold txOwn at Ht
  icases Ht with ⟨#Htc, #Htt, #Hte, %Hidx⟩
  have hidx : sint.Z t.idx' = -1 := by simpa [topTxL] using Hidx.1
  have hops : ∀ (ok : Bool), ∀ op ∈ branchL (topTxL m) ok, op ∈ allOpsL m := branchL_top_ops m
  -- goose evaluates each builder call's argument before its receiver: `opsOf(els)`, `opsOf(then)`,
  -- `cmpsFor`, then `cli.Txn(ctx).If(..).Then(..).Else(..)`
  wp_apply wp_opsOf x m t.idx' t.els' m.els as %eos #Heos
  · iframe #
    isplit
    · iExactEq Hte; (try rfl)
    ipureintro; omega
  (try wp_auto)
  wp_apply wp_opsOf x m t.idx' t.then' m.thn as %tos #Htos
  · iframe #
    isplit
    · iExactEq Htt; (try rfl)
    ipureintro; omega
  (try wp_auto)
  wp_apply wp_cmpsFor t.cmps' m.cmps as %csl #Hcsl
  · iframe #
    iExactEq Htc; (try rfl)
  rw [hidx]
  (try wp_auto)
  wp_apply (wp_Txn api addrs cctx ccd) as %tv ⟨%tp, %Htv, Hobj, #Hkt⟩
  · iframe #
  subst Htv
  (try wp_auto)
  wp_apply (wp_If tp addrs cctx ccd TxnBuild.empty csl (m.cmps.map cmpM)) $$ [Hobj] as Hobj
  · iframe #
    iframe Hobj
    ipureintro; simp [TxnBuild.empty]
  (try wp_auto)
  wp_apply (wp_Then tp addrs cctx ccd _ tos _ (txnOpsL m (-1) m.thn)) $$ [Hobj] as Hobj
  · iframe #
    iframe Hobj
    ipureintro
    exact ⟨txnOpsL_eq m hchk.ops (-1) m.thn (hops true), rfl, rfl⟩
  (try wp_auto)
  wp_apply (wp_Else tp addrs cctx ccd _ eos _ (txnOpsL m (-1) m.els)) $$ [Hobj] as Hobj
  · iframe #
    iframe Hobj
    ipureintro
    refine ⟨?_, rfl⟩
    exact txnOpsL_eq m hchk.ops (-1) m.els (hops false)
  ihave Hobj : txnObjAt (GF := GF) tp addrs cctx ccd ⟨txnOfIn m, true, true, true⟩ $$ [Hobj]
  · iExactEq Hobj
    simp [TxnModel.empty, txnOfIn]
  (try wp_auto)
  ihave #HkvW := client.isKv_W api γ none false $$ Hkv
  wp_apply (wp_Commit tp addrs api γ none false cctx ccd ⟨txnOfIn m, true, true, true⟩ Q) $$
      [Hlt Hobj Hupd]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt Hobj
    iframe #
    isplitl []
    · ipureintro; exact ⟨hdepth, hnest⟩
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    isplitl [Hupd]
    · iunfold txnUpd at Hupd
      -- (#90) `txn.Commit.spec`'s leased arm is not taken: the workload's transactions are plain
      simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
      icases Hupd with (Hr | Ha | Hb | Hc)
      · ileft; iexact Hr
      · iright; ileft; iexact Ha
      · iright; iright; ileft; iexact Hb
      · iright; iright; iright; ileft; iexact Hc
    ipureintro; exact hsz
  (try wp_auto)
  wp_apply Hccancel
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  icases Hout with (⟨%Herr, %mr, %σ, #Hm, HQ, %Hσ, -⟩ | ⟨%Herr, #Hke, Hd⟩)
  · subst Herr
    obtain ⟨hok, hrel, hrev, hfits, hlog, hlog', hnr, hnone⟩ := Hσ
    iunfold txnRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hsucc, #Hrs, #Hsl, #Hms⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    have hresp : RespsOk m (topTxL m).idx (branchL (topTxL m) mr.succeeded) 0 mr.resps := by
      refine respsOk_of_rel m hchk.ops _ (-1) rfl _ (hops mr.succeeded)
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txW m)).2.2 mr.resps ?_
      rw [← txW_branch]; exact hrel
    wp_apply (wp_txnRes x m t (topTxL m) mr.succeeded sl ps mr.resps hresp) $$ []
      as %rsl ⟨%rs, #Hrsl, #Hrs'⟩
    · iframe #
      iunfold txOwn
      iframe #
      ipureintro; exact Hidx
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright; iright; iright; iright
    iexists σ, mr.succeeded, mr.resps, mr.hdr.revision
    isplitl [HQ]
    · unfold txnResAt
      cases txn.txnReadonly (txW m) <;> cases txn.txnServedLocally (txW m) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> first | iexact HQ | itrivial
    isplit
    · iapply outOwn_mk _ _ rs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      iframe #
      simp only [zOut]
      iapply ownSlice_nil
    · ipureintro
      exact ⟨hok, hrel, hrev, hfits, hlog, hlog', hnr, hnone.2⟩
  · obtain ⟨Hne, Hnull⟩ := Herr
    ispecialize Hd $$ %trivial
    iunfold kvErr at Hke
    icases Hke with ⟨%hce, -, -⟩
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      wp_apply (wp_failOf (GoInterface.ok ei) (etcdErrTyped_of_clientErr _ hce)) as %y Hy
      iapply HΦ
      iframe Hlt
      ihave Hd : iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs (GoInterface.ok ei) d ∗
          txnArm Q (txW m) d) $$ [Hd]
      · unfold txnArm; iexact Hd
      icases Hy with (⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | Hy)
      · iright; ileft
        ihave R := refusalOut_keyNotFound (GoInterface.ok ei) (txnArm Q (txW m)) $$ Hri HK Hd
        iunfold txnArm at R
        icases R with ⟨R, -⟩
        ihave ⟨%σ, HQ, %Hr⟩ := R $$ %rfl
        iexists σ
        iframe HQ Hy
        ipureintro; exact Hr
      · iright; iright; ileft
        ihave R := refusalOut_dupKey (GoInterface.ok ei) (txnArm Q (txW m)) $$ Hri HK Hd
        iunfold txnArm at R
        icases R with ⟨-, %Hc⟩
        iframe Hy
        ipureintro; exact Hc (Or.inl rfl)
      · iright; iright; iright; ileft
        ihave R := refusalOut_tooManyOps (GoInterface.ok ei) (txnArm Q (txW m)) $$ Hri HK Hd
        iunfold txnArm at R
        icases R with ⟨-, %Hc⟩
        iframe Hy
        ipureintro; exact Hc (Or.inr rfl)
      · ileft
        iexact Hy

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
