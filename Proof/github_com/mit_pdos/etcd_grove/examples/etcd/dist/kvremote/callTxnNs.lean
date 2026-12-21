/- Lean-first (no Rocq counterpart).

The proof of `callTxn` through the namespace wrapper (`callTxn_ns.spec`, etcd-grove#100): txnwork's
`callTxn.wp_proof` with `cli.Txn` the client's `KV` field's, the ordering view's (`kvOrdTxn`, #101 item 8: its
`Commit` takes the caller's checked update `txnUpdO`, its violation arm `False`), whose builder (`txnOrdSpec`)
takes the comparisons and operation trees with their prefixed sizes bounded (`genIn_txn_ns`) and
whose `Commit` sends the prefixed wire transaction `(txW m).pfx nsPfx` (`txnWireOf_pfx`). The reply, keys
stripped, has `txnRes`'s kinds whatever the store (`respsOk_pfx`), and under `NsKeys` is the reply of `txW m` at
the view (`txnOkAtW_view`); the handler refuses the prefixed transaction as the caller's (`txnRefusal_pfx`), and
the apply's refusal reads at the view (`txnRefusedAt_pfx`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallsNs
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.topTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpsFor
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opsOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txnRes
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.failOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnGen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnResp
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewLaws
public import Proof.go_etcd_io.etcd.client.v3.ordering.Defs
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
open EtcdGrove.etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- The view's `Commit`'s refusal arm for `t` at the description `d` (`callTxn.lean`'s `txnArm`). -/
def txnArmNs (Q : KVState → IProp GF) (t : TxnModel) (d : GoString) : IProp GF :=
  iprop((⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
      ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝) ∧
    ⌜d = go_etcd_io.etcd.cache.v3.dupKeyDesc ∨ d = go_etcd_io.etcd.cache.v3.tooManyOpsDesc →
      ∃ e : v3rpc.CheckErr, txnRefusal t = some e ∧ e.desc = d⌝)

set_option maxHeartbeats 1600000 in
theorem callTxn_ns.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_topTx : topTx.spec (GF := GF) (hG := hG))
    (wp_cmpsFor : cmpsFor.spec (GF := GF) (hG := hG))
    (wp_opsOf : opsOf.spec (GF := GF) (hG := hG))
    (wp_txnRes : txnRes.spec (GF := GF) (hG := hG))
    (wp_failOf : failOf.spec (GF := GF) (hG := hG)) :
    callTxn_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ Rf x m Q hAs hg hk
  obtain ⟨hchk, -, -, -, -, -⟩ := genIn_txn m hg hk
  obtain ⟨hkeys, hdepth, hsz, hnest, hcsz, htsz, hesz⟩ := genIn_txn_ns m hg hk
  have hW : txnWireOf ((txnOfIn m).pfx nsPfx) = (txW m).pfx nsPfx := txnWireOf_pfx nsPfx (txnOfIn m)
  have hr : txnRefusal ((txW m).pfx nsPfx) = txnRefusal (txW m) :=
    txnRefusal_pfx nsPfx pfxGood_nsPfx (txW m) hkeys
  wp_start as ⟨Hlt, #Hin, #Hkc, Hupd⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold kvCliNs at Hkc
  icases Hkc with ⟨%v, #Hkvf, #Hview⟩
  iunfold kvOrdAt at Hview
  icases Hview with ⟨-, -, -, -, #HTxn⟩
  iunfold kvOrdTxn at HTxn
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
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Txn_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply HTxn $$ %cctx %ccd [] as %tv ⟨%B, HB, #Hts⟩
  · iframe #
  iunfold txnOrdSpec at Hts
  icases Hts with ⟨#HIf, #HThen, #HElse, #HCommit⟩
  (try wp_auto)
  wp_apply HIf $$ %TxnBuild.empty %csl %(m.cmps.map cmpM) [HB] as HB
  · iframe HB
    iframe #
    ipureintro
    exact ⟨rfl, rfl, rfl, hcsz⟩
  (try wp_auto)
  wp_apply HThen $$ %_ %tos %(m.thn.map (opTL m (-1))) %(txnOpsL m (-1) m.thn) [HB] as HB
  · iframe HB
    iframe #
    ipureintro
    exact ⟨txnOpsL_eq m hchk.ops (-1) m.thn (hops true), rfl, rfl, htsz⟩
  (try wp_auto)
  wp_apply HElse $$ %_ %eos %(m.els.map (opTL m (-1))) %(txnOpsL m (-1) m.els) [HB] as HB
  · iframe HB
    iframe #
    ipureintro
    exact ⟨txnOpsL_eq m hchk.ops (-1) m.els (hops false), rfl, hesz⟩
  ihave HB : B ⟨txnOfIn m, true, true, true⟩ $$ [HB]
  · iExactEq HB
    simp [TxnModel.empty, txnOfIn]
  (try wp_auto)
  wp_apply HCommit $$ %(⟨txnOfIn m, true, true, true⟩ : TxnBuild) %Q [Hlt HB Hupd]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt HB
    iintro %prev #Hprev
    iunfold txnUpdO at Hupd
    ispecialize Hupd $$ %prev Hprev
    iunfold commitPreV
    isplitl []
    · ipureintro
      rw [hW]
      exact ⟨hdepth, fun hn => hnest (hr ▸ hn)⟩
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    isplitl [Hupd]
    · iunfold txnUpd at Hupd
      simp only [intuitionisticallyIf]
      iexact Hupd
    ipureintro; rw [hW]; exact hsz
  icases Hout with (Hout | ⟨-, #Hf⟩)
  rotate_left
  · iexfalso; iexact Hf
  (try wp_auto)
  wp_apply Hccancel
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  iunfold txnOutV at Hout
  icases Hout with (⟨%Herr, %mr, %σ, Hm, HQ, %Hσ, -⟩ | ⟨%Herr, #Hke, Hd⟩)
  · subst Herr
    obtain ⟨hok, hrel, hrev, -, -, -, hnr, -, hnone⟩ := Hσ
    rw [hW] at hok hrel hrev hnr hnone
    ihave Hm := txnRespMsgK_persist resp (mr.unpfx nsPfx.length) $$ Hm
    imod Hm
    iunfold txnRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hsucc, #Hrs, #Hsl, #Hms⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    have hrel' : opRespsRel false (TxnOp.pfxL nsPfx
        ((txnOpsL m (-1) (branchL (topTxL m) mr.succeeded)).map opWire))
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs ((txW m).pfx nsPfx)).2.2 mr.resps := by
      rw [← txW_branch, ← branch_pfx]; exact hrel
    have hresp : RespsOk m (topTxL m).idx (branchL (topTxL m) mr.succeeded) 0
        (OpRespM.unpfxL nsPfx.length mr.resps) :=
      respsOk_pfx nsPfx m hchk.ops (-1) _ (hops mr.succeeded) _ mr.resps hrel'
    wp_apply (wp_txnRes x m t (topTxL m) mr.succeeded sl ps (OpRespM.unpfxL nsPfx.length mr.resps) hresp) $$ []
      as %rsl ⟨%rs, #Hrsl, #Hrs'⟩
    · iframe #
      iunfold txOwn
      iframe #
      isplitl []
      · ipureintro; exact Hidx
      · iExactEq Hms; rfl
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright; iright; iright; iright
    iexists σ, mr.succeeded, OpRespM.unpfxL nsPfx.length mr.resps, mr.hdr.revision
    isplitl [HQ]
    · unfold txnResAt; rw [hW]; iexact HQ
    isplit
    · iapply outOwn_mk _ _ rs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      iframe #
      simp only [zOut]
      iapply ownSlice_nil
    · ipureintro
      intro hns
      exact txnOkAtW_view pfxGood_nsPfx (viewOf_viewSt nsPfx σ hns) (txW m) hr _ _ _
        ⟨hok, hrel, hrev, hnr, hnone⟩
  · obtain ⟨Hne, Hnull⟩ := Herr
    ispecialize Hd $$ %rfl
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
          txnArmNs Q ((txW m).pfx nsPfx) d) $$ [Hd]
      · unfold txnArmNs; rw [← hW]; iexact Hd
      icases Hy with (⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | Hy)
      · iright; ileft
        ihave R := refusalOut_keyNotFound (GoInterface.ok ei) (txnArmNs Q ((txW m).pfx nsPfx)) $$ Hri HK Hd
        iunfold txnArmNs at R
        icases R with ⟨R, -⟩
        ihave ⟨%σ, HQ, %Hr⟩ := R $$ %rfl
        iexists σ
        iframe HQ Hy
        ipureintro
        refine ⟨by rw [← txnReadonly_pfx nsPfx]; exact Hr.1, fun hns => ?_⟩
        exact (txnRefusedAt_pfx pfxGood_nsPfx (viewOf_viewSt nsPfx σ hns) (txW m)).1 Hr
      · iright; iright; ileft
        ihave R := refusalOut_dupKey (GoInterface.ok ei) (txnArmNs Q ((txW m).pfx nsPfx)) $$ Hri HK Hd
        iunfold txnArmNs at R
        icases R with ⟨-, %Hc⟩
        iframe Hy
        ipureintro; rw [← hr]; exact Hc (Or.inl rfl)
      · iright; iright; iright; ileft
        ihave R := refusalOut_tooManyOps (GoInterface.ok ei) (txnArmNs Q ((txW m).pfx nsPfx)) $$ Hri HK Hd
        iunfold txnArmNs at R
        icases R with ⟨-, %Hc⟩
        iframe Hy
        ipureintro; rw [← hr]; exact Hc (Or.inr rfl)
      · ileft
        iexact Hy

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
