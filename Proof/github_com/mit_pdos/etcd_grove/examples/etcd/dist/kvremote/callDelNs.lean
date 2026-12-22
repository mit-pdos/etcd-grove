/- Lean-first (no Rocq counterpart).

The proof of `callDel` through the namespace wrapper (`callDel_ns.spec`, etcd-grove#100): `cli.Delete` is the
client's `KV` field's `Delete`, the view's (`kvViewDelete`) at `delOpts(end)`'s options; on success the reply's
revision and count, the model's at the view of the state the update fired at (`delIn_ns_out`); on an error an
unknown outcome.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallsNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsRefine
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.delOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.prevOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsFrom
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

/-- The prefixed delete with `prevOpts` selects what the one without it does. -/
theorem rangeIn_delWP_pfx (t : List EtcdKv) (key e : GoString) (prev : Bool) :
    rangeIn t ((delWP key e prev).pfx nsPfx) = rangeIn t ((delW key e).pfx nsPfx) := by
  obtain ⟨h1, h2, -⟩ := delWP_fields key e prev
  unfold rangeIn
  simp only [OpFull.pfx]
  rw [h1, h2]

/-- The prefixed delete's step does not read its `PrevKV` flag (`prevOpts`). -/
theorem kvOpStep_delWP_pfx (key e : GoString) (prev : Bool) :
    kvOpStep (.deleteRange ((delWP key e prev).pfx nsPfx)) = kvOpStep (.deleteRange ((delW key e).pfx nsPfx)) := by
  funext σ
  show σ.commit (txn.delChanges σ.kvs ((delWP key e prev).pfx nsPfx)) =
    σ.commit (txn.delChanges σ.kvs ((delW key e).pfx nsPfx))
  unfold txn.delChanges
  rw [rangeIn_delWP_pfx]

/-- `prevOpts` does not change the prefixed delete's size. -/
theorem opSizeOk_del_ns_prev (key e : GoString) (prev : Bool)
    (h : opSizeOk ((opDeleteModel key (delOptsM e)).pfx nsPfx)) :
    opSizeOk ((opDeleteModel key (prevOptsM (delOptsM e) prev)).pfx nsPfx) := by
  unfold opDeleteModel at h ⊢
  rw [opFold_prevOpts]
  cases prev
  · exact h
  · exact h

set_option maxHeartbeats 800000 in
theorem callDel_ns.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_delOpts : delOpts.spec (GF := GF) (hG := hG))
    (wp_prevOpts : prevOpts.spec (GF := GF) (hG := hG))
    (wp_kvsFrom : kvsFrom.spec (GF := GF) (hG := hG)) :
    callDel_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ Rf key e prev Q hAs hk hsz
  have hw : deleteWireOf ((opDeleteModel key (prevOptsM (delOptsM e) prev)).pfx nsPfx) =
      (delWP key e prev).pfx nsPfx := by rw [deleteWireOf_pfx]
  have hw0 : deleteWireOf ((opDeleteModel key (delOptsM e)).pfx nsPfx) = (delW key e).pfx nsPfx := by
    rw [deleteWireOf_pfx]
  wp_start as ⟨Hlt, #Hkc, Hau⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold kvCliNs at Hkc
  icases Hkc with ⟨%v, #Hkvf, #Hview⟩
  iunfold kvOrdAt at Hview
  icases Hview with ⟨-, #HDel, -, -, -⟩
  iunfold kvViewDelete at HDel
  wp_auto
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %cctx %ccd %ccancel ⟨#Hccancel, #Hcctx, #Hcce, -⟩
  (try wp_auto)
  wp_apply wp_delOpts e as %sl0 Hsl0
  · iframe #
  (try wp_auto)
  wp_apply wp_prevOpts sl0 (delOptsM e) prev $$ [Hsl0] as %sl Hsl
  · iframe #; iexact Hsl0
  imod optsOwn_persist _ _ $$ Hsl with #Hopts
  (try wp_auto)
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Delete_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply HDel $$ %cctx %ccd %key %sl %(prevOptsM (delOptsM e) prev) %Q [Hlt Hau] as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · ipureintro
      exact ⟨delOptsM_prev_ok key e prev, delModel_prev_t key e prev, hk, KVOp.inWO_none _,
        opSizeOk_del_ns_prev key e prev hsz⟩
    · rw [hw, kvOpStep_delWP_pfx, ← hw0]
      iexact Hau
  (try wp_auto)
  wp_apply Hccancel
  iunfold delOutV at Hout
  iunfold delStOk at Hout
  icases Hout with (⟨%Herr, %m, Hm, %σ, HQ, %Hσ⟩ | ⟨%Herr, -⟩)
  · subst Herr
    ihave Hm := delRespMsgK_persist resp (m.unpfx nsPfx.length) $$ Hm
    imod Hm
    iunfold delRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %psl, %ps, #Hh, #Hhf, #Hdel, #Hpf, #Hps, #Hks⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    obtain ⟨hn, hps, hrev, -⟩ := Hσ
    have hpk : ((delWP key e prev).pfx nsPfx).base.prevKV = prev := (delWP_fields key e prev).2.2
    rw [hw, rangeIn_delWP_pfx, hpk, ← hw0] at hps
    rw [hw, rangeIn_delWP_pfx, ← hw0] at hn
    rw [hw, kvOpStep_delWP_pfx, ← hw0] at hrev
    wp_auto
    cases prev
    · (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      iexists σ, { zOut with rev := m.hdr.revision, n := m.deleted }
      iframe HQ
      isplitl []
      · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ipureintro
      intro hns hg
      rw [delIn_ns_out σ key e false hk hns (goodSt_len _ hg), hn, hrev]
      rfl
    · (try wp_auto)
      wp_apply (wp_kvsFrom psl ps (m.unpfx nsPfx.length).prevs) as %out #Hout
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      iexists σ, ({ zOut with rev := m.hdr.revision, n := m.deleted, prev := (m.prevs.map (EtcdKv.unpfx nsPfx.length)).map kvOfE } : OutM)
      iframe HQ
      isplitl []
      · iapply outOwn_mk_prev _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        iexact Hout
      ipureintro
      intro hns hg
      rw [delIn_ns_out σ key e true hk hns (goodSt_len _ hg), hn, hrev, hps]
      rfl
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
