/- Lean-first (no Rocq counterpart).

The proof of `callPut` through the namespace wrapper (`callPut_ns.spec`, etcd-grove#100): `cli.Put` is the
client's `KV` field's `Put` (`ptr_Put_unfold`), the view's (`kvViewPut`) at `putOpts(ign)`'s options; then
the output as `callPut.wp_proof`'s: on success the reply's header revision, on an error `failOf`'s (at
key-not-found's, the refusal at a state where the server refuses the prefixed put). At the view of that
state, the model's output is the same (`putIn_ns_out`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallsNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsRefine
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.prevOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsFrom
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.failOf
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

/-- The view's put's refusal arm at the description `d`. -/
def putArmNs (Q : KVState → IProp GF) (key val : GoString) (ign : w64) (d : GoString) : IProp GF :=
  iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
    (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
      ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf ((opPutModel key val (putOptsM ign)).pfx nsPfx)) σ⌝))

/-- The prefixed put's step does not read its `PrevKV` flag (`prevOpts`). -/
theorem kvOpStep_put_ns_prev (key val : GoString) (ign : w64) (prev : Bool) :
    kvOpStep (.put (putWireOf ((opPutModel key val (prevOptsM (putOptsM ign) prev)).pfx nsPfx))) =
      kvOpStep (.put (putWireOf ((opPutModel key val (putOptsM ign)).pfx nsPfx))) := by
  rw [putWireOf_pfx, putWireOf_pfx, putWireOf_prevOpts, putWireOf_putOpts]
  funext σ
  cases prev <;> rfl

/-- The prefixed put's refusal does not read its `PrevKV` flag (`prevOpts`). -/
theorem putRefusedAt_put_ns_prev (key val : GoString) (ign : w64) (prev : Bool) :
    putRefusedAt (putWireOf ((opPutModel key val (prevOptsM (putOptsM ign) prev)).pfx nsPfx)) =
      putRefusedAt (putWireOf ((opPutModel key val (putOptsM ign)).pfx nsPfx)) := by
  rw [putWireOf_pfx, putWireOf_pfx, putWireOf_prevOpts, putWireOf_putOpts]
  funext σ
  cases prev <;> rfl

/-- The prefixed put with `prevOpts`: its key and its `PrevKV` flag. -/
theorem putWire_ns_prev (key val : GoString) (ign : w64) (prev : Bool) :
    (putWireOf ((opPutModel key val (prevOptsM (putOptsM ign) prev)).pfx nsPfx)).key = nsPfx ++ key ∧
    (putWireOf ((opPutModel key val (prevOptsM (putOptsM ign) prev)).pfx nsPfx)).base.prevKV = prev ∧
    (putWireOf ((opPutModel key val (prevOptsM (putOptsM ign) prev)).pfx nsPfx)).leaseID = W64 0 := by
  rw [putWireOf_pfx, putWireOf_prevOpts]
  simp [OpFull.pfx, txn.putOpOf, OpFull.newOp, OpModel.zero]

/-- `prevOpts` does not change the prefixed put's size. -/
theorem opSizeOk_put_ns_prev (key val : GoString) (ign : w64) (prev : Bool)
    (h : opSizeOk ((opPutModel key val (putOptsM ign)).pfx nsPfx)) :
    opSizeOk ((opPutModel key val (prevOptsM (putOptsM ign) prev)).pfx nsPfx) := by
  unfold opPutModel at h ⊢
  rw [opFold_prevOpts]
  cases prev
  · exact h
  · exact h

set_option maxHeartbeats 800000 in
theorem callPut_ns.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_putOpts : putOpts.spec (GF := GF) (hG := hG))
    (wp_prevOpts : prevOpts.spec (GF := GF) (hG := hG))
    (wp_failOf : failOf.spec (GF := GF) (hG := hG))
    (wp_kvsFrom : kvsFrom.spec (GF := GF) (hG := hG)) :
    callPut_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ Rf key val ign prev Q hAs hk hign hsz
  obtain ⟨hwk, hwp, hwl⟩ := putWire_ns_prev key val ign prev
  wp_start as ⟨Hlt, #Hkc, Hau⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold kvCliNs at Hkc
  icases Hkc with ⟨%v, #Hkvf, #Hview⟩
  iunfold kvOrdAt at Hview
  icases Hview with ⟨#HPut, -, -, -, -⟩
  iunfold kvViewPut at HPut
  wp_auto
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %cctx %ccd %ccancel ⟨#Hccancel, #Hcctx, #Hcce, -⟩
  (try wp_auto)
  wp_apply wp_putOpts ign as %sl0 Hsl0
  · iframe #
  (try wp_auto)
  wp_apply wp_prevOpts sl0 (putOptsM ign) prev $$ [Hsl0] as %sl Hsl
  · iframe #; iexact Hsl0
  imod optsOwn_persist _ _ $$ Hsl with #Hopts
  (try wp_auto)
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Put_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply HPut $$ %cctx %ccd %key %val %sl %(prevOptsM (putOptsM ign) prev) %Q [Hlt Hau]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · ipureintro
      exact ⟨putOptsM_prev_ok key val ign prev, putModel_prev_t key val ign prev, hk, hwl,
        KVOp.inWO_none _, opSizeOk_put_ns_prev key val ign prev hsz⟩
    · rw [kvOpStep_put_ns_prev]
      iexact Hau
  (try wp_auto)
  wp_apply Hccancel
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  iunfold putOutV at Hout
  iunfold putStOk at Hout
  icases Hout with (⟨%Herr, %m, Hm, %σ, HQ, %Hσ, -⟩ | ⟨%Herr, #Hke, Hd⟩)
  · subst Herr
    obtain ⟨hrev, hprev, -, -, -, hnr⟩ := Hσ
    rw [putRefusedAt_put_ns_prev] at hnr
    rw [hwp, hwk, store_lookup_toKv] at hprev
    ihave Hm := putRespMsgK_persist resp (m.unpfx nsPfx.length) $$ Hm
    imod Hm
    iunfold putRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %pk, #Hh, #Hhf, #Hpk, Hpm⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    have hup : (m.unpfx nsPfx.length).prev =
        if prev then (mvcc.findKey (nsPfx ++ key) σ.kvs).map (EtcdKv.unpfx nsPfx.length) else none := by
      show m.prev.map _ = _
      rw [hprev]; cases prev <;> rfl
    cases prev
    · (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      iexists σ, { zOut with rev := m.hdr.revision }
      iframe HQ
      isplitl []
      · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ipureintro
      intro hns
      rw [putIn_ns_out σ key val ign false hign hns, if_neg hnr, hrev]
      rfl
    · cases hmp : (m.unpfx nsPfx.length).prev with
      | none =>
        rw [hmp] at hup
        have hfk : (mvcc.findKey (nsPfx ++ key) σ.kvs).map (EtcdKv.unpfx nsPfx.length) = none := by
          simp only [↓reduceIte] at hup; exact hup.symm
        icases Hpm with %Hpn
        subst Hpn
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        iright
        iexists σ, { zOut with rev := m.hdr.revision }
        iframe HQ
        isplitl []
        · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ipureintro
        intro hns
        rw [putIn_ns_out σ key val ign true hign hns, if_neg hnr, hrev, hfk]
        rfl
      | some kv =>
        rw [hmp] at hup
        have hfk : (mvcc.findKey (nsPfx ++ key) σ.kvs).map (EtcdKv.unpfx nsPfx.length) = some kv := by
          simp only [↓reduceIte] at hup; exact hup.symm
        icases Hpm with ⟨%Hpn, #Hkv⟩
        (try wp_auto)
        wp_if_destruct
        all_goals first | exact absurd rfl Hpn | skip
        (try wp_auto)
        wp_apply wp_slice_literal (l := [pk])
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hl1, _⟩
        ipersist Hl1
        ihave #Hks := kvsIs_one pk kv $$ Hkv
        wp_apply (wp_kvsFrom _ [pk] [kv]) as %out #Hout
        · iframe #
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        iright
        iexists σ, { zOut with rev := m.hdr.revision, prev := [kv].map kvOfE }
        iframe HQ
        isplitl []
        · iapply outOwn_mk_prev _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          iexact Hout
        ipureintro
        intro hns
        rw [putIn_ns_out σ key val ign true hign hns, if_neg hnr, hrev, hfk]
        rfl
  · obtain ⟨Hne, Hnull⟩ := Herr
    rw [putRefusedAt_put_ns_prev]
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
          putArmNs Q key val ign d) $$ [Hd]
      · unfold putArmNs; iexact Hd
      icases Hy with (⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | Hy)
      · iright
        ihave R := refusalOut_keyNotFound (GoInterface.ok ei) (putArmNs Q key val ign) $$ Hri HK Hd
        iunfold putArmNs at R
        icases R with ⟨-, R⟩
        ihave ⟨%σ, HQ, %Hr⟩ := R $$ %rfl
        iexists σ, failOutM (W64 1)
        iframe HQ
        iframe Hy
        ipureintro
        intro hns
        rw [putIn_ns_out σ key val ign prev hign hns, if_pos Hr]
      · ihave R := refusalOut_dupKey (GoInterface.ok ei) (putArmNs Q key val ign) $$ Hri HK Hd
        iunfold putArmNs at R
        icases R with ⟨%Hc, -⟩
        exact absurd rfl Hc.1
      · ihave R := refusalOut_tooManyOps (GoInterface.ok ei) (putArmNs Q key val ign) $$ Hri HK Hd
        iunfold putArmNs at R
        icases R with ⟨%Hc, -⟩
        exact absurd rfl Hc.2
      · ileft
        iexact Hy

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
