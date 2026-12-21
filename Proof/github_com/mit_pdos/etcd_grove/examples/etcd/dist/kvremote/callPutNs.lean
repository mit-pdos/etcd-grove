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

set_option maxHeartbeats 800000 in
theorem callPut_ns.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_putOpts : putOpts.spec (GF := GF) (hG := hG))
    (wp_failOf : failOf.spec (GF := GF) (hG := hG)) :
    callPut_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ Rf key val ign Q hAs hk hign hsz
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
  wp_apply wp_putOpts ign as %sl #Hopts
  · iframe #
  (try wp_auto)
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Put_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply HPut $$ %cctx %ccd %key %val %sl %(putOptsM ign) %Q [Hlt Hau] as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · ipureintro
      refine ⟨putOptsM_ok key val ign, putModel_t key val ign, hk, ?_, KVOp.inWO_none _, hsz⟩
      rw [putWireOf_pfx]
      show (putWireOf (opPutModel key val (putOptsM ign))).leaseID = W64 0
      rw [putWireOf_putOpts]; rfl
    · iexact Hau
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
    iunfold putRespMsgK at Hm
    icases Hm with ⟨%Hnn, %h, %pk, #Hh, #Hhf, -⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    iexists σ, { zOut with rev := m.hdr.revision }
    iframe HQ
    isplitl []
    · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipureintro
    intro hns
    rw [putIn_ns_out σ key val ign hign hns, if_neg Hσ.2.2.2.2.2, Hσ.1]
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
        rw [putIn_ns_out σ key val ign hign hns, if_pos Hr]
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
