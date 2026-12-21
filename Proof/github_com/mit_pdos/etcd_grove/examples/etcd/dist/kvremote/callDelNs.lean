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

set_option maxHeartbeats 800000 in
theorem callDel_ns.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_delOpts : delOpts.spec (GF := GF) (hG := hG)) :
    callDel_ns.spec (GF := GF) (hG := hG) := by
  intro cl γ Rf key e Q hAs hk hsz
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
  wp_apply wp_delOpts e as %sl #Hopts
  · iframe #
  (try wp_auto)
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Delete_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply HDel $$ %cctx %ccd %key %sl %(delOptsM e) %Q [Hlt Hau] as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · ipureintro
      exact ⟨delOptsM_ok key e, delModel_t key e, hk, KVOp.inWO_none _, hsz⟩
    · iexact Hau
  (try wp_auto)
  wp_apply Hccancel
  iunfold delOutV at Hout
  iunfold delStOk at Hout
  icases Hout with (⟨%Herr, %m, Hm, %σ, HQ, %Hσ⟩ | ⟨%Herr, -⟩)
  · subst Herr
    iunfold delRespMsgK at Hm
    icases Hm with ⟨%Hnn, %h, %psl, %ps, #Hh, #Hhf, #Hdel, -⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    iexists σ, { zOut with rev := m.hdr.revision, n := m.deleted }
    iframe HQ
    isplitl []
    · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipureintro
    intro hns hg
    rw [delIn_ns_out σ key e hk hns (goodSt_len _ hg), Hσ.1, Hσ.2.2.1]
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
