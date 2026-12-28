/- Pass the first comparison and its evidence through the mutex. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.fencePair__check
public import Spec.go_etcd_io.etcd.client.v3.OpGet
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency etcd_dist
open EtcdGrove.client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem fencePair.check.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Txn : etcd_txnlin.client_Txn_dist.law (GF := GF) (hG := hG))
    (wp_Get : OpGet.spec (GF := GF) (hG := hG))
    (wp_If : fenceIfLaw (GF := GF) (hG := hG))
    (wp_Then : fenceThenLaw (GF := GF) (hG := hG))
    (wp_Commit : fenceCommitLaw (GF := GF) (hG := hG)) :
    fencePair.check.spec (GF := GF) (hG := hG) := by
  intro π cl api pair eps V Γ ci cd γ P pfx names ids side cmp key rev R resp fresh hW hp hlen hne
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hctx, #Hce, #Hkv, #Hinv, #Hpair, Hme, #Hcmp, #Hf, Hacq⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ps : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isFencePair at Hpair
  icases Hpair with ⟨%g, #Hmu⟩
  wp_auto
  wp_apply wp_Lock g _ (fencePairInv (GF := GF) names ids pfx pair) $$ [$Ps $Hmu] as ⟨Hown, Hslot⟩
  iunfold fencePairInv at Hslot
  icases Hslot with ⟨%ptr, Hptr, Hprev⟩
  wp_auto
  icases Hprev with (%Hz | ⟨%Hnz, Hslot⟩)
  · subst ptr
    wp_auto
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ own
    wp_apply wp_Unlock g _ (fencePairInv names ids pfx pair) $$ [Hown Hptr Hme Hacq own]
    · iframe Hmu Hown
      inext
      iunfold fencePairInv
      iexists own_ptr
      iframe Hptr
      iright
      isplitr
      · ipureintro; exact Hnn
      iunfold fenceSlot
      ileft
      iexists side
      iframe Hme
      iunfold savedFence
      iexists cmp, key, rev, R, resp, fresh
      iframe own Hcmp Hf Hacq
    iapply HΦ; iexact Hlt
  icases fenceSlot_take names ids pfx ptr side hne $$ [$Hslot $Hme] with ⟨Hback, %id, %Hid, Hsaved⟩
  simp only [Hnz, decide_false]
  wp_auto
  wp_apply wp_Unlock g _ (fencePairInv names ids pfx pair) $$ [Hown Hptr Hback]
  · iframe Hmu Hown
    inext
    iunfold fencePairInv
    iexists ptr
    iframe Hptr
    iright
    iframe Hback
    ipureintro; exact Hnz
  iunfold savedFence at Hsaved
  icases Hsaved with ⟨%a, %k, %c, %r, %tr, %b, Ha, #Hca, #Hfa, Haa⟩
  simp only [Hnz, decide_false]
  wp_auto
  ihave #Hnil := optsAt_nil (GF := GF)
  wp_apply wp_Get key slice.nil [] $$ [$Pc $Hnil] as %op #Hop
  · ipureintro; exact keyOp_not_panics
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_etcd_io.etcd.client.v3.Op) [op]
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_etcd_io.etcd.client.v3.Cmp) [a, cmp]
  isplitr
  · ipureintro; rfl
  iintro %csl ⟨Hcsl, -⟩
  ipersist Hcsl
  ihave #HclField := Hcl
  iunfold kvClientAt at HclField
  icases HclField with ⟨-, -, #Hfield, -⟩
  (try wp_auto)
  wp_apply (wp_Txn cl api eps V Γ ci cd) $$ [$Hlt] as %tv ⟨Hlt, %tp, %Htv, Hobj, #Hkt⟩
  · iframe #
  subst Htv
  (try wp_auto)
  wp_apply (wp_If tp eps ci cd _ a cmp k key c rev) $$ [$Hobj $Pc $Hcsl $Hca $Hcmp] as Hobj
  (try wp_auto)
  wp_apply (wp_Then tp eps ci cd _ op k key c rev) $$ [$Hobj $Pc $Hosl] as Hobj
  · iExactEq Hop; rfl
  (try wp_auto)
  wp_apply (wp_Commit api tp eps γ ci cd P hW pfx k key id (ids side) c rev r R tr resp b fresh Hid hp hlen)
    $$ [$Pc $Hlt $Hobj $Hkt $Hkv $Hinv $Hfa $Haa $Hf $Hacq] as %out %err ⟨Hlt, Herr⟩
  icases Herr with (%Hfail | ⟨%Hok, #Hfalse⟩)
  · cases err with
    | nil => contradiction
    | ok _ => wp_auto; iapply HΦ; iexact Hlt
  subst err
  wp_auto
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.etcd_dist_client
