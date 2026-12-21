/- In waitDeletes a watch only wakes the loop. The next Get checks the queue.
Read event fields and the close error without needing a history of deletions. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.QueueGet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkDefs
public import Spec.go_etcd_io.etcd.client.v3.concurrency.waitDelete
public import Spec.go_etcd_io.etcd.client.v3.concurrency.waitDeletes

@[expose] public section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client concurrency etcdstart
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem waitWatch_of_kvWatcherW (w : Loc) (γ : KMNames) (key : GoString) (rev : w64)
    (hrev : 1 ≤ sint.Z rev) (hsize : key.length ≤ 2 ^ 30) :
    kvWatcherW (GF := GF) w γ.kv ∗ kmInv γ ⊢ waitWatch (watcherIfaceOf w) key rev iprop(True) := by
  iintro ⟨#Hw, #Hinv⟩
  iunfold waitWatch
  iintro !> %ctx %cs %sl %Φ !> ⟨#Hctx, #Hmd, #Hopts⟩ HΦ
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γ.ch) with #H0
  ihave #Hau := km_read_au γ [] $$ [$Hinv $H0]
  ihave #Hmd' := Hmd
  iunfold metadata.outgoingCtxOkC at Hmd'
  icases Hmd' with ⟨%om, #Hom⟩
  iunfold kvWatcherW at Hw
  ihave #HW := Hw $$ %ctx %cs %om %key %sl %([withRevM rev] : List (OpFull → OpFull)) %rev %(kmSeenQ γ [])
  iapply HW $$ [] [HΦ]
  · isplitr
    · iapply EtcdGrove.context.watchCtx_of_isContext; isplitl [] <;> iassumption
    iframe #
    isplitr
    · ipureintro
      obtain ⟨Hw1, Hw2, -, -⟩ := keyWatch_opts key rev
      exact ⟨OpFull.isRangeWatchP_of Hw1, Hw2, hrev, watchSizeOk_keyWatch rev hsize⟩
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    iexact Hau
  inext
  iintro %ch %γw ⟨#Hs, Hc, -⟩
  iapply HΦ
  iexists watchStateElemPD γ.kv γw (opWatchModel key [withRevM rev]).watchNorm (kmSeenQ γ []) iprop(True)
  iframe Hs Hc
  iintro !> %i %v HP
  iunfold watchStateElemPD at HP
  icases HP with ⟨%r, %σ, %c, %c', Hr, #HQ, -, -, Hsok, -, -⟩
  iunfold respAtP at Hr
  iunfold respAt at Hr
  icases Hr with ⟨⟨#Hevs, -⟩, -⟩
  iunfold watchStateRespOkP at Hsok
  icases Hsok with ⟨#Hok, -⟩
  iunfold waitEvent
  iexists r.events
  iframe Hevs
  isplitr
  · iapply stateOkD_closeErr (opWatchModel key [withRevM rev]).watchNorm (kmSeenQ γ []) c c' v r
    iunfold stateOkD
    iexists σ
    iframe HQ Hok
  iintro !> %j %e %_ %_
  itrivial

/-- Only the final Get has to establish the absence of older contenders. -/
def queueClient (γ : KMNames) (cl : Loc) (pfx : GoString) : IProp GF :=
  iprop(∃ (kv : GoInterfaceOk) (w : Loc),
    clientKVAddr cl ↦□ GoInterface.ok kv ∗ isQueueKV (EM := etcdModelOfKV γ) kv pfx ∗
    clientWatcherAddr cl ↦□ GoInterface.ok (watcherIfaceOf w) ∗ kvWatcherW w γ.kv ∗ kmInv γ)

instance queueClient_persistent (γ : KMNames) (cl : Loc) (pfx : GoString) :
    Persistent (queueClient (GF := GF) γ cl pfx) := by
  unfold queueClient; infer_instance

theorem queueClient_kv (γ : KMNames) (cl : Loc) (pfx : GoString) :
    queueClient (GF := GF) γ cl pfx ⊢ ∃ kv : GoInterfaceOk,
      clientKVAddr cl ↦□ GoInterface.ok kv ∗ isQueueKV (EM := etcdModelOfKV γ) kv pfx := by
  unfold queueClient
  iintro ⟨%kv, %w, #Hkv, #Hget, -⟩
  iexists kv
  iframe Hkv Hget

variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem waitDelete_retry (wp_wait : waitDelete.onWatch (GF := GF) (hG := hG)) (γ : KMNames) :
    waitDelete.retry (GF := GF) (hG := hG) (queueClient γ) := by
  intro ctx cs cl pfx key rev
  iintro %Φ ⟨#Hp, #Hcl, #Hctx, #Hmd, #Hcc, %Hreq⟩ HΦ
  iunfold queueClient at Hcl
  icases Hcl with ⟨%kv, %w, -, -, #Hwf, #Hw, #Hinv⟩
  ihave #Hww := waitWatch_of_kvWatcherW w γ key rev Hreq.2.1 Hreq.2.2 $$ [$Hw $Hinv]
  iapply (wp_wait ctx cs cl (watcherIfaceOf w) key rev iprop(True)) $$ [] [HΦ]
  · iframe #
  inext
  iintro %err -
  iapply HΦ; itrivial

end Perennial.EtcdGrove.etcd_dist_client
