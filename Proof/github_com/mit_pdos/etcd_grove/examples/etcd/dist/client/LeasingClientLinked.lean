/-
**A new client of the cluster can run a leasing KV** (#102 item 14, 2026-12-24). Lean-first (no Rocq counterpart).

* `isLeasingEtcdClient_of_new`: a client `New` returned for endpoints of an auth-off cluster meets what `leasing.NewKV`
  asks of its client (`isLeasingEtcdClient`), over a KV that keeps the leasing library's ledger `ℓ`
  (`kmInvR γ (leaseR ℓ)`): its transactions take the ledger's right (`ledgerRight`), for the transactions `U` of the
  leasing KV's users.
* `readTxnKV_of_new`: the same client's transactions that only read, which anyone may send.

What the users' transactions must be (`U`): `leasingUserOk`, and none a single delete of a range (`hr`): for it leasing
sends a keys-only get, which etcd answers with every lease cleared (`issues/etcd-range-keys-only-lease.md`), not what
the transaction builder's contract says of a get. The session options must keep the client's own context (`hgs`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CursorWatchNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.SessionStartLinked
public import Proof.go_etcd_io.etcd.client.v3.KMGetAnswerLinked
public import Proof.go_etcd_io.etcd.client.v3.KMTxnRightLinked
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseRightKM
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseSends
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKV

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client concurrency etcd_dist leasing mvcc
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [api_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]
variable [ls_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- **The client's transactions that only read** (`kmTxnReads`), at any state of the KV: no right is needed. -/
theorem readTxnKV_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (γ : KMNames)
    (P : TxnModel → Prop) (pfx : GoString) (hγ : γ.kv = Γ.kv) (hauth : Γ.auth = false) (hP : ∀ t, P t → kmTxnReads t)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗ kmReads γ ∗
      kmReachedAt γ (W64 1) ⊢
    ∃ kv : GoInterfaceOk, clientF cl go!"KV" ↦□ GoInterface.ok kv ∗
      isEtcdTxnKVOn (EM := etcdModelOfKV γ) kv pfx P := by
  iintro ⟨#Pc, #Pctx, #Hcl, #Hnp, #Hm, #Hreads, #H1⟩
  ihave #Hce : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iapply client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl eps V Γ $$ [$Hcl $Hnp $Hm]
  ihave #Hs := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkv
  ihave #Hl := isKvL_of_kvClientAt cl api eps V Γ hauth $$ Hkv
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  rw [← hγ]
  ihave #Hright := kmTxnRight_reads γ pfx P hP $$ Hreads
  ihave #HT := isEtcdTxnKVR_of_right api γ pfx (shapeRight P) $$ [$Pc $Hs $Hl $H1 $Hright $Hce]
  iexists kvIfaceOf api
  iframe HKV
  iapply isEtcdTxnKVR_on (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx (shapeRight P) P
  iframe HT
  iintro !> %t %ht
  unfold shapeRight
  isplitl []
  · ipureintro; exact ht
  iintro %r %s
  itrivial

/-- **A new client of the cluster is one a leasing KV can be made of** (see the file header). -/
theorem isLeasingEtcdClient_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (ℓ : LeaseLedger) (U : TxnModel → Prop) (osl : GoSlice)
    (gs : List (SessionOpts → SessionOpts)) (hγ : γ.kv = Γ.kv) (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) (hne : eps ≠ [])
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (hW : γ.W = leasingLog ℓ.pfx) (hk : ∀ k ∈ ℓ.keys, LeasingDataKey ℓ.pfx k)
    (hU : ∀ u, U u → leasingUserOk u) (hr : ∀ k e, e ≠ [] → ¬ admitsDelete U k e)
    (hgs : ∀ cx : GoInterface, (sessOptsFold gs (SessionOpts.init cx)).ctx = cx) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInvR γ (leaseR ℓ) ∗ kmReachedAt γ (W64 1) ∗ sessOptsAt osl gs ⊢
    isLeasingEtcdClient (EM := etcdModelOfKV γ) cl osl ℓ.pfx
      (ledgerRight (EM := etcdModelOfKV γ) ℓ (leasingTxn ℓ.pfx U)) := by
  have hWL : ∀ l, γ.W l → LeasedUnder (fun k => ℓ.pfx <+: k) l := fun l h => by rw [hW] at h; exact h.1
  iintro ⟨#Pc, #Pio, #Pctx, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1, #Hopts⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hsn := sortNamesOk_of_init hAs $$ [$Ppb $Prpc]
  ihave #Hreads := kmReads_of_kmR γ (leaseR ℓ) $$ Hinv
  ihave #Hce : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iapply client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  -- the watcher and the session
  ihave ⟨%w, #Hwf, #Hw⟩ := cursorWatcher_of_new cl eps t V Γ γ hγ
    (leasingLog_noDup γ ℓ.pfx fun l h => by rw [hW] at h; exact h) [] hne $$ [$Pc $Hcl $Hnp $Hm $Ht $Hreads]
  ihave #HKR : kvLeaseRight (GF := GF) Γ.kv $$ []
  · rw [← hγ]
    iapply leaseR_leaseRight γ ℓ hWL ?_ $$ Hinv
    rintro op (⟨id, ttl, rfl⟩ | ⟨id, rfl⟩) σ hσ <;> rw [hW]
    · exact leasingLog_step ℓ.pfx (.leaseGrant id ttl) trivial (fun _ e => by cases e) σ hσ
    · exact leasingLog_step ℓ.pfx (.leaseRevoke id) trivial (fun _ e => by cases e) σ hσ
  ihave ⟨%cx0, #Hses⟩ := sessionStartClient_of_new cl eps (tableWEnv Γ eps t V) Γ hauth hlm hls hAs $$
    [$Pc $Pio $Pctx $Hcl $Hnp $Hm $HKR]
  ihave ⟨%cx, %cd, #Hf, #Hctx, #Hmd⟩ := isNewClient_context cl eps _ $$ Hcl
  ihave #Hses' := Hses
  iunfold sessionStartClient at Hses'
  icases Hses' with ⟨%l, #Hf0, -⟩
  ihave %hcx := typedPointsto_agree_wand _ _ _ _ _ $$ Hf0 Hf
  subst hcx
  -- the KV
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl eps _ Γ $$ [$Hcl $Hnp $Hm]
  ihave #Hs := isKv_of_kvClientAt cl api eps _ Γ hauth $$ Hkv
  ihave #Hl := isKvL_of_kvClientAt cl api eps _ Γ hauth $$ Hkv
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  rw [← hγ]
  ihave #Hright := kmTxnRight_ledger γ ℓ (leasingTxn ℓ.pfx U) [] hWL
    (fun t ht => leasingTxn_ok γ (by rw [hγ]; exact hlm) hU hr ht)
    (fun t ht σ hσ h => by rw [hW] at h ⊢; exact leasingTxn_keep hU hr ht σ hσ h) $$ Hinv
  ihave #HT := isEtcdTxnKVR_of_right api γ [] _ $$ [$Pc $Hs $Hl $H1 $Hright $Hce]
  ihave #HG := isEtcdGetKV_of_reads api γ false [] $$ [$Pc $Hs $Hreads $Hsn $Hce]
  ihave #HD := isEtcdDoKV_of_reads api γ false [] $$ [$Pc $Hs $Hreads $Hsn $Hce]
  unfold isLeasingEtcdClient isLeasingClient
  iexists kvIfaceOf api, cx, cd
  iframe HG HD HT
  isplitl []
  · iapply ledgerRight_own (EM := etcdModelOfKV γ) ℓ (leasingTxn ℓ.pfx U) hk (fun t ht => leasingTxn_mono (fun _ h => h.elim) ht)
  isplitl []; rotate_left
  · iframe Hf Hctx Hmd
  iframe HKV
  isplitl []
  · iexists w
    iframe Hwf Hw
  iexists GoInterface.ok cx, gs, cx, cd
  iframe Hses Hopts Hctx Hmd
  isplitl []
  · unfold sessionRevokeReady
    iintro !> %id #Hpermit
    iexfalso
    iexact Hpermit
  ipureintro; exact hgs _

end Perennial.EtcdGrove.etcd_dist_client
