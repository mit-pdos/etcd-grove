/-
Lean-first (no Rocq counterpart).

# The k8s library's etcd client across machines (K8-26, `notes/k8s-dist-k8-scope.md`, "K8-23 plan")

`distEtcd eps V Γ`: `New`'s client of the endpoints `eps`, each serving a member of the auth-off cluster
view `Γ` (`etcd_dist.kvClientAt`), with its update at the cluster's KV `Γ.kv` only, live
(`live := True`: `Serve.spec` takes `c.K.live`). Its `*kv` is a client of `Γ.kv` sending a write at most
once (`client.isKv`, `etcd_dist.isKv_of_kvClientAt`); a transaction is a builder over such a `*kv`.

`distEtcd_laws`: its laws, from the client's own specs over `isKv` (hypotheses, which a linking module
passes): the four `kubernetes.Client` calls' one specs (`Client.*.specV`, K8-61) at the client's view
(`K8sEtcd.view`), whose laws are `distEtcd_kvField`, `kv_rangeLaw` (from GAP-1's `kvGetFuture.law`) and
`kv_txnLaws` (from `kv.Txn`, the builder's `If`/`Then`/`Else` and `txn.Commit.spec`, which also give the
`kvTxn`/`txnIf`/`txnThen`/`txnElse` laws); `kv.Get.specO`; `Client.Endpoints`. No axiom.
`k8sClient_dist`: the client from `kvClientAt`.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.EtcdClient
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.EtcdClientInProc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Proof.go_etcd_io.etcd.client.v3.TxnPlainSpec
public import Spec.go_etcd_io.etcd.client.v3.Client__Endpoints
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
public import Spec.go_etcd_io.etcd.client.v3.kv__GetO
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__GetV
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__ListV
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticPutV
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDeleteV

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
  EtcdGrove.kubernetes Net

section dist
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The client of the auth-off cluster view `Γ` over the endpoints `eps`** (see the file header). -/
def distEtcd [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]
    (eps : List GoString) (V : client.WEnv GF) (Γ : etcd_dist.DistView) : K8sEtcd GF where
  kvs := [Γ.kv]
  live := True
  eps := eps
  handle cl := iprop((∃ api : Loc, etcd_dist.kvClientAt cl api eps V Γ) ∗ ⌜Γ.auth = false⌝)
  kvAt api := client.isKv api Γ.kv false
  txnAt tp ci cd b := iprop(∃ (addrs : List GoString) (api : Loc),
    txnObjAt tp addrs ci cd b ∗ txnKvIs tp api ∗ client.isKv api Γ.kv false)

/-- **A client's view** (`ClientView`, the `kubernetes` client's): its data without the endpoints. -/
def K8sEtcd.view (K : K8sEtcd GF) : ClientView GF := ⟨K.kvs, iprop(⌜K.live⌝), K.handle, K.kvAt, K.txnAt⟩

/-- The dist client's handle gives its `KV` field, a client of `Γ.kv` (`ClientView.kvField`). -/
theorem distEtcd_kvField [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [π : NetProtoGS] (eps : List GoString) (V : client.WEnv GF) (Γ : etcd_dist.DistView) :
    (distEtcd eps V Γ).view.kvField := by
  intro cl
  simp only [K8sEtcd.view, distEtcd]
  iintro ⟨⟨%api, #Hkc⟩, %Hauth⟩
  ihave #Hkv := etcd_dist.isKv_of_kvClientAt cl api eps V Γ Hauth $$ Hkc
  iunfold etcd_dist.kvClientAt at Hkc
  icases Hkc with ⟨-, -, #Hkf, -⟩
  iexists api
  iframe #

/-- The dist client's transaction laws (`kv_txnLaws` at its view). -/
theorem distEtcd_txnLaws [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG))
    (eps : List GoString) (V : client.WEnv GF) (Γ : etcd_dist.DistView) :
    (distEtcd eps V Γ).view.txnLaws :=
  kv_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit _ Γ.kv rfl (fun _ => rfl) (fun _ _ _ _ => rfl)

/-- **The dist client's laws** (see the file header). -/
theorem distEtcd_laws [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]
    (wp_GetV : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.Get.specV (GF := GF) (hG := hG))
    (wp_ListV : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.List.specV (GF := GF) (hG := hG))
    (wp_OptimisticPutV : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.OptimisticPut.specV (GF := GF) (hG := hG))
    (wp_OptimisticDeleteV : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.OptimisticDelete.specV (GF := GF) (hG := hG))
    (h_get : kvGetFuture.law (GF := GF) (hG := hG))
    (wp_GetO : EtcdGrove.kv.Get.specO (GF := GF) (hG := hG))
    (wp_Endpoints : EtcdGrove.Client.Endpoints.spec (GF := GF) (hG := hG))
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG))
    (eps : List GoString) (V : client.WEnv GF) (Γ : etcd_dist.DistView) :
    (distEtcd eps V Γ).Laws where
  get := by
    intro _ _ kc ci cd key opts Q h1 h2
    have h := wp_GetV kc (distEtcd eps V Γ).view ci cd key opts Q (distEtcd_kvField eps V Γ)
      (kv_rangeLaw h_get _ Γ.kv rfl (fun _ => rfl)) h1 h2
    simp only [K8sEtcd.view] at h
    iintro %Φ Hpre HΦ
    iapply h $$ [Hpre] [HΦ]
    · iexact Hpre
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    icases Hout with (Hok | ⟨%Hne, %Hce', #Hse, #Hcl, Hs⟩)
    · ileft; iexact Hok
    iright
    iframe Hse Hcl
    isplitl []
    · ipureintro; exact Hne
    isplitl []
    · ipureintro; exact Hce'
    iintro %Hk
    iapply Hs $$ %Hk.1
    ipureintro; exact Hk.2
  list := by
    intro _ _ kc ci cd pfx opts Q h1 h2 h3 h4 h5
    have h := wp_ListV kc (distEtcd eps V Γ).view ci cd pfx opts Q (distEtcd_kvField eps V Γ)
      (kv_rangeLaw h_get _ Γ.kv rfl (fun _ => rfl)) h1 h2 h3 h4 h5
    simp only [K8sEtcd.view] at h
    iintro %Φ Hpre HΦ
    iapply h $$ [Hpre] [HΦ]
    · iexact Hpre
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    icases Hout with (Hok | ⟨%Hne, %Hce', #Hse, #Hcl, Hs⟩)
    · ileft; iexact Hok
    iright
    iframe Hse Hcl
    isplitl []
    · ipureintro; exact Hne
    isplitl []
    · ipureintro; exact Hce'
    iintro %Hk
    iapply Hs $$ %Hk.1
    ipureintro; exact Hk.2
  optimisticPut := by
    intro _ _ kc ci cd key vsl val rev opts Q h1 h2 h3
    have h := wp_OptimisticPutV kc (distEtcd eps V Γ).view none ci cd key vsl val rev opts Q
      (distEtcd_kvField eps V Γ) (distEtcd_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit eps V Γ) h1
      (KVOp.inWO_none _) h2 h3
    simp only [K8sEtcd.view, distEtcd] at h ⊢
    iintro %Φ ⟨#P1, #P2, Hlt, ⟨⟨%api, #Hkc⟩, %Hauth⟩, #Hctx, #Hce, #Hv, Hau⟩ HΦ
    iapply h $$ [Hlt Hau] HΦ
    iframe P1 P2 Hlt Hau Hctx Hce Hv
    imodintro
    isplitr
    · iexists api; iexact Hkc
    ipureintro; exact Hauth
  optimisticDelete := by
    intro _ _ kc ci cd key rev opts Q h1
    have h := wp_OptimisticDeleteV kc (distEtcd eps V Γ).view ci cd key rev opts Q
      (distEtcd_kvField eps V Γ) (distEtcd_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit eps V Γ) h1
    simp only [K8sEtcd.view, distEtcd] at h ⊢
    iintro %Φ ⟨#P1, #P2, Hlt, ⟨⟨%api, #Hkc⟩, %Hauth⟩, #Hctx, #Hce, Hau⟩ HΦ
    iapply h $$ [Hlt Hau] HΦ
    iframe P1 P2 Hlt Hau Hctx Hce
    imodintro
    isplitr
    · iexists api; iexact Hkc
    ipureintro; exact Hauth
  ctxFields := by
    intro cl
    simp only [distEtcd]
    iintro ⟨⟨%api, #Hkc⟩, -⟩
    iunfold etcd_dist.kvClientAt at Hkc
    icases Hkc with ⟨#Hnc, -⟩
    iapply EtcdGrove.isNewClient_ctxOk $$ Hnc
  kvField := distEtcd_kvField eps V Γ
  kvGet := by
    intro _ api ctx cdw pk osl gs Qr hsz hg hser hss
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hopts, #Hra⟩ HΦ
    ihave #Hopts' := optsAt_res osl gs iprop(True) $$ Hopts
    ihave #Hra1 := (BigSepL.bigSepL_singleton).1 $$ Hra
    ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
    wp_apply (wp_GetO api Γ.kv none false ctx cdw pk osl gs iprop(True) Qr) $$ [$Hlt]
      as %resp %err ⟨Hlt, -, Hout⟩
    · iframe #
      isplitr
      · itrivial
      isplitl []
      · rw [hss]; iapply sortNamesIf_false
      isplitr
      · ipureintro; exact hg
      isplitr
      · imodintro
        iright
        isplitr
        · ipureintro; exact hser
        iunfold kvReadAu at Hra1
        iunfold kvAu at Hra1
        iexact Hra1
      ipureintro; exact hsz
    iapply HΦ
    iframe Hlt
    have hser' : (opGetModel pk gs).base.serializable = false := hser
    simp only [hser', Bool.false_eq_true, ↓reduceIte]
    icases Hout with (⟨%Herr, %m, %σ, Hm, #HQ, %Hs⟩ | ⟨⟨%Herr, -⟩, Hke⟩)
    · ileft
      isplitr
      · ipureintro; exact Herr
      iexists m, σ
      iframe Hm HQ
      ipureintro
      obtain ⟨hle, hsel, -, hrev, hb, -⟩ := Hs
      have hle' := kubernetes.readRev_le_of hle
      exact ⟨hsel, hrev, hle', hb⟩
    · iright
      iunfold kvErr at Hke
      icases Hke with ⟨%Hce, #Hse, #Hcl⟩
      isplitr
      · ipureintro; exact Herr
      iframe Hse Hcl
      ipureintro; exact ⟨Herr, Hce⟩
  endpoints := by
    intro cl
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, Hlt, ⟨%api, #Hkc⟩, -⟩ HΦ
    iunfold etcd_dist.kvClientAt at Hkc
    icases Hkc with ⟨#Hnc, -⟩
    ihave #Hcl' := Hnc
    iunfold isNewClient at Hcl'
    icases Hcl' with ⟨-, #Hrco, -⟩
    ihave #Heps := isNewClient_endpoints $$ Hnc
    iunfold clientEndpointsAt at Heps
    icases Heps with ⟨%esl0, #Hef, #Hes⟩
    wp_apply wp_Endpoints cl $$ [$Hlt] as %esl ⟨Hlt, %eps', Hesl, Heq⟩
    · iframe #
    ihave %Heq' := Heq $$ %esl0 %_ Hef Hes
    subst Heq'
    iapply HΦ
    iframe
  kvTxn := (distEtcd_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit eps V Γ).kvTxn
  txnIf := (distEtcd_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit eps V Γ).txnIf
  txnThen := (distEtcd_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit eps V Γ).txnThen
  txnElse := (distEtcd_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit eps V Γ).txnElse
  casCommit := by
    intro tp γk hsame ci cd b ev rev Q hb
    have hs : kvSame Γ.kv γk := hsame Γ.kv (by simp [distEtcd])
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, Hlt, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, Hau⟩ HΦ
    have hw : txnWireOf b.model = casTxn ev rev := by rw [hb, etcd_txnlin.txnWireOf_clientTxn]
    have hp : client.TxnModel.plain b.model := by rw [hb]; exact etcd_txnlin.clientTxn_plain _ _ _
    have hin : client.txnModelIn (txnWireOf b.model) := by
      rw [hw]; exact etcd_txnlin.txnModelIn_txnOf _ _ _
    have hsz : txnSizeOk (txnWireOf b.model) := by rw [hb]; exact casTxn_size ev rev
    have hro : txn.txnReadonly (casTxn ev rev) = false := by
      rw [etcd_txnlin.txnReadonly_txnOf]; rfl
    ihave Hau1 := (BigAndL.bigAndL_singleton).1 $$ Hau
    ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
    wp_apply (wp_Commit tp addrs api Γ.kv none false ci cd b Q) $$ [$Hlt Hobj Hau1]
      as %resp %err ⟨Hlt, Hout⟩
    · iframe Hobj
      iframe #
      isplitr
      · ipureintro; exact client.txnCommitPre_of_plain _ hp hin
      isplitr
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl [Hau1]
      · rw [hw]
        simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
        iright; iright; iright; ileft
        isplitr
        · ipureintro
          exact ⟨hro, txn.txnPlainK_of_plain _ (linkv.txnPlain_txnOf _ _ _)⟩
        iunfold kvOpAu1 at Hau1
        iunfold kvAu1 at Hau1
        iexact Hau1
      ipureintro; exact hsz
    iapply HΦ
    iframe Hlt
    rw [hw] at *
    simp only [hro, Bool.false_eq_true, ↓reduceIte]
    icases Hout with (⟨%Herr, %m, %σ, Hm, HQ, %Hσ, #Hrv⟩ | ⟨⟨%Herr, -⟩, #Hke, -⟩)
    · ileft
      isplitr
      · ipureintro; exact Herr
      iexists m, σ
      iframe Hm HQ
      iunfold client.txnRevLb at Hrv
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      ihave #Hrv' := kvRevLb_same Γ.kv γk hs _ $$ Hrv
      iframe Hrv'
      ipureintro
      obtain ⟨hok, hrel, hrev, -, -, hlog⟩ := Hσ
      have hl := (hlog.1 trivial).2.2.1
      refine ⟨hok, hrel, ?_⟩
      rw [hrev]
      word
    · iright
      isplitr
      · ipureintro; exact Herr
      iexact Hke

/-- **The dist client's laws, as a law** (`distEtcd_laws` over the linked specs, GAP-1's
`kvGetFuture.law` among them since K8-51; proved by `distEtcd_laws_law_holds`, `EtcdClientDistLinked.lean`),
for proofs to take as a callee. -/
abbrev distEtcd_laws.law : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]
    (eps : List GoString) (V : client.WEnv GF) (Γ : etcd_dist.DistView), (distEtcd eps V Γ).Laws

/-- **The dist client** from a KV client of the auth-off view (`etcd_dist.kvClientAt`). -/
theorem k8sClient_dist [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]
    (eps : List GoString) (V : client.WEnv GF) (Γ : etcd_dist.DistView)
    (hl : (distEtcd eps V Γ).Laws) (cl api : Loc) (hauth : Γ.auth = false) :
    etcd_dist.kvClientAt cl api eps V Γ ⊢ k8sClient (distEtcd eps V Γ) cl := by
  iintro #H
  unfold k8sClient
  isplitr
  · ipureintro; exact hl
  imodintro
  simp only [distEtcd]
  isplitr
  · iexists api; iexact H
  ipureintro; exact hauth

end dist

end k8s
end EtcdGrove
end Perennial
