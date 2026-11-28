/-
Lean-first (no Rocq counterpart).

# The k8s library's etcd client across machines (K8-26, `notes/k8s-dist-k8-scope.md`, "K8-23 plan")

`distEtcd eps V Γ`: `New`'s client of the endpoints `eps`, each serving a member of the auth-off cluster
view `Γ` (`etcd_dist.kvClientAt`), with its update at the cluster's KV `Γ.kv` only, live
(`live := True`: `Serve.spec` takes `c.K.live`). Its `*kv` is a client of `Γ.kv` sending a write at most
once (`client.isKv`, `etcd_dist.isKv_of_kvClientAt`); a transaction is a builder over such a `*kv`.

`distEtcd_laws`: its laws, from the client's own specs over `isKv` (hypotheses, which a linking module
passes): the four `kubernetes.Client` calls' `specKv`, whose `Get`/`List` rest on GAP-1's
`kvGetFuture.law`; `kv.Get.specO`; `kv.Txn`, the builder's `If`/`Then`/`Else` and `txn.Commit.spec`;
`Client.Endpoints`. No axiom. `k8sClient_dist`: the client from `kvClientAt`.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.EtcdClient
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.EtcdClientInProc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Proof.go_etcd_io.etcd.client.v3.TxnPlainSpec
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvDefs
public import Spec.go_etcd_io.etcd.client.v3.Client__Endpoints
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
public import Spec.go_etcd_io.etcd.client.v3.kv__GetO
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__GetKv
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__ListKv
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticPutKv
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDeleteKv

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

/-- The client's `KV` field is a client of `Γ.kv` (`kvClientIs`). -/
theorem kvClientIs_of_dist [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : client.WEnv GF)
    (Γ : etcd_dist.DistView) (hauth : Γ.auth = false) :
    etcd_dist.kvClientAt cl api eps V Γ ⊢ kvClientIs cl Γ.kv := by
  iintro #H
  ihave #Hkv := etcd_dist.isKv_of_kvClientAt cl api eps V Γ hauth $$ H
  iunfold etcd_dist.kvClientAt at H
  icases H with ⟨-, -, #Hkf, -⟩
  unfold kvClientIs
  iexists api
  iframe #

/-- **The dist client's laws** (see the file header). -/
theorem distEtcd_laws [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]
    (wp_GetKv : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.Get.specKv (GF := GF) (hG := hG))
    (wp_ListKv : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.List.specKv (GF := GF) (hG := hG))
    (wp_OptimisticPutKv : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.OptimisticPut.specKv (GF := GF) (hG := hG))
    (wp_OptimisticDeleteKv : ∀ [go_etcd_io.etcd.client.v3.kubernetes.Assumptions],
      kubernetes.Client.OptimisticDelete.specKv (GF := GF) (hG := hG))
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
    simp only [distEtcd]
    iintro %Φ ⟨#P1, #P2, Hlt, ⟨⟨%api, #Hkc⟩, %Hauth⟩, #Hctx, #Hce, Hau⟩ HΦ
    ihave #Hki := kvClientIs_of_dist kc.Client' api eps V Γ Hauth $$ Hkc
    iapply (wp_GetKv kc Γ.kv ci cd key opts Q h1 h2) $$ [Hlt Hau] [HΦ]
    · iframe Hlt
      iframe #
      iintro %R %m
      imod Hau $$ %R %m with #Hau
      imodintro
      imodintro
      iapply (BigAndL.bigAndL_singleton).1 $$ Hau
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    icases Hout with (Hok | ⟨%Herr, %Hce', #Hse, #Hcl, Hs⟩)
    · ileft; iexact Hok
    iright
    iframe #
    isplitr
    · ipureintro; exact Herr
    isplitr
    · ipureintro; exact Hce'
    iintro %Hk
    iapply Hs
    ipureintro; exact Hk.1
  list := by
    intro _ _ kc ci cd pfx opts Q h1 h2 h3 h4 h5
    simp only [distEtcd]
    iintro %Φ ⟨#P1, #P2, Hlt, ⟨⟨%api, #Hkc⟩, %Hauth⟩, #Hctx, #Hce, Hau⟩ HΦ
    ihave #Hki := kvClientIs_of_dist kc.Client' api eps V Γ Hauth $$ Hkc
    iapply (wp_ListKv kc Γ.kv ci cd pfx opts Q h1 h2 h3 h4 h5) $$ [Hlt Hau] [HΦ]
    · iframe Hlt
      iframe #
      iintro %R
      imod Hau $$ %R with #Hau
      imodintro
      imodintro
      iapply (BigAndL.bigAndL_singleton).1 $$ Hau
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    icases Hout with (Hok | ⟨%Herr, %Hce', #Hse, #Hcl, Hs⟩)
    · ileft; iexact Hok
    iright
    iframe #
    isplitr
    · ipureintro; exact Herr
    isplitr
    · ipureintro; exact Hce'
    iintro %Hk
    iapply Hs
    ipureintro; exact Hk.1
  optimisticPut := by
    intro _ _ kc ci cd key vsl val rev opts Q h1 h2 h3
    simp only [distEtcd]
    iintro %Φ ⟨#P1, #P2, Hlt, ⟨⟨%api, #Hkc⟩, %Hauth⟩, #Hctx, #Hce, #Hv, Hau⟩ HΦ
    ihave #Hki := kvClientIs_of_dist kc.Client' api eps V Γ Hauth $$ Hkc
    iapply (wp_OptimisticPutKv kc Γ.kv ci cd key vsl val rev opts Q h1 h2 h3) $$ [Hlt Hau] [HΦ]
    · iframe Hlt
      iframe #
      iapply (BigAndL.bigAndL_singleton).1 $$ Hau
    · iexact HΦ
  optimisticDelete := by
    intro _ _ kc ci cd key rev opts Q h1
    simp only [distEtcd]
    iintro %Φ ⟨#P1, #P2, Hlt, ⟨⟨%api, #Hkc⟩, %Hauth⟩, #Hctx, #Hce, Hau⟩ HΦ
    ihave #Hki := kvClientIs_of_dist kc.Client' api eps V Γ Hauth $$ Hkc
    iapply (wp_OptimisticDeleteKv kc Γ.kv ci cd key rev opts Q h1) $$ [Hlt Hau] [HΦ]
    · iframe Hlt
      iframe #
      iapply (BigAndL.bigAndL_singleton).1 $$ Hau
    · iexact HΦ
  ctxFields := by
    intro cl
    simp only [distEtcd]
    iintro ⟨⟨%api, #Hkc⟩, -⟩
    iunfold etcd_dist.kvClientAt at Hkc
    icases Hkc with ⟨#Hnc, -⟩
    iapply EtcdGrove.isNewClient_ctxOk $$ Hnc
  kvField := by
    intro cl
    simp only [distEtcd]
    iintro ⟨⟨%api, #Hkc⟩, %Hauth⟩
    ihave #Hkv := etcd_dist.isKv_of_kvClientAt cl api eps V Γ Hauth $$ Hkc
    iunfold etcd_dist.kvClientAt at Hkc
    icases Hkc with ⟨-, -, #Hkf, -⟩
    iexists api
    iframe #
  kvGet := by
    intro _ api ctx cdw pk osl gs Qr hsz hg hser hss
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hopts, #Hra⟩ HΦ
    ihave #Hopts' := optsAt_res osl gs iprop(True) $$ Hopts
    ihave #Hra1 := (BigSepL.bigSepL_singleton).1 $$ Hra
    wp_apply (wp_GetO api Γ.kv false ctx cdw pk osl gs iprop(True) Qr) $$ [$Hlt]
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
  kvTxn := by
    intro cl api ci cd
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, -, #Hkvf, #Hkv, #Hctx, #Hce⟩ HΦ
    ihave #Hkv' := Hkv
    iunfold client.isKv at Hkv'
    icases Hkv' with ⟨%addrs, #Hobj, -⟩
    wp_apply (wp_Txn api addrs ci cd) as %t ⟨%tp, %Ht, Hto, #Hkt⟩
    · iframe #
    iapply HΦ
    iexists tp
    isplitr
    · ipureintro; exact Ht
    iexists addrs, api
    iframe Hto
    iframe #
  txnIf := by
    intro tp ci cd b sl cs
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, #Hcs, %Hb⟩ HΦ
    wp_apply (wp_If tp addrs ci cd b sl cs) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iexists addrs, api
    iframe Hobj
    iframe #
  txnThen := by
    intro tp ci cd b sl os ops
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Then.spec_plain wp_Then) tp addrs ci cd b sl os ops) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iexists addrs, api
    iframe Hobj
    iframe #
  txnElse := by
    intro tp ci cd b sl os ops
    simp only [distEtcd]
    iintro %Φ ⟨#Pc, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Else.spec_plain wp_Else) tp addrs ci cd b sl os ops) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iexists addrs, api
    iframe Hobj
    iframe #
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
    wp_apply (wp_Commit tp addrs api Γ.kv false ci cd b Q) $$ [$Hlt Hobj Hau1]
      as %resp %err ⟨Hlt, Hout⟩
    · iframe Hobj
      iframe #
      isplitr
      · ipureintro; exact ⟨hp, hin⟩
      isplitl [Hau1]
      · rw [hw]
        simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
        iright; iright
        isplitr
        · ipureintro
          exact ⟨hro, linkv.txnPlain_txnOf _ _ _, etcd_txnlin.txnNoZeroEnd_txnOf _ _ _⟩
        iunfold kvOpAu1 at Hau1
        iunfold kvAu1 at Hau1
        iexact Hau1
      ipureintro; exact hsz
    iapply HΦ
    iframe Hlt
    rw [hw] at *
    simp only [hro, Bool.false_eq_true, ↓reduceIte]
    icases Hout with (⟨%Herr, %m, %σ, Hm, HQ, %Hσ, #Hrv⟩ | ⟨⟨%Herr, -⟩, #Hke⟩)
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
      have hl := (hlog trivial).2.2.1
      refine ⟨hok, hrel, ?_⟩
      rw [hrev]
      word
    · iright
      isplitr
      · ipureintro; exact Herr
      iexact Hke

/-- **The dist client's laws, as a law** over GAP-1's `kvGetFuture.law` (`distEtcd_laws` over the linked
specs; proved by `distEtcd_laws_law_holds`, `EtcdClientDistLinked.lean`), for proofs to take as a callee. -/
abbrev distEtcd_laws.law : Prop :=
  kubernetes.kvGetFuture.law (GF := GF) (hG := hG) →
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
