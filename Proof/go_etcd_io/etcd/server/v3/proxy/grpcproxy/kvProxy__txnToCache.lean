/- Match responses against requests, updating the cache in response order. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__txnToCache
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestPut
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestDeleteRange
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestRange
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

attribute [-instance] pure_wp_slice_for_range

set_option hygiene false in
local macro "loadRequest" get:ident : tactic =>
  `(tactic| (
    iunfold requestAt at Hreq
    iunfold requestWith at Hreq
    icases Hreq with ⟨%hn, %u, %r, #Hfield, #Hwrap, #Hr⟩
    wp_auto
    simp only [hbq, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index reqs (sint.Z (W64 (j : Int))) qs DFrac.discard q hbq.1 $$ [] as -
    · iframe Hqs; ipureintro; rw [hsj]; exact hq
    wp_apply ($get q u r) $$ []
    · iframe #; ipureintro; exact hn))

set_option hygiene false in
local macro "nextResponse" : tactic =>
  `(tactic| (
    try wp_auto
    isplitr
    · ipureintro; rfl
    isplitl [Hi Hp Hreqs Hresps Hnext]
    · iexists _
      iframe
    iexact Hss))

theorem kvProxy.txnToCache.wp_proof
    (wp_put : RequestOp.GetRequestPut.specField (GF := GF) (hG := hG))
    (wp_delete : RequestOp.GetRequestDeleteRange.specField (GF := GF) (hG := hG))
    (wp_range : RequestOp.GetRequestRange.specField (GF := GF) (hG := hG)) :
    kvProxy.txnToCache.spec (GF := GF) (hG := hG) := by
  intro p reqs resps n qs ops Q
  wp_start as ⟨#Hqs, Hops, Hcopies, Hcalls⟩
  iunfold atEach at Hcopies
  icases Hcopies with ⟨-, #Hcopies⟩
  iunfold atEach at Hops
  icases Hops with ⟨%hops, #Hop⟩
  iunfold txnCacheCalls at Hcalls
  icases Hcalls with ⟨%c, %ss, %S, #Hcache, #Hss, %hlen, Hzero, #Hstep, Hdone⟩
  ihave %Hql := ownSlice_len _ _ _ $$ Hqs
  ihave %Hsl := ownSlice_len _ _ _ $$ Hss
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply (nsWp_slice_range_ro (V := Loc) _ resps ss DFrac.discard _
    (fun j => iprop(∃ k : w64, i_ptr ↦ k ∗ p_ptr ↦ p ∗
        reqs_ptr ↦ reqs ∗ resps_ptr ↦ resps ∗ S j))) $$ Hss [i p reqs resps Hzero]
  · iexists _
    iframe
  · imodintro
    iintro %j %s %hs ⟨%k, Hi, Hp, Hreqs, Hresps, HS⟩ -
    have hj : j < ss.length := (List.getElem?_eq_some_iff.1 hs).1
    obtain ⟨q, hq⟩ : ∃ q, qs[j]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨op, ho⟩ : ∃ op, ops[j]? = some op := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hreq := Hop $$ %j %q %op %hq %ho
    ihave Hcall := Hstep $$ %j %q %s %op %hq %hs %ho HS
    have hbs : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z resps.len := by
      constructor <;> word
    have hbq : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z reqs.len := by
      constructor <;> word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    wp_auto
    simp only [hbs, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index resps (sint.Z (W64 (j : Int))) ss DFrac.discard s hbs.1 $$ [] as -
    · iframe Hss; ipureintro; rw [hsj]; exact hs
    cases op
    case put o =>
      iunfold txnCacheStep at Hcall
      icases Hcall with ⟨%w, %P, #Hs, HP, Hinv⟩
      loadRequest wp_put
      iunfold putReqAt at Hr
      icases Hr with ⟨-, %ks, %vs, %key, %v, %lease, %pk, %iv, %il,
        #Hk, #Hks, -, -, -, -, -, -, %heq⟩
      subst o
      wp_auto
      wp_apply Hinv $$ %ks [$HP] as Hnext
      · iExactEq Hks; rfl
      nextResponse
    case delete o =>
      iunfold txnCacheStep at Hcall
      icases Hcall with ⟨%w, %P, #Hs, HP, Hinv⟩
      loadRequest wp_delete
      iunfold deleteReqAt at Hr
      icases Hr with ⟨-, %ks, %es, %key, %e, %pk, #Hk, #Hks, #He, #Hes, -, %heq⟩
      subst o
      wp_auto
      wp_apply Hinv $$ %ks %es [$HP] as Hnext
      · isplitr
        · iExactEq Hks; rfl
        iExactEq Hes; rfl
      nextResponse
    case get o =>
      iunfold txnCacheStep at Hcall
      icases Hcall with ⟨%w, %rr, #Hs, #Hrr, Hcopy⟩
      loadRequest wp_range
      ihave #Hread := Hcopies $$ %j %q %(.get o) %hq %ho
      iunfold copyAt at Hread
      ihave ⟨%v, %uf, #Hv, #Hu, %huf⟩ := Hread $$ %u %r Hfield Hwrap
      ihave ⟨%P, HP, Hadd⟩ := Hcopy $$ %u %r Hfield Hwrap %v %uf Hv Hu %huf
      wp_auto
      wp_apply Hadd $$ %req_ptr [$HP $req $Hv $Hr] as Hnext
      nextResponse
    case txn =>
      iunfold txnCacheStep at Hcall
      icases Hcall with ⟨%w, #Hs, Hnext⟩
      nextResponse
  iintro ⟨%k, -, -, -, -, Hend⟩ -
  wp_auto
  iapply HΦ
  iapply Hdone $$ Hend

end Perennial.EtcdGrove.grpcproxy
