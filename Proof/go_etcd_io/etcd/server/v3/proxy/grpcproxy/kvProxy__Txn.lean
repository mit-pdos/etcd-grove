/- Verify the proxy's Txn handler including the comparison invalidation loop. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Txn
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Txn
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem kvProxy.Txn.wp_proof
    (wp_convert : ∀ n, TxnRequestToOp.spec (GF := GF) (hG := hG) n)
    (wp_response : OpResponse.Txn.spec (GF := GF) (hG := hG))
    (wp_cache : kvProxy.txnToCache.spec (GF := GF) (hG := hG)) :
    kvProxy.Txn.spec (GF := GF) (hG := hG) := by
  intro p ctx q n cs ts es Q
  wp_start as ⟨#Hq, #Hcopies, Hcalls⟩
  iunfold copiesAt at Hcopies
  iunfold txnCalls at Hcalls
  icases Hcalls with ⟨%c, %g, %kv, %P, #Hcache, #Hkv, #Hg, #Hset, HP, Hdo⟩
  iunfold prometheus.metric.gaugeSetSpec at Hset
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_convert (n + 1) q cs ts es $$ [$Hpkg $Hq] as %op #Hop
  wp_apply Hdo $$ %op [$HP $Hop] as %response %err Hout
  icases Hout with (⟨%hne, HQ⟩ | ⟨%herr, Hsuccess⟩)
  · cases err
    case nil => exact absurd rfl hne
    wp_auto
    iapply HΦ
    iexists response
    iframe HQ
    ipureintro; exact .inr ⟨hne, rfl⟩
  subst err
  iunfold txnSuccess at Hsuccess
  icases Hsuccess with ⟨%ok, %resps, %I, %J, #Hok, #Hresps, HI, #Hinv, Hend, Hsize⟩
  iunfold txnAt at Hq
  icases Hq with ⟨-, %csl, %ssl, %fsl, %cps, %sps, %fps,
    #Hcf, #Hcs, #Hca, #Hsf, #Hss, #Hsa, #Hff, #Hfs, #Hfa⟩
  iunfold atEach at Hca
  icases Hca with ⟨%hc, #Hcmp⟩
  wp_auto
  wp_apply wp_response response $$ [$Hclient]
  wp_apply (nsWp_slice_range_ro (V := Loc) _ csl cps DFrac.discard _
    (fun j => iprop(∃ x : Loc, cmp_ptr ↦ x ∗ p_ptr ↦ p ∗ I j))) $$ Hcs [cmp p HI]
  · iexists _
    iframe
  · imodintro
    iintro %j %ptr %hp ⟨%x, Hptr, Hp, HI⟩ #Hin
    have hj : j < cps.length := (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨m, hm⟩ : ∃ m, cs[j]? = some m := ⟨_, List.getElem?_eq_getElem (hc ▸ hj)⟩
    ihave #Hfrozen := Hcmp $$ %j %ptr %m %hp %hm
    ihave ⟨-, #Hfields⟩ := compareFrozenAt_compareAt ptr m $$ Hfrozen
    iunfold compareAt at Hfields
    icases Hfields with ⟨%k, %e, %u, -, -, #Hk, #Hks, #He, #Hes, -⟩
    wp_auto
    wp_apply Hinv $$ %j %m %k %e %hm [$HI $Hks $Hes] as HI
    isplitr
    · ipureintro; rfl
    isplitl [Hptr Hp HI]
    · iexists ptr
      iframe
    iexact Hin
  iintro ⟨%x, -, Hp, HI⟩ -
  rw [hc]
  wp_auto
  wp_join iprop(p_ptr ↦ p ∗ resp_ptr ↦ response.txn' ∗ J)
    at (if: _ then _ else _) with [Hp r resp HI Hend] as ⟨Hp, Hresp, HJ⟩
  · cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · wp_auto
      ihave Hcalls := Hend $$ %fsl %fps HI Hff Hfs Hfa
      ihave #HCs := Hcopies $$ %false %fsl %fps
      simp only [Bool.false_eq_true, ↓reduceIte]
      ihave HC := HCs $$ Hff Hfs
      wp_apply wp_cache p fsl resps n fps es J $$ [$Hpkg $Hfs $Hfa $HC $Hcalls] as HJ
      wp_join_done
    wp_auto
    ihave Hcalls := Hend $$ %ssl %sps HI Hsf Hss Hsa
    ihave #HCs := Hcopies $$ %true %ssl %sps
    simp only [↓reduceIte]
    ihave HC := HCs $$ Hsf Hss
    wp_apply wp_cache p ssl resps n sps ts J $$ [$Hpkg $Hss $Hsa $HC $Hcalls] as HJ
    wp_join_done
  wp_apply Hsize $$ [$HJ] as %size HQ
  wp_apply Hset
  iapply HΦ
  iexists response
  iframe HQ
  ipureintro; exact .inl ⟨rfl, rfl⟩

end Perennial.EtcdGrove.grpcproxy
