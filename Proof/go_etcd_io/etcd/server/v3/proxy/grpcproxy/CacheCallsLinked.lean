/- Supply the proxy's cache calls from the initialized LRU and reverse index.
   Size borrows the handler's thread token for both read locks. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardServeLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Link
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Add
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Invalidate
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache NewCache)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

def cacheIfaceOf (c : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType cache.ty, #c⟩

theorem cacheCalls_of_isProxyCache
    (hadd : cache.Add.spec (GF := GF)) (hinv : cache.Invalidate.spec (GF := GF))
    (c : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache ∗
      isProxyCache c (W64 2048) reverseIndex ⊢ cacheCalls (cacheIfaceOf c) := by
  haveI : Persistent (isProxyCache (GF := GF) c (W64 2048) reverseIndex) := by
    unfold isProxyCache cacheReaders
    infer_instance
  iintro ⟨#Hpkg, #Hc⟩
  ihave #Hfields := Hc
  iunfold isProxyCache at Hfields
  icases Hfields with ⟨%l, %t, -, -, -, #Hg, #Hr⟩
  ihave #Hsize :
      ({{ levelTok 0 }}
        (App (Val (c @!! go.GoType.PointerType cache.ty @!! go!"Size")) (Val #()))
        {{ (n : w64), RET #n; levelTok 0 }}) $$ []
  · iintro !> %K Ht HK
    iapply (cache.wp_Size c l (W64 2048) (reverseIndex t)) $$ [$Hpkg $Hr $Ht] HK
  unfold cacheCalls cacheIfaceOf
  isplitr
  · unfold txnInvalidator
    imodintro
    isplitr
    · iintro %k %e %key %last !> %K ⟨Hk, He⟩ HK
      iapply (hinv c (W64 2048) k e key last) $$ [$Hpkg $Hc $Hk $He] HK
    imodintro
    iExactEq Hsize; rfl
  isplitr
  · iintro !> %r -
    unfold rangeCacheCalls
    iexists iprop(True), iprop(True)
    isplitr
    · itrivial
    isplitr
    · iintro %q %l' %m !> %K ⟨-, %hsz, Hq, -⟩ HK
      let a := {r with serializable := true}
      imod rangeReqDecC_freeze q a ⊤ $$ [Hq] with ⟨Hro, -⟩
      · iExactEq Hq; rfl
      iapply (hadd c (W64 2048) q l' a (by decide) (by decide) hsz) $$ [$Hpkg $Hc Hro] HK
      iExactEq Hro; rfl
    iintro !> %K ⟨-, Ht⟩ HK
    iapply Hsize $$ Ht HK
  iintro !> %rev
  unfold compactCacheCalls
  iexists iprop(True), iprop(True)
  isplitr
  · itrivial
  isplitr
  · iintro !> %K - HK
    iapply (cache.wp_Compact c rev (reverseIndex t)) $$ [$Hpkg $Hg] HK
  iintro !> %K ⟨-, Ht⟩ HK
  iapply Hsize $$ Ht HK

theorem wp_NewCache_calls
    (hadd : cache.Add.spec (GF := GF)) (hinv : cache.Invalidate.spec (GF := GF))
    (ht : threadBound GF ≤ 2 ^ 30) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache }}
      (App (Val (@! NewCache)) (Val #(W64 2048)))
    {{ (cache : GoInterfaceOk), RET #(GoInterface.ok cache); cacheCalls cache }} := by
  haveI : ∀ t, Fractional (reverseIndex (GF := GF) t) :=
    reverseIndex_fractional adt.wp_ownIvt_split
  wp_start_folded
  iapply wp_fupd
  iapply (wp_NewCache (W64 2048) reverseIndex reverseIndex_empty) $$ Hpkg
  inext
  iintro %c Hfresh
  imod publishCache c (W64 2048) reverseIndex ht $$ Hfresh with Hc
  imodintro
  rw [show (interface.mkOk (go.GoType.PointerType cache.ty) #c : GoInterface) =
    GoInterface.ok (cacheIfaceOf c) from rfl]
  iapply HΦ $$ %(cacheIfaceOf c)
  iapply cacheCalls_of_isProxyCache hadd hinv c $$ [$Hpkg $Hc]

end Perennial.EtcdGrove.grpcproxy
