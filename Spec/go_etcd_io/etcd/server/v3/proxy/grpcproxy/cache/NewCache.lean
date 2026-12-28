/- Tie the new LRU and reverse index to the two locks used by Size. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Size
public import Proof.go_etcd_io.etcd.pkg.v3.adt.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache NewCache)
open go_etcd_io.etcd.pkg.v3.adt (intervalTree)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

def isProxyCache (c : Loc) (max : w64) (R : Loc → Qp → IProp GF) : IProp GF :=
  iprop(∃ l t : Loc,
    c.[cache, go!"cachedRanges"] ↦□ (interface.mkOk (go.GoType.PointerType intervalTree.ty) #t : GoInterface) ∗
    c.[cache, go!"lru"] ↦□ l ∗ lru.isCache l max ∗ cacheGuard c (R t) ∗ cacheReaders c l max (R t))

/-- Before publication the owner has both mutexes' full reader permissions.
Construction is independent of the deployment's thread budget. -/
def freshProxyCache (c : Loc) (max : w64) (R : Loc → Qp → IProp GF) : IProp GF :=
  iprop(∃ l t : Loc,
    c.[cache, go!"cachedRanges"] ↦□ (interface.mkOk (go.GoType.PointerType intervalTree.ty) #t : GoInterface) ∗
    c.[cache, go!"lru"] ↦□ l ∗ lru.isCache l max ∗ cacheGuard c (R t) ∗
    lru.freshReaders iprop(sync.ownRWMutex (structFieldRef cache go!"mu" c) (cacheLockInv c (R t)) ∗
      lru.reader l max))

abbrev NewCache.spec : Prop :=
  ∀ (max : w64) (R : Loc → Qp → IProp GF) [∀ t, Fractional (R t)],
  (∀ t, adt.ownIvt t [] 1 ⊢ R t 1) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache }}
    (App (Val (@! NewCache)) (Val #max))
  {{ (c : Loc), RET #(interface.mkOk (go.GoType.PointerType cache.ty) #c : GoInterface);
      freshProxyCache c max R }}

end Perennial.EtcdGrove.grpcproxy
