/- Cache.Size holds the outer read lock while calling the synchronized LRU.
   One loan supplies one reader slot from each mutex. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Defs
public import Proof.k8s_io.utils.lru.Defs
public import Perennial.Proof.sync.RWMutexThreads

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)

def cacheReaderN : Namespace := nroot .@ "grpcproxy.cache"

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

def cacheReaders (c l : Loc) (max : w64) (R : Qp → IProp GF) : IProp GF :=
  iprop(c.[cache, go!"lru"] ↦□ l ∗ ∃ γ : GName,
    threadPool.isThreadPoolL cacheReaderN 0 γ
      iprop(sync.ownRWMutex (structFieldRef cache go!"mu" c) (cacheLockInv c R) ∗ lru.reader l max))

abbrev cache.Size.spec : Prop :=
  ∀ (c l : Loc) (max : w64) (R : Qp → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache ∗
     cacheReaders c l max R ∗ levelTok 0 }}
    (App (Val (c @!! go.GoType.PointerType cache.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; levelTok 0 }}

end Perennial.EtcdGrove.grpcproxy
