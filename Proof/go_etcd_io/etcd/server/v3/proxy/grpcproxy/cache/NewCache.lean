/- Pair one cache reader and one LRU reader per participating thread. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.NewCache
public import Spec.k8s_io.utils.lru.New
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewIntervalTree

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
open go_etcd_io.etcd.pkg.v3.adt (intervalTree)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem NewCache.wp_proof (hl : lru.New.spec (GF := GF) (hG := hG))
    (ht : adt.NewIntervalTree.spec (GF := GF) (hG := hG)) :
    NewCache.spec (GF := GF) := by
  intro max R hR hemp
  wp_start
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hlru : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.lru $$ []
  · iPkgInit
  ihave #Hadt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.adt $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_apply hl as %l ⟨#Hl, Hls⟩
  wp_apply +noauto ht as %t Htree
  wp_pures
  wp_alloc c as Hc
  wp_auto
  iStructNamed Hc
  ipersist lru
  ipersist cachedRanges
  imod sync.init_RWMutex (cacheLockInv c (R t)) (structFieldRef cache go!"mu" c)
    $$ [compactedRev Htree] mu with Hslots
  · inext
    unfold cacheLockInv
    iexists W64 (-1)
    iframe compactedRev
    isplitr
    · ipureintro; decide
    iapply hemp t $$ Htree
  icases sync.ownRWMutex_slots_guard _ _ $$ Hslots with ⟨Hslots, #Hg⟩
  imodintro
  iapply HΦ
  unfold freshProxyCache
  iexists l, t
  iframe cachedRanges lru Hl Hg
  iunfold lru.freshReaders at Hls
  iunfold lru.freshReaders
  iapply BigSepL.bigSepL_sep_eqv.2
  iframe Hslots Hls

/-- The sharing step spends both sets of permissions at once. The two
read locks in Size can then be paid for with a single level-zero token. -/
theorem publishCache (c : Loc) (max : w64) (R : Loc → Qp → IProp GF)
    (hb : threadBound GF ≤ 2 ^ 30) :
    freshProxyCache c max R ⊢ |={⊤}=> isProxyCache c max R := by
  unfold freshProxyCache lru.freshReaders
  iintro ⟨%l, %t, #Htree, #Hptr, #Hl, #Hg, Hslots⟩
  imod threadPool.initL cacheReaderN 0
    iprop(sync.ownRWMutex (structFieldRef cache go!"mu" c) (cacheLockInv c (R t)) ∗ lru.reader l max)
    ⊤ _ (sync.threadBound_le_actualMaxReaders hb) $$ Hslots with ⟨%γ, #Hpool⟩
  imodintro
  unfold isProxyCache cacheReaders
  iexists l, t
  iframe Htree Hptr Hl Hg
  iexists γ
  iexact Hpool

end Perennial.EtcdGrove.grpcproxy
