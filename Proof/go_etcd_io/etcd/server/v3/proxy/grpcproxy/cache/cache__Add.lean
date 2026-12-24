module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Add
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewStringAffinePoint
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewStringAffineInterval
public import Spec.go_etcd_io.etcd.pkg.v3.adt.intervalTree__Find
public import Spec.go_etcd_io.etcd.pkg.v3.adt.intervalTree__Insert
public import Spec.k8s_io.utils.lru.Cache__Add
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.TreeBound

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
open go_etcd_io.etcd.pkg.v3.adt (intervalTree IntervalValue)
open go_etcd_io.etcd.api.v3.etcdserverpb (RangeResponse)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem cache.Add.wp_proof (hkey : cache.keyFunc.spec (GF := GF))
    (hadd : lru.Cache.Add.spec (GF := GF) (hG := hG))
    (hpt : adt.NewStringAffinePoint.spec (GF := GF) (hG := hG))
    (hiv : adt.NewStringAffineInterval.spec (GF := GF) (hG := hG))
    (hfind : adt.intervalTree.Find.spec (GF := GF) (hG := hG))
    (hins : adt.intervalTree.Insert.spec (GF := GF) (hG := hG)) :
    cache.Add.spec (GF := GF) := by
  intro c max req resp r hpos hmax hsz
  wp_start as ⟨Hc, #Hr⟩
  iunfold isProxyCache at Hc
  icases Hc with ⟨%l, %t, #Htree, #Hptr, #Hl, #Hg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hlru : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.lru $$ []
  · iPkgInit
  ihave #Hadt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.adt $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  wp_apply (hkey req r hsz) $$ [$Hr]
  iunfold rangeReqRoC at Hr
  icases Hr with ⟨-, #Hcells, -⟩
  iunfold rangeReqCells at Hcells
  icases Hcells with ⟨%ks, %es, #Hfields, #Hks, #Hes⟩
  iunfold rangeReqFields at Hfields
  icases Hfields with ⟨#Hk, #He, -, #Hrev, -⟩
  wp_apply +noauto sync.RWMutex.wp_Lock_guard $$ [$Hg] as ⟨Hlk, HP⟩
  wp_auto_lc 1
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HP with HP
  iunfold cacheLockInv at HP
  icases HP with ⟨%floor, Hfloor, %hf, HI⟩
  wp_auto
  wp_join iprop(key_ptr ↦ (rangeReqEnc r : GoString) ∗ c_ptr ↦ c) at next with [key c resp] as ⟨key, c⟩
  · wp_if_destruct
    · wp_apply (hadd l max (rangeReqEnc r) _ hpos hmax) $$ [$Hl]
      iframe key c; itrivial
    · iframe key c
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hfloor HI]
    · inext; unfold cacheLockInv; iexists floor; iframe Hfloor HI; ipureintro; exact hf
    iapply HΦ
    itrivial
  wp_join iprop(∃ b e : GoString, ivl_ptr ↦ adt.affIvl b e) at next with [req ivl] as ⟨%b, %e, ivl⟩
  · wp_if_destruct
    rotate_left
    · wp_apply wp_bytes_to_string ks r.key DFrac.discard $$ [$Hks] as -
      wp_apply wp_bytes_to_string es r.rangeEnd DFrac.discard $$ [$Hes] as -
      wp_apply hiv r.key r.rangeEnd
      isplitr
      · ipureintro; rfl
      iexists r.key, r.rangeEnd
      iframe ivl
    · wp_apply wp_bytes_to_string ks r.key DFrac.discard $$ [$Hks] as -
      wp_apply hpt r.key
      isplitr
      · ipureintro; rfl
      iexists r.key, (r.key ++ go!"\x00")
      iframe ivl
  iunfold reverseIndex at HI
  icases HI with ⟨%L, Hivt, Hsets⟩
  (try wp_auto)
  wp_apply hfind $$ [$Hivt] as %p Hp
  icases Hp with (⟨%z, %hz, %hne, Hp, Hback⟩ | ⟨%hn, Hivt⟩)
  · obtain ⟨hmem, heq⟩ := hz
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
    icases (BigSepL.bigSepL_lookup_acc_impl hi) $$ Hsets with ⟨Hz, Hsets⟩
    iunfold cacheKeysAt at Hz
    icases Hz with ⟨%m, %keys, %hv, Hm⟩
    rw [_root_.decide_eq_false hne]
    wp_auto
    rw [hv]
    wp_auto
    wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string) $$ Hm as Hm
    ihave Hivt := Hback $$ Hp
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hfloor Hivt Hsets Hm]
    · inext
      unfold cacheLockInv reverseIndex
      iexists floor
      iframe Hfloor
      isplitr
      · ipureintro; exact hf
      iexists L
      iframe Hivt
      iapply Hsets
      · imodintro
        iintro %_ %_ - - H
        iexact H
      unfold cacheKeysAt
      iexists m, _
      iframe Hm
      ipureintro; exact hv
    iapply HΦ
    itrivial
  · obtain ⟨rfl, -⟩ := hn
    wp_auto
    wp_apply (wp_map_make1 (K := GoString) (V := Unit)) as %m Hm
    wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string) $$ Hm as Hm
    ihave %hb := ownIvt_insert_bound t L $$ Hivt
    wp_apply hins $$ [$Hivt] as Hivt
    · ipureintro; exact hb
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hfloor Hivt Hsets Hm]
    · inext
      unfold cacheLockInv reverseIndex
      iexists floor
      iframe Hfloor
      isplitr
      · ipureintro; exact hf
      iexists _
      iframe Hivt
      iapply cacheKeysAt_insert
      iframe Hsets
      unfold cacheKeysAt
      iexists m, _
      iframe Hm
      ipureintro; rfl
    iapply HΦ
    itrivial

end Perennial.EtcdGrove.grpcproxy
