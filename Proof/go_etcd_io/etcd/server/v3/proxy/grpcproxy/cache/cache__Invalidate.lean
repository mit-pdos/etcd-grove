module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.TtlResp
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Invalidate
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.StabAny
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewStringAffinePoint
public import Spec.go_etcd_io.etcd.pkg.v3.adt.NewStringAffineInterval
public import Spec.go_etcd_io.etcd.pkg.v3.adt.intervalTree__Delete
public import Spec.k8s_io.utils.lru.Cache__Remove

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem cache.Invalidate.wp_proof
    (remove : lru.Cache.Remove.spec (GF := GF) (hG := hG))
    (point : adt.NewStringAffinePoint.spec (GF := GF) (hG := hG))
    (interval : adt.NewStringAffineInterval.spec (GF := GF) (hG := hG))
    (stab : stabAny (GF := GF))
    (delete : adt.intervalTree.Delete.spec (GF := GF) (hG := hG)) :
    cache.Invalidate.spec (GF := GF) := by
  intro c max k e b d
  wp_start as ⟨Hc, #Hk, #He⟩
  iunfold isProxyCache at Hc
  icases Hc with ⟨%l, %t, #Htree, #Hptr, #Hl, #Hg, -⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hg] as ⟨Hlk, HP⟩
  iunfold cacheLockInv at HP
  icases HP with ⟨%floor, Hfloor, %hf, HI⟩
  iunfold reverseIndex at HI
  icases HI with ⟨%L, Ht, Hsets⟩
  wp_bind (If (Val #(decide (e.len = W64 0))) _ _)
  iapply (wp_wand_r (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ u : GoString,
    ivl_ptr ↦ adt.affIvl b u)))
  isplitl [ivl key endkey]
  · wp_if_destruct
    · wp_apply wp_bytes_to_string $$ [$Hk] as -
      wp_apply point
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
    · wp_apply wp_bytes_to_string $$ [$Hk] as -
      wp_apply wp_bytes_to_string $$ [$He] as -
      wp_apply interval
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
  iintro %v ⟨%hv, %u, ivl⟩
  subst v
  wp_auto
  wp_apply (stab t L b u) $$ [$Ht] as %sl %ps %es ⟨Hps, %hp, Hvals, Hback⟩

  -- LRU removal leaves each reverse-index set intact, even for stale keys.
  let I : Nat → IProp GF := fun _ => iprop((∃ prev : Loc, iv_ptr ↦ prev) ∗
    c_ptr ↦ c ∗ lentValues ps es ∗ [∗list] z ∈ L, cacheKeysAt z 1)
  wp_apply (leasehttp.wp_slice_for_range_ro (V := Loc) _ sl ps (.own 1) _ I) $$ Hps [iv c Hvals Hsets]
  · dsimp only [I]
    iframe c Hvals Hsets
    iexists _
    iexact iv
  · imodintro
    iintro %i %p %hi ⟨⟨%prev, iv⟩, c, Hvals, Hsets⟩ Hps
    have hip := (List.getElem?_eq_some_iff.mp hi).1
    have hie : i < es.length := hp.2 ▸ hip
    let z := es[i]
    have hzip : (ps.zip es)[i]? = some (p, z) :=
      List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem hie⟩
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hp.1.subset (List.getElem_mem hie))
    have hjz : L[j]? = some z := by rw [List.getElem?_eq_getElem hj, hje]
    iunfold lentValues at Hvals
    icases (BigSepL.bigSepL_lookup_acc hzip).1 $$ Hvals with ⟨Hpv, Hvals⟩
    icases (BigSepL.bigSepL_lookup_acc hjz).1 $$ Hsets with ⟨Hz, Hsets⟩
    iunfold cacheKeysAt at Hz
    icases Hz with ⟨%m, %keys, %hkey, Hm⟩
    wp_auto
    ihave Hvals := Hvals $$ Hpv
    have hset : (ps.zip es).set i (p, z) = ps.zip es := by
      obtain ⟨h, heq⟩ := List.getElem?_eq_some_iff.mp hzip
      rw [← heq]
      exact List.set_getElem_self h
    rw [hset, hkey]
    wp_auto
    wp_func_lits
    iapply wp_map_for_range (fun (_ : List GoString) (_ : Int) =>
      iprop(c_ptr ↦ c ∗ ∃ last : GoString, key_ptr ↦ last)) $$ Hm
    iintro %ks -
    isplitl [c key]
    · iframe c
      iexists _
      iexact key
    isplitr
    · imodintro
      iintro %n %x %v - ⟨c, %last, key⟩
      wp_auto
      wp_apply (remove l max x) $$ [$Hl]
      unfold forMapPostcondition
      iright
      ileft
      isplitr
      · ipureintro; rfl
      iframe c
      iexists _
      iexact key
    iintro ⟨c, -⟩ Hm
    ihave Hsets := Hsets $$ %z [Hm]
    · iunfold cacheKeysAt
      iexists m, keys
      iframe Hm
      ipureintro; exact hkey
    have hsetL : L.set j z = L := by
      change L.set j es[i] = L
      rw [← hje]
      exact List.set_getElem_self hj
    rw [hsetL]
    dsimp only [I]
    unfold lentValues
    iframe c Hsets Hps Hvals
    isplitr
    · ipureintro; rfl
    iexists p
    iexact iv
  · iintro ⟨-, c, Hvals, Hsets⟩ -
    -- Return the lent entries before deleting the exact queried interval.
    ihave Ht := Hback $$ Hvals
    wp_auto
    wp_apply (delete t L b u) $$ [$Ht] as ⟨%L', %hd, Ht⟩
    ihave HI := reverseIndex_of_delete t L L' b u hd $$ [$Ht $Hsets]
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hfloor HI]
    · inext
      iunfold cacheLockInv
      iexists floor
      iframe Hfloor HI
      ipureintro; exact hf
    iapply HΦ
    itrivial

end Perennial.EtcdGrove.grpcproxy
