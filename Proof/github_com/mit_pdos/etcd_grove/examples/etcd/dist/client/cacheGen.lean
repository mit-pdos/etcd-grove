/- Lean-first (no Rocq counterpart). The proof of `cacheGen` (`Spec/.../dist/client/cacheGen.lean`): the closure
reads `w` (read-only once the closure is built); a writer's input is a Put of `txnwork.Keys()[n % 1024]` and
`txnwork.Vals()[n / 1024 % 8]` (`cachePutM k v`: `genIn_cachePut`, `cacheG_put`), a reader's a get of
`cacheKey`'s key (`cacheRangeM k`: `genIn_cacheRange`); both inputs' slices are nil (`inOwn_cacheLeaf`). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Keys
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Vals
public import Perennial.Proof.github_com.goose_lang.primitive.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net EtcdGrove.etcd_txnlin
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxHeartbeats 1600000 in
theorem cacheGen.wp_proof (wp_Keys : Keys.spec (GF := GF) (hG := hG))
    (wp_Vals : Vals.spec (GF := GF) (hG := hG))
    (wp_cacheKey : cacheKey.spec (GF := GF) (hG := hG)) :
    cacheGen.spec (GF := GF) (hG := hG) := by
  intro w hw
  wp_start as #Hpk
  wp_alloc_auto
  wp_pures
  wp_alloc_auto
  ipersist w
  wp_auto
  iapply HΦ
  iunfold perclient.genSpecId
  iintro %id
  imodintro
  iintro %Φ' %Hid HΦ'
  wp_auto
  wp_if_destruct
  · -- a writer: a Put of a key of `Keys()` and a value of `Vals()`
    wp_apply wp_Keys as %ksl ⟨Hk, -⟩
    wp_apply wp_Vals as %vsl ⟨Hv, -⟩
    wp_apply github_com.goose_lang.primitive.wp_RandomUint64 as %n _
    ihave %Hkl := ownSlice_len $$ Hk
    ihave %Hvl := ownSlice_len $$ Hv
    have hwl : wksL.length = 1024 := by simp [wksL]
    have hvl : valsL.length = 8 := by simp [valsL]
    have hkl : ksl.len = W64 1024 := by
      have := Hkl.1; rw [hwl] at this; word
    have hvl' : vsl.len = W64 8 := by
      have := Hvl.1; rw [hvl] at this; word
    (try wp_auto)
    rw [hkl]
    simp only [show ¬ uint.Z (W64 1024) = 0 from by decide, ↓reduceIte]
    (try wp_auto)
    have hk3 : 0 ≤ sint.Z (n % W64 1024) ∧ sint.Z (n % W64 1024) < sint.Z ksl.len := by
      rw [hkl]; constructor <;> word
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk3)]
    list_elem wksL (sint.Z (n % W64 1024)).toNat as k
    wp_apply wp_load_slice_index _ _ wksL _ k hk3.1 $$ [Hk] as Hk
    · iframe; ipureintro; exact Hk_lookup
    (try wp_auto)
    rw [hkl]
    simp only [show ¬ uint.Z (W64 1024) = 0 from by decide, ↓reduceIte]
    (try wp_auto)
    rw [hvl']
    simp only [show ¬ uint.Z (W64 8) = 0 from by decide, ↓reduceIte]
    (try wp_auto)
    have hv3 : 0 ≤ sint.Z (n / W64 1024 % W64 8) ∧ sint.Z (n / W64 1024 % W64 8) < sint.Z vsl.len := by
      rw [hvl']; constructor <;> word
    rw [ite_eq_left_of_eq_true _ _ (eq_true hv3)]
    list_elem valsL (sint.Z (n / W64 1024 % W64 8)).toNat as v
    wp_apply wp_load_slice_index _ _ valsL _ v hv3.1 $$ [Hv] as Hv
    · iframe; ipureintro; exact Hv_lookup
    (try wp_auto)
    iapply HΦ'
    imodintro
    unfold cacheInOk
    iexists _, cachePutM k v
    isplitr
    · ipureintro
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
      exact ⟨rfl, genIn_cachePut (List.mem_of_getElem? Hk_lookup) (List.mem_of_getElem? Hv_lookup),
        cacheG_put⟩
    · iapply (inOwn_cacheLeaf _ _ ?_ ?_ ?_ ?_ ?_) <;> rfl
  · -- a reader: a get of `cacheKey`'s key
    wp_apply github_com.goose_lang.primitive.wp_RandomUint64 as %n _
    wp_apply wp_cacheKey n as %k %Hk
    (try wp_auto)
    iapply HΦ'
    imodintro
    unfold cacheInOk
    iexists _, cacheRangeM k
    isplitr
    · ipureintro
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by word))]
      exact ⟨rfl, genIn_cacheRange Hk, k, rfl⟩
    · iapply (inOwn_cacheLeaf _ _ ?_ ?_ ?_ ?_ ?_) <;> rfl

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
