/- Lean-first (no Rocq counterpart). The proof of `cacheKey` (`Spec/.../dist/client/cacheKey.lean`): `txnwork.Keys()`,
then the key at `n mod 1024`. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Keys

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove.etcd_txnlin

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem cacheKey.wp_proof (wp_Keys : Keys.spec (GF := GF) (hG := hG)) :
    cacheKey.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start as #Hpk
  wp_auto
  wp_apply wp_Keys as %ksl ⟨Hk, -⟩
  ihave %Hkl := ownSlice_len $$ Hk
  have hwl : wksL.length = 1024 := by simp [wksL]
  have hkl : ksl.len = W64 1024 := by
    have := Hkl.1; rw [hwl] at this; word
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
  iapply HΦ
  ipureintro
  exact List.mem_of_getElem? Hk_lookup

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
