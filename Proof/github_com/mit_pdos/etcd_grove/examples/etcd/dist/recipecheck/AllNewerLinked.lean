/- The writer checks every ModRevision in the returned reader slice. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Base
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcd
public import Proof.google_golang_org.grpc.mem.SliceLoop

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem allNewer.wp_proof (sl : GoSlice) (m : KvMap) (s : List EtcdKv) (before : w64)
    (hlen : sint.Z sl.len = s.length) (hmod : ∀ v ∈ s, sint.Z before < sint.Z v.modRev) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ sl ↦*□ (m.map Prod.snd) ∗ kvValsAt m s }}
    (App (App (Val (@! allNewer)) (Val #sl)) (Val #before))
  {{ RET #true; levelTok 0 }} := by
  wp_start as ⟨Hlt, #Hsl, #Hvals⟩
  ihave %Hn := ownSlice_len $$ Hsl
  rw [List.length_map] at Hn
  wp_auto
  wp_apply (grpc.mem.wp_slice_range_ro (V := Loc) _ sl (m.map Prod.snd) DFrac.discard _
    (fun _ => iprop(∃ a : Loc, kv_ptr ↦ a ∗ before_ptr ↦ before))) $$ Hsl [kv before]
  · iexists _; iframe
  · imodintro
    iintro %j %x %hx ⟨%a, kv, before⟩ Hps
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have hj := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨v, hv⟩ : ∃ v, s[j]? = some v := ⟨_, List.getElem?_eq_getElem (by word)⟩
    ihave #Hv := kvValsAt_at m s j e v he hv $$ Hvals
    iunfold kvValAt at Hv
    icases Hv with ⟨%ks, %vs, -, -, -, #Hm, -⟩
    wp_auto
    rw [decide_eq_false (Int.not_le.mpr (hmod v (List.mem_of_getElem? hv)))]
    wp_auto
    isplitl []
    · itrivial
    isplitl [kv before]
    · iexists _; iframe
    iexact Hps
  · iintro - -
    wp_auto
    iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.recipecheck
