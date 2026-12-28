/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__unprefixGetResponse.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixGetResponse
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop
public import Proof.go_etcd_io.etcd.client.v3.namespace.Unpfx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem kvPrefix.unprefixGetResponse.wp_proof :
    kvPrefix.unprefixGetResponse.spec (GF := GF) (hG := hG) := by
  intro kv resp q sl ps keys dq dqs
  wp_start as ⟨#Hq, Hkvs, Hsl, Hps, %hlen⟩
  unfold kvsKeyOwn
  ihave %Hpl := BigSepL2.bigSepL2_length $$ Hps
  try wp_auto
  wp_apply (nsWp_slice_range_ro (V := Loc) _ sl ps dqs _
    (fun j => iprop(∃ x : w64, i_ptr ↦ x ∗ resp_ptr ↦ resp ∗ kv_ptr ↦ kv ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦{dq} sl ∗
      [∗list] p;k ∈ ps;mapUpTo (List.drop q.length) j keys, kvKeyOwn p k)))
    $$ Hsl [i resp kv Hkvs Hps]
  · iexists _
    iframe
  · imodintro
    iintro %j %p %hp ⟨%x, Hi, Hresp, Hkv, Hkvs, Hps⟩ Hsl
    have hj : j < ps.length := (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨key, hv⟩ : ∃ k, keys[j]? = some k := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hv' : (mapUpTo (List.drop q.length) j keys)[j]? = some key := by
      rw [mapUpTo_get _ _ _ (by omega)]; exact hv
    icases (BigSepL2.bigSepL2_insert_acc hp hv') $$ Hps with ⟨Hkey, Hback⟩
    iunfold kvKeyOwn at Hkey
    icases Hkey with ⟨%ksl, HK, #Hk, Hcap⟩
    ihave %Hkl := ownSlice_len _ _ _ $$ Hk
    ihave %Hkw := ownSlice_wf _ _ _ $$ Hk
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    have hql : q.length ≤ key.length := hlen key (List.mem_of_getElem? hv)
    have Hbnd : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z sl.len := by
      constructor <;> word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    wp_auto
    try simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_load_slice_index sl (sint.Z (W64 (j : Int))) ps dqs p Hbnd.1 $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rw [hsj]; exact hp
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    have Hsb : 0 ≤ sint.Z (W64 (q.length : Int)) ∧ sint.Z (W64 (q.length : Int)) ≤ sint.Z ksl.len ∧
        sint.Z ksl.len ≤ sint.Z ksl.cap := ⟨by word, by word, Hkw.2⟩
    try wp_auto
    try simp only [Hsb, _root_.and_self, ite_true]
    try wp_auto
    try simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_load_slice_index sl (sint.Z (W64 (j : Int))) ps dqs p Hbnd.1 $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rw [hsj]; exact hp
    try wp_auto
    icases (ownSlice_slice (W64 (q.length : Int)) ksl.len ksl DFrac.discard key
      ⟨Hsb.1, Hsb.2.1, Int.le_refl _⟩).1 $$ Hk with ⟨-, #Hk2, -⟩
    have hsub : subslice (sint.nat (W64 (q.length : Int))) (sint.nat ksl.len) key =
        key.drop q.length := by
      have h1 : sint.nat (W64 (q.length : Int)) = q.length := by word
      rw [h1, ← Hkl.1]
      simp [subslice]
    rw [hsub]
    ihave Hcap := (ownSliceCap_slice (V := w8) ksl (W64 (q.length : Int)) (DFrac.own 1)
      ⟨Hsb.1, Hsb.2.1, Hsb.2.2⟩).1 $$ Hcap
    ihave Hnew : kvKeyOwn (GF := GF) p (key.drop q.length) $$ [HK Hcap]
    · iunfold kvKeyOwn
      iexists (slice.slice ksl w8 (W64 (q.length : Int)) ksl.len)
      isplitl [HK]
      · iexact HK
      iframe Hcap
      iexact Hk2
    ihave Hps := Hback $$ %p %(key.drop q.length) Hnew
    have hset : ps.set j p = ps := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hp
      rw [← h2]; exact List.set_getElem_self h1
    rw [hset, mapUpTo_set _ _ _ key hv]
    isplitr
    · ipureintro; rfl
    iframe
  · iintro ⟨%x, Hi, Hresp, Hkv, Hkvs, Hps⟩ Hsl
    rw [Hpl, mapUpTo_all]
    try wp_auto
    iapply HΦ
    iframe Hkvs Hsl
    iexact Hps

end proof

end EtcdGrove
end Perennial
