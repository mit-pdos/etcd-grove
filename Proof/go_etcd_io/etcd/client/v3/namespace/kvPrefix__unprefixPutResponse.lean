/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__unprefixPutResponse.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem kvPrefix.unprefixPutResponse.wp_proof :
    kvPrefix.unprefixPutResponse.spec (GF := GF) (hG := hG) := by
  intro kv resp q pk prev
  wp_start as ⟨#Hq, #Hpk, Hprev, %hlen⟩
  cases prev with
  | none =>
    iunfold prevKvK at Hprev
    icases Hprev with %Hn
    subst Hn
    wp_auto
    iapply HΦ
    simp only [Option.map_none, prevKvK]
    ipureintro; trivial
  | some v =>
    iunfold prevKvK at Hprev
    icases Hprev with ⟨%Hn, Hkv⟩
    iunfold kvIsK at Hkv
    icases Hkv with ⟨%ksl, %vsl, HK, #Hk, Hcap, #Hc, #Hm, #Hver, #Hval, #Hvs, #Hl, %Hpn⟩
    ihave %Hkl := ownSlice_len _ _ _ $$ Hk
    ihave %Hkw := ownSlice_wf _ _ _ $$ Hk
    have hql : q.length ≤ v.key.length := hlen v rfl
    wp_auto
    simp only [Hn, decide_false, Bool.not_false]
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    have Hsb : 0 ≤ sint.Z (W64 (q.length : Int)) ∧ sint.Z (W64 (q.length : Int)) ≤ sint.Z ksl.len ∧
        sint.Z ksl.len ≤ sint.Z ksl.cap := ⟨by word, by word, Hkw.2⟩
    try wp_auto
    try simp only [Hsb, _root_.and_self, ite_true]
    try wp_auto
    icases (ownSlice_slice (W64 (q.length : Int)) ksl.len ksl DFrac.discard v.key
      ⟨Hsb.1, Hsb.2.1, Int.le_refl _⟩).1 $$ Hk with ⟨-, #Hk2, -⟩
    have hsub : subslice (sint.nat (W64 (q.length : Int))) (sint.nat ksl.len) v.key =
        (v.unpfx q.length).key := by
      have h1 : sint.nat (W64 (q.length : Int)) = q.length := by word
      rw [h1, ← Hkl.1]
      simp [subslice, EtcdKv.unpfx]
    rw [hsub]
    ihave Hcap := (ownSliceCap_slice (V := w8) ksl (W64 (q.length : Int)) (DFrac.own 1)
      ⟨Hsb.1, Hsb.2.1, Hsb.2.2⟩).1 $$ Hcap
    iapply HΦ
    unfold prevKvK
    simp only [Option.map_some]
    isplitr
    · ipureintro; exact Hn
    iunfold kvIsK
    iexists (slice.slice ksl w8 (W64 (q.length : Int)) ksl.len), vsl
    simp only [EtcdKv.unpfx]
    isplitl [HK]
    · iexact HK
    iframe Hcap
    iframe #
    ipureintro; exact Hpn

end proof

end EtcdGrove
end Perennial
