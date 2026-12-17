/-
`schema`'s `init` (`bucket.go:61`: `for _, bk := range AllBuckets { if bk.IsSafeRangeBucket() {
backend.RegisterSafeRangeBucket(bk.Name()) } }`), translated with its body (defrag plan step 2,
2026-12-17; until then a trusted no-op model, etcd-grove#32). Its spec: with `AllBuckets` owned and every
bucket of it a `bucket` value whose name, if it is safe-range, is the slice `ks` holding `key`, it returns,
`AllBuckets` unchanged; each registration is of `key` (`RegisterSafeRangeBucket`'s spec, which keeps the
backend's registry invariant `srRegOk`). Used by the package's generated initializer (`etc/gen-init.py`'s
`initfn_apply`), as `regexp`'s `init` (`Proof/regexp/SpecialBytes.lean`).
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.schema
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.RegisterSafeRangeBucket
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The buckets of `AllBuckets` as the `init` loop needs them: each a `bucket` value, whose name is the
slice `ks` if it is safe-range. -/
def initBucketsOk (l : List GoInterface) (ks : GoSlice) : Prop :=
  ∀ b ∈ l, ∃ v : bucket, b = interface.mkOk bucket.ty #v ∧ (v.safeRangeBucket' = true → v.name' = ks)

/-- `init.«0»` (`bucket.go:61`): see the file header. -/
theorem schema.wp_init_register
    (hReg : backend.RegisterSafeRangeBucket.spec (GF := GF) (hG := hG))
    (sl : GoSlice) (l : List GoInterface) (dq : DFrac) (ks : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        (globalAddr AllBuckets ↦ sl : IProp GF) ∗ sl ↦*{dq} l ∗ ks ↦*□ (go!"key" : GoString) ∗
        ⌜initBucketsOk l ks⌝ }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.init.«0»)) (Val #()))
    {{ RET #(); (globalAddr AllBuckets ↦ sl : IProp GF) ∗ sl ↦*{dq} l }} := by
  wp_start as ⟨Hab, Hsl, #Hks, %hl⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  try wp_auto
  ihave HI : (∃ (k : Nat) (bv : GoInterface), "i" ∷ i_ptr ↦ W64 (k : Int) ∗
      "bk" ∷ bk_ptr ↦ bv ∗ "Hsl" ∷ sl ↦*{dq} l ∗ "%Hk" ∷ ⌜k ≤ l.length⌝ : IProp GF)
      $$ [i bk Hsl]
  · iexists 0, _; iframe; ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases hj : k < l.length
  · have hc : sint.Z (W64 (k : Int)) < sint.Z sl.len := by word
    rw [decide_eq_true hc]
    simp only [↓reduceIte]
    try wp_auto
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    have hsj : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, l[k]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    simp only [h0, hc, and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go_etcd_io.etcd.server.v3.storage.backend.Bucket.ty) sl
      (sint.Z (W64 (k : Int))) l dq x h0) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [hsj]; exact hx
    obtain ⟨v, hxv, hv⟩ := hl x (List.mem_of_getElem? hx)
    subst hxv
    try wp_auto
    try wp_method_call
    try wp_call
    try wp_auto
    cases hsr : v.safeRangeBucket'
    · try simp only [hsr, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_for_post
      iframe
      iexists (k + 1), _
      rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
      iframe
      ipureintro; omega
    · try simp only [hsr, ↓reduceIte]
      try wp_auto
      try wp_method_call
      try wp_call
      try wp_auto
      rw [hv hsr]
      wp_apply (hReg ks go!"key" DFrac.discard rfl) $$ [$Hpkg $Hks] as -
      try wp_auto
      wp_for_post
      iframe
      iexists (k + 1), _
      rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
      iframe
      ipureintro; omega
  · have hkl : k = l.length := by omega
    have hc : ¬ sint.Z (W64 (k : Int)) < sint.Z sl.len := by word
    rw [decide_eq_false hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
