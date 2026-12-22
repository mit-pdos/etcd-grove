/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/internal/jdec_Update.lean` (jsongen's generated code): the
object's members in order, each by `jdecMember_Update`, over `models.lab/jsoncodec`'s `At`, `Empty`,
`Member` and `Next` (as membership's `jdec_ConfigChangeContext`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.jdec_Update
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.jdecMember_Update
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Spec.models_lab.jsoncodec.Empty
public import Net.Spec.models_lab.jsoncodec.Next
public import Net.Proof.models_lab.jsoncodec.DecPlain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.client.v3.naming.endpoints in
theorem internal.jdec_Update.wp_proof
    (wp_At : models_lab.jsoncodec.At.spec (GF := GF) (hG := hG))
    (wp_Empty : models_lab.jsoncodec.Empty.spec (GF := GF) (hG := hG))
    (wp_Member : models_lab.jsoncodec.Member.spec (GF := GF) (hG := hG))
    (wp_Next : models_lab.jsoncodec.Next.spec (GF := GF) (hG := hG))
    (wp_jdecMember : internal.jdecMember_Update.spec (GF := GF) (hG := hG)) :
    internal.jdec_Update.spec (GF := GF) (hG := hG) := by
  intro b dq bs i p e u ms rest hmd hok hb
  wp_start as ⟨Hb, Hp⟩
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  have hlen : uint.nat i + (membership.jobj (internal.updMs ms)).length ≤ bs.length := by
    have := congrArg List.length hb
    rw [List.length_drop, List.length_append] at this
    have : 1 ≤ (membership.jobj (internal.updMs ms)).length := by simp [membership.jobj]
    omega
  have h0 : bs[uint.nat i]? = some (W8 123) := by
    have := congrArg (fun l => l[0]?) hb
    simp only [List.getElem?_drop] at this; simpa [membership.jobj] using this
  have hsk : JsonScan.skipEnd bs (uint.nat i) = uint.nat i := skipEnd_ns' bs _ _ h0 (by decide)
  have hb1 : bs.drop (uint.nat i + 1) = membership.jmembers (internal.updMs ms) ++ 125#8 :: rest := by
    have := congrArg (List.drop 1) hb
    simpa [List.drop_drop, Nat.add_comm, membership.jobj] using this
  wp_auto
  wp_apply (wp_At b dq bs i (W8 123) (by omega) (by rw [hsk]; exact h0)) $$ Hb as Hb
  rw [hsk, show W64 ((uint.nat i : Nat) : Int) = i by word]
  try wp_auto
  cases ms with
  | nil =>
    have h1 : bs[uint.nat i + 1]? = some (W8 125) := by
      have := congrArg (fun l => l[0]?) hb1
      simp only [List.getElem?_drop] at this; simpa [internal.updMs, membership.jmembers] using this
    have hsk1 : JsonScan.skipEnd bs (uint.nat i + 1) = uint.nat i + 1 :=
      skipEnd_ns' bs _ _ h1 (by decide)
    have hle' : uint.nat i + 2 ≤ bs.length := by
      simpa [internal.updMs, membership.jobj, membership.jmembers] using hlen
    wp_apply (wp_Empty b dq bs i (W8 125) (by omega) (by rw [hsk1]; exact h1)) $$ Hb as Hb
    rw [hsk1]
    try wp_auto
    rw [show W64 ((uint.nat i + 1 + 1 : Nat) : Int) =
        W64 ((uint.nat i + (membership.jobj (internal.updMs [])).length : Nat) : Int) by
      simp [internal.updMs, membership.jobj, membership.jmembers]; congr 1]
    iapply HΦ
    iframe
  | cons m0 ms' =>
    have h1 : bs[uint.nat i + 1]? = some (W8 34) := by
      have := congrArg (fun l => l[0]?) hb1
      simp only [List.getElem?_drop] at this
      simpa [internal.updMs, membership.jmembers_cons, membership.jquoted] using this
    have hsk1 : JsonScan.skipEnd bs (uint.nat i + 1) = uint.nat i + 1 :=
      skipEnd_ns' bs _ _ h1 (by decide)
    have hle' : uint.nat i + 2 ≤ bs.length := by
      have := congrArg List.length hb1
      rw [List.length_drop] at this
      simp [internal.updMs, membership.jmembers_cons, membership.jquoted] at this; omega
    wp_apply (wp_Empty b dq bs i (W8 34) (by omega) (by rw [hsk1]; exact h1)) $$ Hb as Hb
    try wp_auto
    ihave HI : (∃ (rem : List internal.UpdMember) (uc : internal.Update) (kw : w64),
        "k" ∷ k_ptr ↦ kw ∗ "Hp" ∷ p ↦ uc ∗
        "%Hinv" ∷ ⌜rem ≠ [] ∧ (∀ m ∈ rem, m.ok) ∧ uc.Metadata' = GoInterface.nil ∧
          internal.updFold rem uc = internal.updFold (m0 :: ms') u ∧
          bs.drop (uint.nat kw) = membership.jmembers (internal.updMs rem) ++ 125#8 :: rest ∧
          uint.nat kw + (membership.jmembers (internal.updMs rem)).length + 1 =
            uint.nat i + (membership.jobj (internal.updMs (m0 :: ms'))).length⌝ : IProp GF) $$ [k Hp]
    · iexists m0 :: ms', u, i + W64 1
      iframe
      ipureintro
      have hi1 : uint.nat (i + W64 1) = uint.nat i + 1 := by word
      refine ⟨by simp, hok, hmd, rfl, ?_, ?_⟩
      · rw [hi1]; exact hb1
      · rw [hi1]; simp [membership.jobj]; omega
    wp_for HI
    obtain ⟨Hrem, Hok, Hmd, Hfd, Hdrop, Hk⟩ := Hinv
    obtain ⟨m, rem', rfl⟩ : ∃ m rem', rem = m :: rem' := by
      cases rem with
      | nil => exact absurd rfl Hrem
      | cons a l => exact ⟨a, l, rfl⟩
    have hmap : internal.updMs rem' = [] ↔ rem' = [] := by simp [internal.updMs]
    have hcons : internal.updMs (m :: rem') = (m.key, m.val) :: internal.updMs rem' := rfl
    rw [hcons] at Hdrop Hk
    have hsep : bs.drop (uint.nat kw) = 34#8 :: (m.key ++ 34#8 :: 58#8 :: (m.val.json ++
        (if rem' = [] then [] else 44#8 :: membership.jmembers (internal.updMs rem')) ++
          125#8 :: rest)) := by
      rw [Hdrop, membership.jmembers_cons]; simp [membership.jquoted, hmap]
    have hklen : uint.nat kw + m.key.length + 3 + m.val.json.length +
        (if rem' = [] then 0 else 1 + (membership.jmembers (internal.updMs rem')).length) + 1 ≤
          bs.length := by
      have := congrArg List.length hsep
      rw [List.length_drop] at this
      simp only [List.length_cons, List.length_append] at this
      by_cases hr : rem' = [] <;>
        simp only [hr, ↓reduceIte, List.length_nil, List.length_cons] at this ⊢ <;> omega
    wp_apply (models_lab.jsoncodec.Member.spec_plain wp_Member b dq bs kw m.key _ m.key_plain hsep)
      $$ Hb as Hb
    try wp_auto
    have hv : uint.nat (W64 ((uint.nat kw + m.key.length + 3 : Nat) : Int)) =
        uint.nat kw + m.key.length + 3 := by
      have : uint.nat kw + m.key.length + 3 < 2 ^ 63 := by omega
      word
    have hvd : bs.drop (uint.nat kw + m.key.length + 3) = m.val.json ++
        (if rem' = [] then [] else 44#8 :: membership.jmembers (internal.updMs rem')) ++
          125#8 :: rest := by
      have := congrArg (List.drop (m.key.length + 3)) hsep
      rw [List.drop_drop] at this
      rw [show uint.nat kw + m.key.length + 3 = uint.nat kw + (m.key.length + 3) by omega, this]
      simp
    have hk1 : uint.nat (W64 ((uint.nat kw + m.key.length + 3 + m.val.json.length : Nat) : Int)) =
        uint.nat kw + m.key.length + 3 + m.val.json.length := by
      have : uint.nat kw + m.key.length + 3 + m.val.json.length < 2 ^ 63 := by omega
      word
    have hsep2 : bs.drop (uint.nat kw + m.key.length + 3 + m.val.json.length) =
        (if rem' = [] then [] else 44#8 :: membership.jmembers (internal.updMs rem')) ++
          125#8 :: rest := by
      have := congrArg (List.drop m.val.json.length) hvd
      rw [List.drop_drop] at this
      rw [this]
      simp
    have hfd' : internal.updFold rem' (internal.UpdMember.set uc m) = internal.updFold (m0 :: ms') u := Hfd
    by_cases hr : rem' = []
    · subst hr
      wp_apply (wp_jdecMember b dq bs _ p e uc m (W8 125) rest Hmd (Hok m (by simp))
        (by rw [hv, hvd]; simp) (by right; rfl)) $$ [$Hb $Hp] as ⟨Hb, Hp⟩
      rw [hv]
      try wp_auto
      have hc : bs[uint.nat kw + m.key.length + 3 + m.val.json.length]? = some (W8 125) := by
        have := congrArg (fun l => l[0]?) hsep2
        simp only [List.getElem?_drop] at this; simpa using this
      have hskc := skipEnd_ns' bs _ _ hc (by decide)
      wp_apply (wp_Next b dq bs _ (W8 125) (by rw [hk1]; omega) (by rw [hk1, hskc]; exact hc))
        $$ Hb as Hb
      rw [hk1, hskc]
      try wp_auto
      wp_for_post
      rw [show W64 ((uint.nat kw + m.key.length + 3 + m.val.json.length + 1 : Nat) : Int) =
          W64 ((uint.nat i + (membership.jobj (internal.updMs (m0 :: ms'))).length : Nat) : Int) by
        congr 2; simp [internal.updMs, membership.jmembers, membership.jquoted] at Hk ⊢; omega]
      rw [← hfd']
      iapply HΦ
      iframe
    · wp_apply (wp_jdecMember b dq bs _ p e uc m (W8 44)
        (membership.jmembers (internal.updMs rem') ++ 125#8 :: rest) Hmd (Hok m (by simp))
        (by rw [hv, hvd]; simp [hr]) (by left; rfl)) $$ [$Hb $Hp] as ⟨Hb, Hp⟩
      rw [hv]
      try wp_auto
      have hc : bs[uint.nat kw + m.key.length + 3 + m.val.json.length]? = some (W8 44) := by
        have := congrArg (fun l => l[0]?) hsep2
        simp only [List.getElem?_drop, hr, ↓reduceIte] at this; simpa using this
      have hskc := skipEnd_ns' bs _ _ hc (by decide)
      wp_apply (wp_Next b dq bs _ (W8 44) (by rw [hk1]; omega) (by rw [hk1, hskc]; exact hc))
        $$ Hb as Hb
      rw [hk1, hskc]
      try wp_auto
      wp_for_post
      iframe
      iexists rem', internal.UpdMember.set uc m,
        W64 ((uint.nat kw + m.key.length + 3 + m.val.json.length + 1 : Nat) : Int)
      iframe
      ipureintro
      have hk2 : uint.nat (W64 ((uint.nat kw + m.key.length + 3 + m.val.json.length + 1 : Nat) : Int)) =
          uint.nat kw + m.key.length + 3 + m.val.json.length + 1 := by
        have : uint.nat kw + m.key.length + 3 + m.val.json.length + 1 < 2 ^ 63 := by omega
        word
      refine ⟨hr, fun x hx => Hok x (List.mem_cons_of_mem _ hx), ?_, hfd', ?_, ?_⟩
      · rw [internal.UpdMember.set_metadata]; exact Hmd
      · rw [hk2]
        have := congrArg (List.drop 1) hsep2
        rw [List.drop_drop] at this
        rw [this]
        simp [hr]
      · rw [hk2, ← Hk, membership.jmembers_cons]
        simp [hr, hmap, membership.jquoted]; omega

end proof

end EtcdGrove
end Perennial
