/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/jdec_Member.lean`
(jsongen's generated code, membership's `json_model_gen.go`): the object's members in order, each by
`jdecMember_Member`, over `models.lab/jsoncodec`'s `At`, `Empty`, `Member` and `Next`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jdec_Member
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jdecMember_Member
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Spec.models_lab.jsoncodec.Empty
public import Net.Spec.models_lab.jsoncodec.Member
public import Net.Spec.models_lab.jsoncodec.Next
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jsonSetErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberTSpecs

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.server.v3.etcdserver.api in
theorem membership.jdec_Member.wp_proof
    (wp_At : models_lab.jsoncodec.At.spec (GF := GF) (hG := hG))
    (wp_Empty : models_lab.jsoncodec.Empty.spec (GF := GF) (hG := hG))
    (wp_Member : models_lab.jsoncodec.Member.spec (GF := GF) (hG := hG))
    (wp_Next : models_lab.jsoncodec.Next.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : models_lab.jsoncodec.ValueEnd.spec (GF := GF) (hG := hG))
    (wp_jsonSetErr : membership.jsonSetErr.spec (GF := GF) (hG := hG))
    (wp_jdecMember : membership.jdecMember_Member.spec (GF := GF) (hG := hG)) :
    membership.jdec_Member.spec (GF := GF) (hG := hG) := by
  intro b dq bs i p e st st' k hd
  wp_start as ⟨Hb, Hown, He⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  unfold membership.decMember at hd
  cases ha : membership.jAt bs (uint.nat i) with
  | none => rw [ha] at hd; cases hd
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hd
    have hj := (membership.jAt_some ha).2.2.2
    have hjw : uint.nat (W64 (j : Int)) = j := by word
    dsimp only at hd
    wp_auto
    wp_apply (membership.wp_jAt wp_At b dq bs i j c ha) $$ Hb as Hb
    try wp_auto
    by_cases hn : c = W8 110
    · rw [if_pos hn] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      subst hn
      try wp_auto
      rw [show W64 (j : Int) + W64 4 = W64 ((j + 4 : Nat) : Int) by word]
      iapply HΦ
      iframe
    rw [if_neg hn] at hd
    rw [decide_eq_false hn]
    try wp_auto
    wp_if_destruct
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hd
      try wp_auto
      cases hem : membership.jEmpty bs j with
      | none => rw [hem] at hd; cases hd
      | some ek =>
        obtain ⟨em, k0⟩ := ek
        rw [hem] at hd
        have hk0 : em = false → k0 = j + 1 := by
          intro hf; subst hf
          obtain ⟨-, c', -, hr⟩ := membership.jEmpty_some hem
          by_cases hcc : c' = W8 93 ∨ c' = W8 125
          · rw [if_pos hcc] at hr; simp at hr
          · rw [if_neg hcc] at hr; simp only [Prod.mk.injEq] at hr; exact hr.2.symm
        wp_apply (membership.wp_jEmpty wp_Empty b dq bs (W64 (j : Int)) em k0 (by rw [hjw]; exact hem))
          $$ Hb as Hb
        cases em with
        | true =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          try wp_auto
          iapply HΦ
          iframe
        | false =>
          have hk0' := hk0 rfl
          subst hk0'
          dsimp only at hd
          try wp_auto
          ihave HI : (∃ (sc : membership.MemSt) (f : Nat) (kw : w64),
              "k" ∷ k_ptr ↦ kw ∗ "Hown" ∷ membership.memOwnT p sc ∗ "He" ∷ membership.errOwn e sc.err ∗
              "%Hinv" ∷ ⌜membership.memLoop bs f (uint.nat kw) sc = some (st', k)⌝ : IProp GF)
              $$ [k Hown He]
          · iexists st, bs.length + 1, W64 ((j + 1 : Nat) : Int)
            iframe
            ipureintro
            rw [show uint.nat (W64 ((j + 1 : Nat) : Int)) = j + 1 by word]
            exact hd
          wp_for HI
          obtain ⟨f, hf⟩ : ∃ f', f = f' + 1 := by
            cases f with
            | zero => simp [membership.memLoop] at Hinv
            | succ f' => exact ⟨f', rfl⟩
          subst hf
          cases hm : membership.jMem bs (uint.nat kw) with
          | none => simp only [membership.memLoop, hm] at Hinv; cases Hinv
          | some kk =>
            obtain ⟨key, k1⟩ := kk
            cases hmm : membership.memMember bs k1 key sc with
            | none => simp only [membership.memLoop, hm, hmm] at Hinv; cases Hinv
            | some sk =>
              obtain ⟨sc', k2⟩ := sk
              cases hnx : membership.jNext bs k2 with
              | none => simp only [membership.memLoop, hm, hmm, hnx] at Hinv; cases Hinv
              | some mk =>
                obtain ⟨more, k3⟩ := mk
                simp only [membership.memLoop, hm, hmm, hnx] at Hinv
                obtain ⟨hkw, -, hu, -, hk1⟩ := membership.jMem_some hm
                have hk1w : uint.nat (W64 (k1 : Int)) = k1 := by
                  have := JsonScan.skipEnd_le bs
                    (models_lab.jsoncodec.unqEnd bs (JsonScan.skipEnd bs (uint.nat kw) + 1) + 1) (by omega)
                  subst hk1; word
                obtain ⟨c3, hk2le, -, -, hk3, hsk3⟩ := membership.jNext_some hnx
                have hk2w : uint.nat (W64 (k2 : Int)) = k2 := by word
                have hk3w : uint.nat (W64 (k3 : Int)) = k3 := by subst hk3; word
                wp_apply (membership.wp_jMem wp_Member b dq bs kw key k1 hm) $$ Hb as Hb
                try wp_auto
                wp_apply (wp_jdecMember b dq bs (W64 (k1 : Int)) key p e sc sc' k2
                    (by rw [hk1w]; exact hmm)) $$ [$Hb $Hown $He] as ⟨Hb, Hown, He⟩
                try wp_auto
                wp_apply (membership.wp_jNext wp_Next b dq bs (W64 (k2 : Int)) more k3
                    (by rw [hk2w]; exact hnx)) $$ Hb as Hb
                cases more with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at Hinv
                  obtain ⟨rfl, rfl⟩ := Hinv
                  try wp_auto
                  wp_for_post
                  iapply HΦ
                  iframe
                | true =>
                  simp only [↓reduceIte] at Hinv
                  try wp_auto
                  wp_for_post
                  iframe
                  iexists sc', f, W64 (k3 : Int)
                  iframe
                  ipureintro
                  rw [hk3w]; exact Hinv
    · have hl : ¬ c = W8 123 := by simpa using Hif
      rw [if_pos hl] at hd
      cases he : membership.jEnd bs j with
      | none => rw [he] at hd; cases hd
      | some k' =>
        rw [he] at hd
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        try wp_auto
        wp_apply (wp_jsonSetErr e _) $$ He as He
        try wp_auto
        wp_apply (membership.wp_jEnd wp_ValueEnd b dq bs (W64 (j : Int)) _ (by rw [hjw]; exact he))
          $$ Hb as Hb
        try wp_auto
        iapply HΦ
        iframe Hb
        have hmo : membership.memOwnT (GF := GF) p { st with err := true } = membership.memOwnT p st := rfl
        rw [hmo]
        iframe

end proof

end EtcdGrove
end Perennial
