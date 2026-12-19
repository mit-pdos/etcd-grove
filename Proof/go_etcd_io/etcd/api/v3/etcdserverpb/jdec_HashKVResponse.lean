/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/jdec_HashKVResponse.lean` (jsongen's generated code): `At`;
`null`; a value that is not an object (an error, skipped); `Empty`; the member loop (`Member`,
`jdecMember_HashKVResponse`, `Next`) with the invariant that the rest of the loop is `objLoop`'s: the proof of
`jdec_HashKVRequest.lean`, over `objDec`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdec_HashKVResponse
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdecMember_HashKVResponse
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jsonSetErr
public import Net.Proof.models_lab.jsoncodec.DecBase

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.api.v3 in
theorem etcdserverpb.jdec_HashKVResponse.wp_proof
    (wp_At : models_lab.jsoncodec.At.spec (GF := GF) (hG := hG))
    (wp_Empty : models_lab.jsoncodec.Empty.spec (GF := GF) (hG := hG))
    (wp_Member : models_lab.jsoncodec.Member.spec (GF := GF) (hG := hG))
    (wp_Next : models_lab.jsoncodec.Next.spec (GF := GF) (hG := hG))
    (wp_ValueEnd : models_lab.jsoncodec.ValueEnd.spec (GF := GF) (hG := hG))
    (wp_jsonSetErr : etcdserverpb.jsonSetErr.spec (GF := GF) (hG := hG))
    (wp_jdecMember : etcdserverpb.jdecMember_HashKVResponse.spec (GF := GF) (hG := hG)) :
    etcdserverpb.jdec_HashKVResponse.spec (GF := GF) (hG := hG) := by
  intro b dq bs i p e st st' k hd
  wp_start as ⟨Hb, Hown, He⟩
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  unfold etcdserverpb.hrDec etcdserverpb.objDec at hd
  cases ha : dAt bs (uint.nat i) with
  | none => rw [ha] at hd; cases hd
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hd
    have hj := (dAt_some ha).2.2.2
    have hjw : uint.nat (W64 (j : Int)) = j := by word
    dsimp only at hd
    wp_auto
    wp_apply (wp_dAt wp_At b dq bs i j c ha) $$ Hb as Hb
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
      cases hem : dEmpty bs j with
      | none => rw [hem] at hd; cases hd
      | some ek =>
        obtain ⟨em, k0⟩ := ek
        rw [hem] at hd
        have hk0 : em = false → k0 = j + 1 := by
          intro hf; subst hf
          obtain ⟨-, c', -, hr⟩ := dEmpty_some hem
          by_cases hcc : c' = W8 93 ∨ c' = W8 125
          · rw [if_pos hcc] at hr; simp at hr
          · rw [if_neg hcc] at hr; simp only [Prod.mk.injEq] at hr; exact hr.2.symm
        wp_apply (wp_dEmpty wp_Empty b dq bs (W64 (j : Int)) em k0 (by rw [hjw]; exact hem))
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
          ihave HI : (∃ (sc : etcdserverpb.HrSt) (f : Nat) (kw : w64),
              "k" ∷ k_ptr ↦ kw ∗ "Hown" ∷ etcdserverpb.hrOwn p sc ∗ "He" ∷ etcdserverpb.errOwn e sc.err ∗
              "%Hinv" ∷ ⌜etcdserverpb.objLoop etcdserverpb.hrMember bs f (uint.nat kw) sc = some (st', k)⌝ : IProp GF)
              $$ [k Hown He]
          · iexists st, bs.length + 1, W64 ((j + 1 : Nat) : Int)
            iframe
            ipureintro
            rw [show uint.nat (W64 ((j + 1 : Nat) : Int)) = j + 1 by word]
            exact hd
          wp_for HI
          obtain ⟨f, hf⟩ : ∃ f', f = f' + 1 := by
            cases f with
            | zero => simp [etcdserverpb.objLoop] at Hinv
            | succ f' => exact ⟨f', rfl⟩
          subst hf
          cases hm : dMem bs (uint.nat kw) with
          | none => simp only [etcdserverpb.objLoop, hm] at Hinv; cases Hinv
          | some kk =>
            obtain ⟨key, k1⟩ := kk
            cases hmm : etcdserverpb.hrMember bs k1 key sc with
            | none => simp only [etcdserverpb.objLoop, hm, hmm] at Hinv; cases Hinv
            | some sk =>
              obtain ⟨sc', k2⟩ := sk
              cases hnx : dNext bs k2 with
              | none => simp only [etcdserverpb.objLoop, hm, hmm, hnx] at Hinv; cases Hinv
              | some mk =>
                obtain ⟨more, k3⟩ := mk
                simp only [etcdserverpb.objLoop, hm, hmm, hnx] at Hinv
                obtain ⟨hkw, -, hu, -, hk1⟩ := dMem_some hm
                have hk1w : uint.nat (W64 (k1 : Int)) = k1 := by
                  have := JsonScan.skipEnd_le bs
                    (models_lab.jsoncodec.unqEnd bs (JsonScan.skipEnd bs (uint.nat kw) + 1) + 1) (by omega)
                  subst hk1; word
                obtain ⟨c3, hk2le, -, -, hk3, hsk3⟩ := dNext_some hnx
                have hk2w : uint.nat (W64 (k2 : Int)) = k2 := by word
                have hk3w : uint.nat (W64 (k3 : Int)) = k3 := by subst hk3; word
                wp_apply (wp_dMem wp_Member b dq bs kw key k1 hm) $$ Hb as Hb
                try wp_auto
                wp_apply (wp_jdecMember b dq bs (W64 (k1 : Int)) key p e sc sc' k2
                    (by rw [hk1w]; exact hmm)) $$ [$Hb $Hown $He] as ⟨Hb, Hown, He⟩
                try wp_auto
                wp_apply (wp_dNext wp_Next b dq bs (W64 (k2 : Int)) more k3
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
      cases he : dEnd bs j with
      | none => rw [he] at hd; cases hd
      | some k' =>
        rw [he] at hd
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        try wp_auto
        wp_apply (wp_jsonSetErr e _) $$ He as He
        try wp_auto
        wp_apply (wp_dEnd wp_ValueEnd b dq bs (W64 (j : Int)) _ (by rw [hjw]; exact he))
          $$ Hb as Hb
        try wp_auto
        iapply HΦ
        iframe Hb
        iframe He
        rw [show etcdserverpb.hrOwn (GF := GF) p { st with err := true } = etcdserverpb.hrOwn p st
          from rfl]
        iexact Hown

end proof

end EtcdGrove
end Perennial
