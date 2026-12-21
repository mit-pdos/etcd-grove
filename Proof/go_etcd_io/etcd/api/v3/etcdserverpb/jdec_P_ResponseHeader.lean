/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/jdec_P_ResponseHeader.lean` (jsongen's generated
code): `At`; `null` sets the pointer nil; else a nil pointer gets a fresh zero header, and
`jdec_ResponseHeader` decodes into the header it points to.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdec_P_ResponseHeader
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdec_ResponseHeader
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
theorem etcdserverpb.jdec_P_ResponseHeader.wp_proof
    (wp_At : models_lab.jsoncodec.At.spec (GF := GF) (hG := hG))
    (wp_jdec : etcdserverpb.jdec_ResponseHeader.spec (GF := GF) (hG := hG)) :
    etcdserverpb.jdec_P_ResponseHeader.spec (GF := GF) (hG := hG) := by
  intro b dq bs i q hp e hdr hdr' err err' k hd
  wp_start as ⟨Hb, Hq, Hh, He⟩
  unfold etcdserverpb.rhPDec at hd
  cases ha : dAt bs (uint.nat i) with
  | none => rw [ha] at hd; cases hd
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hd
    dsimp only at hd
    wp_auto
    wp_apply (wp_dAt wp_At b dq bs i j c ha) $$ Hb as Hb
    try wp_auto
    by_cases hn : c = W8 110
    · rw [if_pos hn] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd
      subst hn
      try wp_auto
      rw [show W64 (j : Int) + W64 4 = W64 ((j + 4 : Nat) : Int) by word]
      iapply HΦ
      iframe
      iunfold etcdserverpb.hdrOwn
      ipureintro; rfl
    rw [if_neg hn] at hd
    rw [decide_eq_false hn]
    try wp_auto
    cases hr : etcdserverpb.rhDec bs (uint.nat i)
        ⟨hdr.getD (zero_val etcdserverpb.ResponseHeader), err⟩ with
    | none => rw [hr] at hd; cases hd
    | some r =>
      obtain ⟨st', k'⟩ := r
      rw [hr] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd
      cases hdr with
      | none =>
        iunfold etcdserverpb.hdrOwn at Hh
        icases Hh with %Hhp
        subst Hhp
        wp_if_destruct
        · try wp_auto
          irename «$r0» => Hh0
          wp_apply (wp_jdec b dq bs i _ e ⟨zero_val etcdserverpb.ResponseHeader, err⟩ st' k'
            (by simpa using hr)) $$ [$Hb $Hh0 $He] as ⟨Hb, Hh0, He⟩
          try wp_auto
          iapply HΦ
          iframe
          iunfold etcdserverpb.hdrOwn
          iexact Hh0
        · first | exact absurd rfl Hif | exact absurd Hif (by simp)
      | some h0 =>
        iunfold etcdserverpb.hdrOwn at Hh
        ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hh
        wp_if_destruct
        · first | exact absurd rfl Hnn | exact absurd Hif Hnn
        try wp_auto
        wp_apply (wp_jdec b dq bs i hp e ⟨h0, err⟩ st' k' (by simpa using hr))
          $$ [$Hb $Hh $He] as ⟨Hb, Hh, He⟩
        try wp_auto
        iapply HΦ
        iframe
        iunfold etcdserverpb.hdrOwn
        iexact Hh

end proof

end EtcdGrove
end Perennial
