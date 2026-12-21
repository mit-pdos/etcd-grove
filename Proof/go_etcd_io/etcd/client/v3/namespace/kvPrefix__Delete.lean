/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__Delete.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Delete
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOp
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixDeleteResponse
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Del
public import Spec.go_etcd_io.etcd.client.v3.OpDelete
public import Proof.go_etcd_io.etcd.client.v3.namespace.Keys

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

theorem kvPrefix.Delete.wp_proof
    (wp_OpDelete : OpDelete.spec (GF := GF) (hG := hG))
    (wp_prefixOp : kvPrefix.prefixOp.spec (GF := GF) (hG := hG))
    (wp_RDel : OpResponse.Del.spec (GF := GF) (hG := hG))
    (wp_unprefix : kvPrefix.unprefixDeleteResponse.spec (GF := GF) (hG := hG)) :
    kvPrefix.Delete.spec (GF := GF) (hG := hG) := by
  intro kv v p q γ wl dup
  iintro ⟨#Hns, #Hcl, #HKV, #Hq, #HDo, %Hpq'⟩
  obtain ⟨Hpq, Hq0⟩ := Hpq'
  unfold kvViewDelete
  iintro !> %ctx %cd %key %sl %opts %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hopts, %Hpre, HAU⟩ HΦ
  obtain ⟨Hnp, Ht, Hkey, Hwo, Hsz⟩ := Hpre
  dsimp only
  wp_method_call
  wp_call
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hklen
  have hk0 : decide (W64 (key.length : Int) = W64 0) = false := by
    have := List.length_pos_iff.2 Hkey
    apply decide_eq_false; intro h; word
  simp only [hk0]
  wp_auto
  wp_apply wp_OpDelete key sl opts $$ [] as %opv #Hat
  · iframe #; ipureintro; exact Hnp
  try wp_auto
  have hlb : OpT.lenBnd q.length (.leaf (opDeleteModel key opts)) :=
    OpT.lenBnd_of_pfxSizeOk (p ++ q) q.length (by simp) (.leaf _) Hsz
  ihave #Hleaf : opTAtC (GF := GF) false opv (.leaf (opDeleteModel key opts)) $$ []
  · iapply (opTAtC_leaf (GF := GF) opv _).2
    iframe #
    ipureintro; rw [Ht]; decide
  wp_apply wp_prefixOp kv q opv (.leaf (opDeleteModel key opts)) $$ [$Hq $Hleaf] as %op' #Hop'
  · iframe #; ipureintro; exact ⟨Hpq, hlb⟩
  simp only [OpT.pfx] at *
  icases (opTAtC_leaf (GF := GF) op' _).1 $$ Hop' with ⟨#Hf', -⟩
  try wp_auto
  iunfold kvViewDo at HDo
  have ht4 : ((opDeleteModel key opts).pfx q).t ≠ W64 4 := by
    show (opDeleteModel key opts).t ≠ W64 4; rw [Ht]; decide
  have ht4b : (opDeleteModel key opts).t ≠ W64 4 := ht4
  wp_apply HDo $$ %ctx %cd %op' %((opDeleteModel key opts).pfx q) %TxnModel.empty %Q [$Hlt HAU] as %r %err ⟨Hlt, Hout⟩
  · simp only [ht4, ↓reduceIte]
    iframe #
    rw [OpFull.pfx_append]
    isplitl
    · unfold doRunOk
      iright; iright
      isplitr
      · ipureintro; exact ⟨Ht, Hwo⟩
      iexact HAU
    ipureintro
    refine ⟨?_, Hsz⟩
    simp [OpFull.pfx, Hq0]
  simp only [ht4b, ↓reduceIte]
  have ht1 : ((opDeleteModel key opts).pfx q).t ≠ W64 1 := by
    show (opDeleteModel key opts).t ≠ W64 1; rw [Ht]; decide
  have ht2 : ((opDeleteModel key opts).pfx q).t ≠ W64 2 := by
    show (opDeleteModel key opts).t ≠ W64 2; rw [Ht]; decide
  ihave Hout := (doOutV_del (GF := GF) ht1 ht2) $$ Hout
  iunfold delOutV at Hout
  rw [OpFull.pfx_append]
  icases Hout with (⟨%Herr, %m, Hm, Hst⟩ | ⟨%Herr, #Hke⟩)
  · subst Herr
    try wp_auto
    wp_apply wp_RDel $$ [$r] as r
    try wp_auto
    icases (delStOk_keys (GF := GF) (p ++ q) (opDeleteModel key opts) Q m) $$ Hst with ⟨Hst, %Hkeys⟩
    iunfold delRespMsgK at Hm
    icases Hm with ⟨%Hnn, %h, %psl, %ps, #Hh, #Hhdr, #Hdel, #Hkf, #Hsl, Hks⟩
    wp_apply wp_unprefix kv r.del' q psl ps ((m.unpfx p.length).prevs) $$ [$Hq $Hkf $Hsl $Hks] as Hks
    · iframe #
      ipureintro
      exact map_unpfx_keysGe p q m.prevs Hkeys
    try wp_auto
    iapply HΦ
    iframe Hlt
    unfold delOutV
    ileft
    isplitr
    · ipureintro; rfl
    iexists m
    iframe Hst
    unfold delRespMsgK
    simp only [List.length_append, DelRespM.unpfx_prevs, DelRespM.unpfx_hdr, DelRespM.unpfx_deleted,
      EtcdKv.map_unpfx_unpfx] at *
    isplitr
    · ipureintro; exact Hnn
    iexists h, psl, ps
    iframe #
    iexact Hks
  · obtain ⟨Hne, Hnull⟩ := Herr
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hlt
    unfold delOutV
    iright
    iframe #
    ipureintro; exact ⟨Hne, rfl⟩

end proof

end EtcdGrove
end Perennial
