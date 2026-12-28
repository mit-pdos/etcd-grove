/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__Put.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Put
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOp
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixPutResponse
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Put
public import Spec.go_etcd_io.etcd.client.v3.OpPut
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

theorem kvPrefix.Put.wp_proof
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG))
    (wp_prefixOp : kvPrefix.prefixOp.spec (GF := GF) (hG := hG))
    (wp_RPut : OpResponse.Put.spec (GF := GF) (hG := hG))
    (wp_unprefix : kvPrefix.unprefixPutResponse.spec (GF := GF) (hG := hG)) :
    kvPrefix.Put.spec (GF := GF) (hG := hG) := by
  intro kv v p q γ wl dup
  iintro ⟨#Hns, #Hcl, #HKV, #Hq, #HDo, %Hpq'⟩
  obtain ⟨Hpq, Hq0⟩ := Hpq'
  unfold kvViewPut
  iintro !> %ctx %cd %key %val %sl %opts %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hopts, %Hpre, HAU⟩ HΦ
  obtain ⟨Hnp, Ht, Hkey, Hl0, Hwo, Hsz⟩ := Hpre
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
  wp_apply wp_OpPut key val sl opts $$ [] as %opv #Hat
  · iframe #; ipureintro; exact Hnp
  try wp_auto
  have hlb : OpT.lenBnd q.length (.leaf (opPutModel key val opts)) :=
    OpT.lenBnd_of_pfxSizeOk (p ++ q) q.length (by simp) (.leaf _) Hsz
  ihave #Hleaf : opTAtC (GF := GF) false opv (.leaf (opPutModel key val opts)) $$ []
  · iapply (opTAtC_leaf (GF := GF) opv _).2
    iframe #
    ipureintro; rw [Ht]; decide
  wp_apply wp_prefixOp kv q opv (.leaf (opPutModel key val opts)) $$ [$Hq $Hleaf] as %op' #Hop'
  · iframe #; ipureintro; exact ⟨Hpq, hlb⟩
  simp only [OpT.pfx] at *
  icases (opTAtC_leaf (GF := GF) op' _).1 $$ Hop' with ⟨#Hf', -⟩
  try wp_auto
  iunfold kvViewDo at HDo
  have ht4 : ((opPutModel key val opts).pfx q).t ≠ W64 4 := by
    show (opPutModel key val opts).t ≠ W64 4; rw [Ht]; decide
  have ht4b : (opPutModel key val opts).t ≠ W64 4 := ht4
  wp_apply HDo $$ %ctx %cd %op' %((opPutModel key val opts).pfx q) %TxnModel.empty %Q [$Hlt HAU] as %r %err ⟨Hlt, Hout⟩
  · simp only [ht4, ↓reduceIte]
    iframe #
    rw [OpFull.pfx_append]
    isplitl
    · unfold doRunOk
      iright; ileft
      isplitr
      · ipureintro; exact ⟨Ht, Hl0, Hwo⟩
      iapply (intuitionisticallyIf_mono (writeAu_told γ _ Q)) $$ HAU
    ipureintro
    refine ⟨?_, Hsz⟩
    simp [OpFull.pfx, Hq0]
  simp only [ht4b, ↓reduceIte]
  have ht' : ((opPutModel key val opts).pfx q).t = W64 2 := Ht
  ihave Hout := (doOutV_put (GF := GF) ht') $$ Hout
  iunfold putOutV at Hout
  rw [OpFull.pfx_append]
  icases Hout with (⟨%Herr, %m, Hm, Hst⟩ | ⟨%Herr, #Hke, Hd⟩)
  · subst Herr
    try wp_auto
    wp_apply wp_RPut
    try wp_auto
    icases (putStOk_keys (GF := GF) γ (p ++ q) (opPutModel key val opts) Q m) $$ Hst with ⟨Hst, %Hkeys⟩
    rw [putRespMsgK_eq] at *
    icases Hm with ⟨%Hnn, %h, %pk, #Hh, #Hhdr, #Hpk, Hprev⟩
    wp_apply wp_unprefix kv r.put' q pk ((m.unpfx p.length).prev) $$ [$Hq $Hpk $Hprev] as Hprev
    · iframe #
      ipureintro
      intro w hw
      simp only [PutRespM.unpfx_prev, Option.mem_def, Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      exact unpfx_keysGe p q u (Hkeys u hu)
    try wp_auto
    iapply HΦ
    iframe Hlt
    unfold putOutV
    ileft
    isplitr
    · ipureintro; rfl
    iexists m
    iframe Hst
    rw [putRespMsgK_eq]
    simp only [List.length_append, PutRespM.unpfx_prev, PutRespM.unpfx_hdr, Option.map_map,
      Function.comp_def, EtcdKv.unpfx_unpfx] at *
    isplitr
    · ipureintro; exact Hnn
    iexists h, pk
    iframe #
    iexact Hprev
  · obtain ⟨Hne, Hnull⟩ := Herr
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hlt
    unfold putOutV
    iright
    iframe #
    isplitr
    · ipureintro; exact ⟨Hne, rfl⟩
    iexact Hd

end proof

end EtcdGrove
end Perennial
