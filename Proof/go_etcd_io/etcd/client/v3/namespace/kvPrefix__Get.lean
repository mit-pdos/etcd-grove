/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__Get.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Get
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOp
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixGetResponse
public import Spec.go_etcd_io.etcd.client.v3.Op__IsSortOptionValid
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Get
public import Proof.go_etcd_io.etcd.client.v3.OpGetRes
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

theorem kvPrefix.Get.wp_proof
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_prefixOp : kvPrefix.prefixOp.spec (GF := GF) (hG := hG))
    (wp_RGet : OpResponse.Get.spec (GF := GF) (hG := hG))
    (wp_unprefix : kvPrefix.unprefixGetResponse.spec (GF := GF) (hG := hG)) :
    kvPrefix.Get.spec (GF := GF) (hG := hG) := by
  intro kv v p q γ wl dup
  iintro ⟨#Hns, #Hcl, #HKV, #Hq, #HDo, %Hpq'⟩
  obtain ⟨Hpq, Hq0⟩ := Hpq'
  unfold kvViewGet
  iintro !> %ctx %cd %key %sl %opts %R %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hopts, HR, #Hsn, %Hpre, #HQ⟩ HΦ
  obtain ⟨Hnp, Ht, Hkey, Hsv, Hsz⟩ := Hpre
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
  wp_apply (OpGet.wp_proofRes wp_NewOp key sl opts R) $$ [$HR] as %opv ⟨#Hat, HR⟩
  · iframe #; ipureintro; exact Hnp
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  wp_apply wp_IsSortOptionValid opv (opGetModel key opts) $$ []
  · iframe #
  rw [Hsv]
  try wp_auto
  have hlb : OpT.lenBnd q.length (.leaf (opGetModel key opts)) :=
    OpT.lenBnd_of_pfxSizeOk (p ++ q) q.length (by simp) (.leaf _) Hsz
  ihave #Hleaf : opTAtC (GF := GF) false opv (.leaf (opGetModel key opts)) $$ []
  · iapply (opTAtC_leaf (GF := GF) opv _).2
    iframe #
    ipureintro; rw [Ht]; decide
  wp_apply wp_prefixOp kv q opv (.leaf (opGetModel key opts)) $$ [$Hq $Hleaf] as %op' #Hop'
  · iframe #; ipureintro; exact ⟨Hpq, hlb⟩
  simp only [OpT.pfx] at *
  icases (opTAtC_leaf (GF := GF) op' _).1 $$ Hop' with ⟨#Hf', -⟩
  try wp_auto
  iunfold kvViewDo at HDo
  have ht4 : ((opGetModel key opts).pfx q).t ≠ W64 4 := by
    show (opGetModel key opts).t ≠ W64 4; rw [Ht]; decide
  have ht4b : (opGetModel key opts).t ≠ W64 4 := ht4
  wp_apply HDo $$ %ctx %cd %op' %((opGetModel key opts).pfx q) %TxnModel.empty %Q [$Hlt] as %r %err ⟨Hlt, Hout⟩
  · simp only [ht4, ↓reduceIte]
    iframe #
    rw [OpFull.pfx_append]
    isplitl
    · unfold doRunOk
      ileft
      isplitr
      · ipureintro; exact Ht
      isplitr
      · have hss : (OpFull.pfx (p ++ q) (opGetModel key opts)).base.sortSet =
            (opGetModel key opts).base.sortSet := rfl
        rw [hss]; iexact Hsn
      iexact HQ
    ipureintro
    refine ⟨?_, Hsz⟩
    simp [OpFull.pfx, Hq0]
  simp only [ht4b, ↓reduceIte]
  have ht' : ((opGetModel key opts).pfx q).t = W64 1 := Ht
  ihave Hout := (doOutV_get (GF := GF) ht') $$ Hout
  iunfold getOutV at Hout
  rw [OpFull.pfx_append]
  icases Hout with (⟨%Herr, %m, Hm, Hst⟩ | ⟨%Herr, #Hke⟩)
  · subst Herr
    try wp_auto
    wp_apply wp_RGet $$ [$r] as r
    try wp_auto
    icases (rangeStOk_keys (GF := GF) γ (p ++ q) (opGetModel key opts) Q m) $$ Hst with ⟨Hst, %Hkeys⟩
    iunfold rangeRespMsgK at Hm
    icases Hm with ⟨#Hrecv, %ksl, %ps, #Hkf, #Hsl, Hks⟩
    wp_apply wp_unprefix kv r.get' q ksl ps ((m.unpfx p.length).kvs) $$ [$Hq $Hkf $Hsl $Hks] as Hks
    · iframe #
      ipureintro
      exact map_unpfx_keysGe p q m.kvs Hkeys
    try wp_auto
    iapply HΦ
    iframe Hlt HR
    unfold getOutV
    ileft
    isplitr
    · ipureintro; rfl
    iexists m
    iframe Hst
    unfold rangeRespMsgK
    simp only [List.length_append, rangeRespRecv_unpfx, RangeRespM.unpfx_kvs, EtcdKv.map_unpfx_unpfx] at *
    isplitr
    · iexact Hrecv
    iexists ksl, ps
    iframe #
    iexact Hks
  · obtain ⟨Hne, Hnull⟩ := Herr
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hlt HR
    unfold getOutV
    iright
    iframe #
    ipureintro; exact ⟨Hne, rfl⟩

end proof

end EtcdGrove
end Perennial
