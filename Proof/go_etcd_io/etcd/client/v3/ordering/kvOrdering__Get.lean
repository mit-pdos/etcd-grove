/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ordering/kvOrdering__Get.lean` (#101 item 8, 2026-12-21). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__Get
public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__getPrevRev
public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__setPrevRev
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Get
public import Proof.go_etcd_io.etcd.client.v3.OpGetRes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client ordering

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

theorem kvOrdering.Get.wp_proof
    (wp_getPrevRev : kvOrdering.getPrevRev.spec (GF := GF) (hG := hG))
    (wp_setPrevRev : kvOrdering.setPrevRev.spec (GF := GF) (hG := hG))
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_RGet : OpResponse.Get.spec (GF := GF) (hG := hG)) :
    kvOrdering.Get.spec (GF := GF) (hG := hG) := by
  intro kv v p γ wl dup R V
  iintro ⟨#Hpk, #Hcl, #Hobj⟩
  iunfold ordObj at Hobj
  icases Hobj with ⟨#HKV, #Hview, ⟨%vf, #Hvf, #HvfOk⟩, #Hlk⟩
  iunfold kvViewAt at Hview
  icases Hview with ⟨-, -, -, #HDo, -⟩
  iunfold kvOrdGet
  iintro !> %ctx %cd %key %sl %opts %Rs %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hopts, HRs, #Hsn, %Hpre, #HQ⟩ HΦ
  obtain ⟨Hnp, Ht, Hkey, Hsv, Hsz, Hser⟩ := Hpre
  dsimp only
  wp_method_call
  wp_call
  try wp_auto
  wp_apply wp_getPrevRev kv R $$ [$Hlt] as %prev ⟨Hlt, #HRp⟩
  · iframe #
  try wp_auto
  wp_apply (OpGet.wp_proofRes wp_NewOp key sl opts Rs) $$ [$HRs] as %opv ⟨#Hat, HRs⟩
  · iframe #; ipureintro; exact Hnp
  try wp_auto
  wp_for
  try wp_auto
  have ht4 : (opGetModel key opts).t ≠ W64 4 := by rw [Ht]; decide
  iunfold kvViewDo at HDo
  wp_apply HDo $$ %ctx %cd %opv %(opGetModel key opts) %TxnModel.empty
      %(ordQ R V (sint.Z prev) (fun σ => (σ.rev : Int)) Q) [$Hlt] as %r %err ⟨Hlt, Hout⟩
  · simp only [ht4, ↓reduceIte]
    iframe #
    isplitl
    · unfold doRunOk
      ileft
      isplitr
      · ipureintro; exact Ht
      isplitr
      · have hss : (OpFull.pfx p (opGetModel key opts)).base.sortSet = (opGetModel key opts).base.sortSet := rfl
        rw [hss]; iexact Hsn
      imodintro
      iright
      isplitr
      · ipureintro; exact Hser
      iapply HQ
      iexact HRp
    ipureintro; exact ⟨Hkey, Hsz⟩
  try simp only [ht4, ↓reduceIte]
  ihave Hout := (doOutV_get (GF := GF) Ht) $$ Hout
  ihave ⟨Hout, #Hseen⟩ := getOutV_ordQ γ p (opGetModel key opts) R V (sint.Z prev) Q r.get' err Hser $$ Hout
  try wp_auto
  cases err with
  | ok e =>
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlt HRs
    ileft
    iunfold getOutV at Hout
    iunfold getOutV
    icases Hout with (⟨%He0, -⟩ | ⟨%He1, Hrest⟩)
    · cases He0
    iright
    isplitr
    · ipureintro; exact ⟨He1.1, rfl⟩
    iexact Hrest
  | nil =>
    icases Hseen with (%Hne | #Hseen)
    · exact absurd rfl Hne
    iunfold ordSeen at Hseen
    icases Hseen with ⟨%h, %rv, #Hh, %Hhn, #Hrv, %Hrvlt, #HRrv, #Hor⟩
    try wp_auto
    wp_apply wp_RGet $$ [$r] as r
    try wp_auto
    have hz : sint.Z (W64 (rv : Int)) = (rv : Int) := by word
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hlt HRs
      ileft
      iexact Hout
    have Hne1 := Hif
    clear Hif
    wp_if_destruct
    · wp_apply wp_setPrevRev kv R (W64 (rv : Int)) $$ []
      · rw [hz]; iframe #
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hlt HRs
      ileft
      iexact Hout
    icases Hor with (%Hle | #HV)
    · exfalso
      apply Hne1
      word
    iunfold ordVfOk at HvfOk
    wp_apply HvfOk $$ %opv %r %prev [] as %err' %Herr'
    · iframe #
    cases err' with
    | nil => exact absurd rfl Herr'
    | ok e' =>
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hlt HRs
      iright
      iframe #
      ipureintro; exact ⟨Herr', rfl⟩

end proof

end EtcdGrove
end Perennial
