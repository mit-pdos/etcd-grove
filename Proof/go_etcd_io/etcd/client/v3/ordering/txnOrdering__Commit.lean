/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ordering/txnOrdering__Commit.lean` (#101 item 8, 2026-12-21). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ordering.txnOrdering__Commit
public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__getPrevRev
public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__setPrevRev
public import Spec.go_etcd_io.etcd.client.v3.OpTxn
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Txn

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

theorem txnOrdering.Commit.wp_proof
    (wp_getPrevRev : kvOrdering.getPrevRev.spec (GF := GF) (hG := hG))
    (wp_setPrevRev : kvOrdering.setPrevRev.spec (GF := GF) (hG := hG))
    (wp_OpTxn : OpTxn.spec (GF := GF) (hG := hG))
    (wp_RTxn : OpResponse.Txn.spec (GF := GF) (hG := hG)) :
    txnOrdering.Commit.spec (GF := GF) (hG := hG) := by
  intro tp kv t v p γ wl dup R V B' b Q
  wp_start as ⟨Hlt, HB, Hpre⟩
  iunfold txnOrdB at HB
  icases HB with ⟨#HT, #Hkv, ⟨%ctx, %cd, #Hctxf, #Hctx, #Hce⟩, -, #Hobj, -, -, %csl, %tsl, %esl, %ts, %es,
    Hc, #Hcsl, Ht, #Htsl, He, #Hesl, %Hinv⟩
  iunfold ordObj at Hobj
  icases Hobj with ⟨#HKV, #Hview, ⟨%vf, #Hvf, #HvfOk⟩, #Hlk⟩
  iunfold kvViewAt at Hview
  icases Hview with ⟨-, -, -, #HDo, -⟩
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  wp_apply wp_getPrevRev kv R $$ [$Hlt] as %prev ⟨Hlt, #HRp⟩
  · iframe #
  try wp_auto
  wp_apply wp_OpTxn csl b.model.cmps tsl esl $$ [] as %op ⟨#Hopf, #Hopc, %Hops⟩
  · iframe #
  try wp_auto
  have Hpsz : OpT.pfxSizeOk p (.txn OpFull.txnInit b.model.cmps ts es) := by
    unfold OpT.pfxSizeOk
    exact ⟨Hinv.2.2.2.2.2.1, Hinv.2.2.2.2.2.2.1, Hinv.2.2.2.2.2.2.2⟩
  ihave #HopT : opTxnIsP (GF := GF) p op OpFull.txnInit b.model $$ []
  · iunfold opTxnIsP
    iexists ts, es
    isplitl
    · iapply (opTAtC_opTxn op b.model.cmps tsl esl ts es Hops)
      iframe #
    ipureintro
    exact ⟨Hinv.1, Hinv.2.1, Hpsz⟩
  ihave Hpre := Hpre $$ %(sint.Z prev) HRp
  ihave ⟨%Harm, Hpre⟩ := commitPreV_arm _ _ _ _ _ $$ Hpre
  wp_for
  try wp_auto
  have ht4 : OpFull.txnInit.t = W64 4 := rfl
  iunfold kvViewDo at HDo
  wp_apply HDo $$ %ctx %cd %op %OpFull.txnInit %b.model
      %(ordQ R V (sint.Z prev) (txnRevOf (txnWireOf (b.model.pfx p))) Q) [$Hlt Hpre] as %r %err ⟨Hlt, Hout⟩
  · simp only [ht4, ↓reduceIte]
    iframe #
    iexact Hpre
  try simp only [ht4, ↓reduceIte]
  icases Hout with ⟨%Hnil, Hout⟩
  ihave ⟨Hout, #Hseen⟩ := txnOutV_ordQ γ dup p b.model R V (sint.Z prev) Q r.txn' err Harm $$ Hout
  try wp_auto
  cases err with
  | ok e =>
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlt
    ileft
    iunfold txnOutV at Hout
    iunfold txnOutV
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
    wp_apply wp_RTxn $$ [$opResp] as opResp
    try wp_auto
    have hz : sint.Z (W64 (rv : Int)) = (rv : Int) := by word
    wp_if_destruct
    · rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.txnOrdering.ty)
        (m := go!"setPrevRev")]
      wp_call
      try wp_auto
      wp_apply wp_setPrevRev kv R (W64 (rv : Int)) $$ []
      · rw [hz]; iframe #
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hlt
      ileft
      iexact Hout
    · icases Hor with (%Hle | #HV)
      · exfalso; rw [hz] at Hif; omega
      iunfold ordVfOk at HvfOk
      wp_apply HvfOk $$ %op %r %prev [] as %err' %Herr'
      · iframe #
      cases err' with
      | nil => exact absurd rfl Herr'
      | ok e' =>
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe Hlt
        iright
        iframe #
        ipureintro; exact ⟨Herr', rfl⟩

end proof

end EtcdGrove
end Perennial
