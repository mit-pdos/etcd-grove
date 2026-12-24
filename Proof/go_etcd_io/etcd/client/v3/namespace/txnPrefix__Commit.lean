/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/txnPrefix__Commit.lean`. Lean-first.

The inner builder's `Commit` at the prefixed build (`TxnBuild.pfx q`), whose prefixed transaction at `p` is the
caller's at `p ++ q` (`TxnModel.pfx_append`); on success, `unprefixTxnResponse` strips `q` off the reply's keys,
each at least `q` long: the reply answers a transaction acting under `p ++ q`, so its keys have that prefix
(`TxnKeys.lean`: `txnResp_keysPfx`, from `opRespRel`'s put and delete keys, #100 GAP 4, ledger 2026-12-19), and
the two strips compose (`OpRespM.unpfxL_unpfxL`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__Commit
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixTxnResponse
public import Proof.go_etcd_io.etcd.client.v3.namespace.TxnKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem txnPrefix.Commit.wp_proof
    (wp_unprefix : kvPrefix.unprefixTxnResponse.spec (GF := GF) (hG := hG)) :
    txnPrefix.Commit.spec (GF := GF) (hG := hG) := by
  intro tp kv t p q γ wl dup B' b Q
  wp_start as ⟨#Hq, #Hts, Hlt, HB, Hpre, %Hok⟩
  iunfold txnPfxB at HB
  icases HB with ⟨HT, #Hkv, HB'⟩
  iunfold txnViewSpec at Hts
  icases Hts with ⟨-, -, -, #HCommit⟩
  have hW : (b.pfx q).model.pfx p = b.model.pfx (p ++ q) := by
    simp only [TxnBuild.pfx, TxnModel.pfx_append]
  wp_auto
  wp_apply HCommit $$ %(b.pfx q) %Q [$Hlt $HB' Hpre] as %resp %err ⟨Hlt, Hout⟩
  · rw [hW]; iexact Hpre
  iunfold txnOutV at Hout
  simp only [TxnModel.pfx_append]
  icases Hout with (⟨%Herr, %m, %σ, Hm, HQ, %Hfacts, Hlb⟩ | ⟨%Herr, Hke, Hd⟩)
  · subst Herr
    try wp_auto
    iunfold txnRespMsgK at Hm
    simp only [TxnRespM.unpfx]
    icases Hm with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhdr, Hsucc, #Hrs, #Hsl, Hks⟩
    have hkeys : OpRespM.keysGeL q.length (OpRespM.unpfxL p.length m.resps) :=
      OpRespM.keysGeL_unpfxL p q m.resps
        (txnResp_keysPfx (p ++ q) _ σ.kvs _ (txnWire_pfx_under (p ++ q) b.model) m.succeeded m.resps
          Hfacts.1 Hfacts.2.1)
    wp_apply wp_unprefix kv resp q sl ps (OpRespM.unpfxL p.length m.resps) $$ [$Hq $Hrs $Hsl $Hks] as Hks
    · iframe #
      ipureintro; exact hkeys
    try wp_auto
    iapply HΦ
    iframe Hlt
    iunfold txnOutV
    ileft
    isplitr
    · ipureintro; rfl
    iexists m, σ
    iframe HQ Hlb
    isplitl
    · iunfold txnRespMsgK
      simp only [TxnRespM.unpfx, List.length_append, ← OpRespM.unpfxL_unpfxL]
      isplitr
      · ipureintro; exact Hnn
      iexists h, sl, ps
      iframe Hsucc
      iframe #
      iexact Hks
    · ipureintro; exact Hfacts
  · obtain ⟨Hne, Hnull⟩ := Herr
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hlt
    iunfold txnOutV
    iright
    isplitr
    · ipureintro; exact ⟨Hne, rfl⟩
    isplitl [Hke]
    · iexact Hke
    iexact Hd

end proof

end EtcdGrove
end Perennial
