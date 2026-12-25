/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/isMemberInitialized.lean`: `Exist`, `GetLogger`, `Unsaved`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.isMemberInitialized
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__GetLogger

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_WalDir

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.isMemberInitialized.wp_proof (wp_GetLogger : embed.Config.GetLogger.spec (GF := GF) (hG := hG)) :
    embed.isMemberInitialized.spec (GF := GF) (hG := hG) := by
  intro p dq c A B hdir
  wp_start as ⟨Hc, Hmu, Hask⟩
  wp_auto
  have hd : decide (c.WalDir' = go!"") = false := decide_eq_false hdir
  try simp only [hd]
  try wp_auto
  iunfold embed.memberAsk at Hask
  wp_apply Hask as %rb H
  cases rb
  · wp_auto
    iapply HΦ
    iframe Hc Hmu
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists false
    icases H with ⟨H, -⟩
    iexact H
  wp_auto
  iunfold embed.loggerSlot at Hmu
  wp_apply wp_GetLogger p dq c _ $$ [$Hpkg $Hc $Hmu] as ⟨Hc, Hmu⟩
  icases H with ⟨-, H⟩
  ihave H := H $$ []
  · ipureintro; rfl
  wp_apply H as %u %e H
  cases e with
  | nil =>
    wp_auto
    iapply HΦ
    iunfold embed.loggerSlot
    iframe Hc Hmu
    cases u
    · simp only [Bool.not_false, ↓reduceIte]
      icases H with ⟨-, H⟩
      iapply H
      ipureintro; rintro ⟨h, -⟩; cases h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      icases H with ⟨H, -⟩
      iexists true
      iexact H
  | ok ei =>
    wp_auto
    iapply HΦ
    iunfold embed.loggerSlot
    iframe Hc Hmu
    simp only [↓reduceIte]
    icases H with ⟨-, H⟩
    iapply H
    ipureintro; rintro ⟨-, h⟩; cases h

end proof

end EtcdGrove
end Perennial
