/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/serveCtx__close.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__close
public import Perennial.Spec.sync.Once__Do

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.serveCtx.close.wp_proof (wp_Do : sync.Once.Do.spec (GF := GF) (hG := hG)) :
    embed.serveCtx.close.spec (GF := GF) (hG := hG) := by
  intro Lc lg u sc
  wp_start as Hs
  iunfold embed.ownServeCtx at Hs
  icases Hs with ⟨%l, %ch, %γ, %mh, #Hbase, Hown, -, -, -, -, -, -, -, -, -, -, -, -, Honce, -⟩
  simp only [named]
  ihave #Hb := Hbase
  iunfold embed.isServeCtxBase at Hb
  icases Hb with ⟨-, -, -, -, #Hch, #Hchan, -⟩
  simp only [named]
  iapply fupd_wp
  imod sync.init_Once _ (ownChan γ Loc (.Buffered [])) (embed.isNoServers γ) (E := ⊤) $$ [$Honce $Hown] with #Hso
  imodintro
  wp_auto
  ipersist sctx
  wp_apply wp_Do _ (ownChan γ Loc (.Buffered [])) (embed.isNoServers γ) _ $$ [] as #Hcl
  · iframe Hso
    iintro %Ψ !> Ho HΨ
    wp_auto
    wp_bind (App (Val #(functions go.close _)) _)
    iapply chan.wp_close (V := Loc) ch γ $$ Hchan
    iintro -
    unfold closeAu
    iapply ncfupd_of_fupd
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists .Buffered []
    iframe Ho
    dsimp only
    iintro Ho
    imod Hmask with -
    imod inv_alloc (nroot.@"embed.serversC") ⊤ (ownChan γ Loc (.Closed [])) $$ [Ho] with #Hinv
    · inext; iexact Ho
    imodintro
    try wp_auto
    iapply HΨ
    unfold embed.isNoServers
    iexact Hinv
  try wp_auto
  iapply HΦ
  unfold embed.isClosedCtx
  iexists lg, ch, γ
  iframe Hbase Hcl

theorem embed.serveCtx.close.wp_proofServed (wp_Do : sync.Once.Do.spec (GF := GF) (hG := hG)) :
    embed.serveCtx.close.specServed (GF := GF) (hG := hG) := by
  intro lg sc ch γ γt S
  wp_start as ⟨#Hb, #Hsrv, Hcl⟩
  iunfold embed.isServeCtxBase at Hb
  icases Hb with ⟨-, -, -, -, #Hch, #Hchan, -⟩
  simp only [named]
  -- the first call makes the `Once`
  iapply fupd_wp
  ihave Hso : (|={⊤}=> embed.isCtxClosed sc γt) $$ [Hcl]
  · iunfold embed.ctxCloser at Hcl
    icases Hcl with (⟨%b, Honce, Ht⟩ | #Hc)
    · imod sync.init_Once _ (embed.serversTok γt ⟨b, false⟩) iprop(True) (E := ⊤) $$ [$Honce $Ht] with #Hso
      imodintro
      unfold embed.isCtxClosed
      iexists b
      iexact Hso
    · imodintro
      iexact Hc
  imod Hso with #Hso
  imodintro
  ihave #Hso1 := Hso
  iunfold embed.isCtxClosed at Hso1
  icases Hso1 with ⟨%b, #Hon⟩
  wp_auto
  ipersist sctx
  wp_apply wp_Do _ (embed.serversTok γt ⟨b, false⟩) iprop(True) _ $$ []
  · iframe Hon
    iintro %Ψ !> Ht HΨ
    wp_auto
    wp_bind (App (Val #(functions go.close _)) _)
    iapply chan.wp_close (V := Loc) ch γ $$ Hchan
    iintro -
    iapply embed.isServers_close γ γt S b
    iframe Hsrv Ht
    iintro -
    try wp_auto
    iapply HΨ
    itrivial
  try wp_auto
  iapply HΦ
  iexact Hso

end proof
end EtcdGrove
end Perennial
