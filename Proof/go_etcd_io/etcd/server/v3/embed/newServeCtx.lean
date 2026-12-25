/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/newServeCtx.lean`. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.newServeCtx
public import Spec.context.WithCancelBackground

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

theorem embed.newServeCtx.wp_proof
    (wp_WithCancel : context.WithCancelBackground.spec (GF := GF) (hG := hG)) :
    embed.newServeCtx.spec (GF := GF) (hG := hG) := by
  intro lg
  wp_start as #Hlg
  ihave %hlg := zapLoggerOk_ne_null $$ Hlg
  wp_auto
  wp_apply context.wp_Background
  try wp_auto
  wp_apply wp_WithCancel $$ [] as %ctx %γx %cancel ⟨#Hcancel, #Hctx, -⟩
  try wp_auto
  rw [decide_eq_false hlg]
  try wp_auto
  wp_apply wp_map_make1 (K := GoString) (V := GoInterface) as %mh Hmh
  try wp_auto
  wp_apply chan.wp_make2 (V := Loc) (W64 2) as %ch %γ ⟨#Hch, %hcap, Hown⟩
  · ipureintro; decide
  try wp_auto
  iapply HΦ $$ %_ %ctx %γx %cancel %mh %ch %γ
  unfold embed.newCtxOf embed.cancelOk
  iframe Hmh Hown Hctx Hch
  isplitl
  · iassumption
  isplitl
  · unfold context.cancelSpec
    imodintro
    iintro %Ψ HΨ
    iapply Hcancel $$ [] [HΨ]
    · imodintro; itrivial
    inext; iintro -; iexact HΨ
  ipureintro; exact hcap

end proof
end EtcdGrove
end Perennial
