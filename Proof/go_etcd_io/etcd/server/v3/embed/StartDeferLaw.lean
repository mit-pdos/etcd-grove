/-
Proof of the rules of `StartEtcd`'s deferred function (`StartDefer.lean`). (p2-su-start, 2026-12-25)
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartDefer
public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__close
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__Close
public import Proof.go_etcd_io.etcd.server.v3.embed.StartRange

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (serveCtx)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.startDefer.lawOk_holds : embed.startDefer.lawOk (GF := GF) (hG := hG) := by
  intro eP errP servingP e
  iintro %Φ ⟨e, err⟩ HΦ
  unfold embed.startDefer
  cases hd : decide (e = null)
  all_goals
    wp_auto
    iapply HΦ
    iframe

theorem embed.startDefer.lawFail_holds (Lp Lc : GoInterface → IProp GF) (wp_close : embed.serveCtx.close.spec (GF := GF) (hG := hG))
    (wp_Close : embed.Etcd.Close.specEarly (GF := GF) (hG := hG) Lp) :
    embed.startDefer.lawFail (GF := GF) (hG := hG) Lp Lc := by
  intro eP errP servingP e err c us u hoff hne herr
  iintro %Φ ⟨#Hpkg, e, err, serving, He⟩ HΦ
  unfold embed.startDefer
  iunfold embed.ownEtcdEarly at He
  iNamed He
  icases Esctxs with ⟨%sctxs, Esctxs, Hm⟩
  cases err with
  | nil => exact absurd rfl herr
  | ok ei => ?_
  rw [decide_eq_false hne]
  wp_auto
  -- the serving contexts, if there are any
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗ eP ↦ e ∗ embed.ownSctxs embed.isClosedCtx u sctxs)) $$ [e sctx Hm]
  · iunfold embed.ownSctxs at Hm
    icases Hm with (%hn | ⟨%sc, Hm, Hc⟩)
    · subst hn
      wp_apply embed.range_nil
      iframe e
      isplitr
      · ipureintro; rfl
      unfold embed.ownSctxs
      ileft; ipureintro; rfl
    iapply embed.range_single iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ sctx_ptr ↦ null ∗
      embed.ownServeCtx Lc c.logger' u sc) (embed.isClosedCtx sc) $$ [$Hm sctx Hc e]
    rotate_left
    · iframe Hpkg sctx Hc
      iintro ⟨Hm, Hc⟩
      isplitr
      · ipureintro; rfl
      iframe e
      unfold embed.ownSctxs
      iright; iexists sc; iframe
    iintro ⟨#Hpkg, sctx, Hc⟩
    wp_auto
    wp_apply wp_close Lc c.logger' u sc $$ [Hc] as Hc
    · iframe Hc
      try iPkgInit
    try wp_auto
    iframe Hc
    ipureintro; rfl
  iintro %w ⟨%hw, e, Hm⟩
  subst hw
  wp_auto
  wp_apply wp_Close e c us u $$ [Ecfg Emu Eonce Estop Eserver Eerrc Emetrics Etracing Epeers Eclients Esctxs Hm]
  · iframe #
    isplitr
    · ipureintro; exact hoff
    unfold embed.ownEtcdEarly
    simp only [named]
    iframe Ecfg Emu Eonce Estop Eserver Eerrc Emetrics Etracing Epeers Eclients; iframe #
    iexists sctxs; iframe Esctxs Hm
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
