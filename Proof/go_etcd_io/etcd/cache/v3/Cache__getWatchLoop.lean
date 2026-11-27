/-
Proof of `Spec/Cache__getWatchLoop.lean`. Lean-first (no Rocq counterpart).

The loop's invariant: the demux's writer, in any state, with the revision bound's authority, the
wait-group token and the backoff (any duration: since etcd-io/etcd#22408 it starts at the
configured `InitialBackoff`, doubles and is capped at `MaxBackoff`; nothing the proof needs depends
on its value, `NewTimer` accepts any). Each `get` gets etcd's linearizability for the revision bound from the
client (`isEtcdKVE`), knowing etcd has reached it (`cacheBound`).
-/
module

public import Spec.go_etcd_io.etcd.cache.v3.Cache__getWatchLoop
public import Spec.go_etcd_io.etcd.cache.v3.Cache__getWatch
public import Spec.fmt.Printf
public import Spec.time.Duration__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

theorem Cache.getWatchLoop.wp_proof
    (wp_getWatch : Cache.getWatch.spec (GF := GF) (hG := hG))
    (wp_Printf : EtcdGrove.fmt.Printf.spec (GF := GF) (hG := hG))
    (wp_DurStr : EtcdGrove.time.Duration.String.spec (GF := GF) (hG := hG)) :
    Cache.getWatchLoop.spec (GF := GF) (hG := hG) := by
  intro c cf γr γd cap c0
  wp_start as ⟨#Hc, Hw, Hrun⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hc' := Hc
  iunfold isCacheFields at Hc'
  iNamed Hc'
  icases HisICtx with ⟨%ics, #Hctxi, -⟩
  ihave #Hctxi' := Hctxi
  iNamed Hctxi'
  ihave #Hcfg' := Hcfg
  iStructNamedPrefix Hcfg' "Cfg"
  ihave #Hclk := HisClock
  unfold isClock
  try wp_auto
  try ipersist c
  try ipersist ctx
  ihave HI : (∃ (c1 : DemuxCore) (d : _root_.Perennial.time.Duration),
      "Hw" ∷ cacheWriter cf γd cap c1 ∗ "Hrun" ∷ cacheWgLoopRunning cf ∗
      "Hbk" ∷ backoff_ptr ↦ d : IProp GF) $$ [Hw Hrun backoff]
  · iexists c0, _; simp only [named]; iframe
  wp_for HI
  -- `ctx.Err()`
  ihave #HErrU := HErr $$ %Broadcast.Unknown
  wp_apply HErrU as %err - -
  cases err with
  | ok e =>
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hrun
    iexists c1
    iframe
  | nil =>
  wp_auto
  -- `c.getWatch()`
  wp_apply wp_getWatch c cf γr γd cap c1 $$ [$Hpkg $Hc $Hw $Hrun]
    as %err ⟨%Hne, #HeS, Hrun, %c2, Hw⟩
  obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
    cases err with
    | nil => exact absurd rfl Hne
    | ok e => exact ⟨e, rfl⟩
  wp_auto
  -- `fmt.Printf(...)`
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ihave #HeS' : _root_.Perennial.fmt.stringMethodSpec e go!"Error" $$ []
  · rw [show _root_.Perennial.fmt.stringMethodSpec e go!"Error" = errorStringSpec e from rfl]
    iapply errStrOk_elim; iexact HeS
  wp_apply wp_Printf $$ [$Hfmt $Hsl] as %n %e2 -
  · try rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]
    try simp only [List.set_cons_succ, List.set_cons_zero]
    fmt_args_intro
    isplitr
    · fmt_arg_method; iapply EtcdGrove.time.Duration.String.argOk wp_DurStr
    isplitr
    · fmt_arg_method; simp only [_root_.Perennial.fmt.argOk]; iright; ileft
      isplitr
      · iexact HeS'
      · iapply errStrOk_methods; iexact HeS
    itrivial
  -- the backoff: `c.clock.NewTimer(backoff)`, then `select` on `ctx.Done()` and `timer.Chan()`
  try wp_auto
  wp_apply Hclk as %t #Ht
  ihave #Ht' := Ht
  unfold isTimer
  icases Ht' with ⟨#HChan, -, #HStop⟩
  wp_apply +noauto HDone as %ch1 %γ1 #Hdone
  try wp_auto
  wp_apply +noauto HChan as %tch %γt #Htch
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-ctx.Done()`: `timer.Stop()`, return
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch1, γ1
    isplit
    · ipureintro; rfl
    isplit
    · iapply context.isContextDone_is_chan $$ Hdone
    iapply context.isContextDone_receive _ _ _ _ $$ Hdone
    iintro -
    try wp_auto
    wp_apply HStop as %b -
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hrun
    iexists c2
    iframe
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-timer.Chan()`: double the backoff, capped at `MaxBackoff`, and loop
    simp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance,
      tch, γt
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Htch
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
    inext
    iintro %tm -
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iframe HΦ
      iexists c2, _
      simp only [named]
      iframe
    · try wp_auto
      wp_for_post
      iframe HΦ
      iexists c2, _
      simp only [named]
      iframe
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
