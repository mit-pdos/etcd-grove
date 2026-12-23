/-
Proof of `Spec/Cache__watchEvents.lean`. Lean-first (no Rocq counterpart).

The loop's invariant: the client watch's consumer at cursor `k` (at or above `rev - 1`), the
demux's writer at state `cc`, the stream continuing the watch at `k` and at `rev - 1`
(`CursorOk`), and the `applyErr` consumer, which has taken nothing. `readyOnce.Do(c.ready.Set)` is
Perennial's `Once.wp_Do` with the `Once`'s trivial resources. The watch runs in the internal
context itself.
-/
module

public import Proof.AbstractBullets
public import Spec.context.Err
public import Spec.go_etcd_io.etcd.cache.v3.Cache__watchEvents
public import Spec.go_etcd_io.etcd.cache.v3.demux__Broadcast
public import Spec.go_etcd_io.etcd.cache.v3.ready__Set
public import Spec.go_etcd_io.etcd.cache.v3.ready__Reset
public import Spec.go_etcd_io.etcd.client.v3.WatchResponse__Err
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WithProgressNotify
public import Spec.go_etcd_io.etcd.client.v3.WithCreatedNotify

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

/-! ## Pure lemmas -/

/-- The options of `watchEvents`'s watch make a prefix watch from `rev` that does not panic. -/
theorem watchEvents_opts (pfx : GoString) (rev : w64) :
    (opWatchModel pfx [withPrefixM, withRevM rev, withProgressNotifyM, withCreatedNotifyM]).isPrefixWatch
        pfx rev = true ∧
      ¬ opWatchPanics pfx [withPrefixM, withRevM rev, withProgressNotifyM, withCreatedNotifyM] := by
  by_cases h : pfx = []
  · subst h
    simp [opWatchModel, opWatchPanics, OpFull.watchPanics, op_simps, OpFull.isPrefixWatch]
  · simp [opWatchModel, opWatchPanics, OpFull.watchPanics, op_simps, OpFull.isPrefixWatch, h]

/-- The pure part of etcd's watch contract for a response that is not an error: one without
events that is no progress notification (the created notification), a progress notification, or
events. -/
def WatchCase (pfx : GoString) (k k' : w64) (r : RespModel) : Prop :=
  (r.events = [] ∧ r.isProgressNotify = false ∧ k' = k) ∨
  (r.isProgressNotify = true ∧ sint.Z k ≤ sint.Z r.hdrRev ∧ k' = r.hdrRev ∧
    sint.Z r.hdrRev < 2 ^ 63 - 1) ∨
  (r.events ≠ [] ∧ EvRevSorted r.events ∧
    (∀ e ∈ r.events, sint.Z k < sint.Z e.rev ∧ sint.Z e.rev < 2 ^ 63 - 1) ∧
    r.events.getLast?.map EvModel.rev = some k')

theorem isProgressNotify_false_of_events {r : RespModel} (h : r.events ≠ []) :
    r.isProgressNotify = false := by
  cases hp : r.isProgressNotify
  · rfl
  · exact absurd (isProgressNotify_events hp) h

/-- `Broadcast`'s premise on the response. -/
theorem watchCase_pre {pfx : GoString} {k k' : w64} {r : RespModel} (h : WatchCase pfx k k' r) :
    EvRevSorted r.events ∧ RespRevsBounded r := by
  rcases h with hc | hc | hc
  · unfold RespRevsBounded; rw [hc.1]
    exact ⟨List.Pairwise.nil, fun hp => absurd hp (by rw [hc.2.1]; decide), fun e he => by cases he⟩
  · unfold RespRevsBounded; rw [isProgressNotify_events hc.1]
    exact ⟨List.Pairwise.nil, fun _ => hc.2.2.2, fun e he => by cases he⟩
  · exact ⟨hc.2.1, fun hp => absurd hp (by rw [isProgressNotify_false_of_events hc.1]; decide),
      fun e he => (hc.2.2.1 e he).2⟩

/-! ## Separation-logic lemmas -/

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- A progress step from the cursor extends `TailOk`. -/
theorem tailOk_step (pfx : GoString) (last : Int) (k p : w64) :
    TailOk (GF := GF) pfx last k ∗ EtcdStep k p pfx [] ⊢ TailOk pfx last p := by
  unfold TailOk
  iintro ⟨(%h | ⟨%q, %hq, #Hs'⟩), #Hs⟩
  · iright; iexists k
    isplitr
    · ipureintro; exact h
    · iexact Hs
  · iright; iexists q
    isplitr
    · ipureintro; exact hq
    · iapply etcdStep_compose q k p pfx [] $$ [$Hs' $Hs]

/-- The new state after `Broadcast`: the writer's invariant, the stream continuing the watch
at the new cursor and at `rev - 1` (for a progress notification, from etcd's step to its
revision). -/
theorem watchEvents_after (pfx : GoString) (cap : Nat) (c : DemuxCore) (r : RespModel)
    (k k' rev : w64) (hinv' : DemuxInv cap (updResp cap c r))
    (hle : sint.Z (rev - W64 1) ≤ sint.Z k) (hcase : WatchCase pfx k k' r) :
    WriterOk (GF := GF) pfx c ∗ CursorOk pfx c k ∗ CursorOk pfx c (rev - W64 1) ∗
      □ (⌜r.isProgressNotify = true⌝ -∗ ⌜k = r.hdrRev⌝ ∨ EtcdStep k r.hdrRev pfx []) ⊢
    WriterOk pfx (updResp cap c r) ∗ CursorOk pfx (updResp cap c r) k' ∗
      CursorOk pfx (updResp cap c r) (rev - W64 1) ∗ ⌜sint.Z (rev - W64 1) ≤ sint.Z k'⌝ := by
  iintro ⟨#Hw, #Hk, #H0, #Hst⟩
  rcases hcase with hc | hc | hc
  · obtain ⟨hev, hnp, rfl⟩ := hc
    have hu : updResp cap c r = c := by
      unfold updResp; simp [hnp, hev]
    rw [hu]
    iframe Hw Hk H0
    ipureintro; exact hle
  · obtain ⟨hp, hkp, rfl, -⟩ := hc
    have hu : updResp cap c r = { c with maxRev := r.hdrRev } := by
      unfold updResp; simp [hp]
    rw [hu]
    have hl : ({ c with maxRev := r.hdrRev } : DemuxCore).lastRev = c.lastRev := rfl
    ihave #Hs := Hst $$ %hp
    ihave %Hkp := cursorOk_pure pfx c k $$ Hk
    ihave %H0p := cursorOk_pure pfx c (rev - W64 1) $$ H0
    iunfold CursorOk at Hk H0
    icases Hk with ⟨-, #Ht⟩
    icases H0 with ⟨-, #Ht0⟩
    ihave #Ht' : TailOk (GF := GF) pfx c.lastRev r.hdrRev $$ []
    · icases Hs with (%he | #Hs)
      · rw [← he]; iexact Ht
      · iapply tailOk_step pfx c.lastRev k r.hdrRev $$ [$Ht $Hs]
    unfold WriterOk CursorOk
    rw [hl]
    isplitl
    · iright; iexact Ht'
    isplitl
    · isplitr
      · ipureintro; exact ⟨Hkp.1, by have := Hkp.2; simp only; omega⟩
      · iexact Ht'
    isplitl
    · isplitr
      · ipureintro; exact H0p
      · iexact Ht0
    ipureintro; omega
  · obtain ⟨hne, -, hrevs, hlast⟩ := hc
    have hu : updResp cap c r = updCore cap c r.events := by
      unfold updResp; simp [isProgressNotify_false_of_events hne, hne]
    rw [hu] at hinv' ⊢
    obtain ⟨e, he, rfl⟩ : ∃ e, r.events.getLast? = some e ∧ e.rev = k' := by
      cases h : r.events.getLast? with
      | none => rw [h] at hlast; cases hlast
      | some e => rw [h] at hlast; exact ⟨e, rfl, Option.some.inj hlast⟩
    obtain ⟨b, hb, hbr⟩ := splitBatches_last_rev r.events e he
    have hl : (updCore cap c r.events).lastRev = sint.Z e.rev := by
      unfold DemuxCore.lastRev updCore
      simp only [List.getLast?_append, hb, Option.some_or, hbr]
    have hmax : (updCore cap c r.events).maxRev = e.rev := by
      unfold updCore; simp only [he]
    have hbase : (updCore cap c r.events).base = c.base := rfl
    have hmin : (updCore cap c r.events).minRev ≠ W64 0 := by
      intro h
      have hs := (hinv'.uninit h).1
      unfold updCore at hs
      simp only [List.append_eq_nil_iff, splitBatches_eq_nil_iff] at hs
      exact hne hs.2
    have hke : sint.Z k < sint.Z e.rev := (hrevs e (List.mem_of_getLast? he)).1
    ihave %Hkp := cursorOk_pure pfx c k $$ Hk
    ihave %H0p := cursorOk_pure pfx c (rev - W64 1) $$ H0
    unfold WriterOk CursorOk CursorPure
    rw [hl, hmax, hbase]
    isplitl
    · iright; iapply tailOk_of_le; exact Int.le_refl _
    isplitl
    · isplitr
      · ipureintro; exact ⟨hmin, by have := Hkp.2; omega⟩
      · iapply tailOk_of_le; exact Int.le_refl _
    isplitl
    · isplitr
      · ipureintro; exact ⟨hmin, H0p.2⟩
      · iapply tailOk_of_le; omega
    ipureintro; omega

/-- An exact chain from the watch: each batch certified from the previous one's revision. -/
theorem watchChain_certChain (pfx : GoString) (p : w64) (bs : List Batch) :
    watchChain (GF := GF) pfx p bs ⊢ certChain (etcdStepCert pfx) (sint.Z p) bs := by
  induction bs generalizing p with
  | nil => iintro _; iapply certChain_nil
  | cons b bs ih =>
    unfold watchChain
    rw [certChain_cons, etcdStepCert_cert]
    iintro ⟨#Hb, %Hlt, H⟩
    isplitl []
    · iexists p
      isplitr
      · ipureintro; exact ⟨Int.le_refl _, Hlt⟩
      imodintro
      iexact Hb
    iapply ih (batchRev b) $$ H

/-- The watch's chain from the cursor `k` is a certificate chain from the stream's last batch
`last`, when nothing changed between `last` and `k` (`TailOk`) and the first batch is above
`last`. -/
theorem watchChain_certChain_tail (pfx : GoString) (last : Int) (k : w64) (bs : List Batch)
    (habove : ∀ b, bs.head? = some b → last < sint.Z (batchRev b)) :
    TailOk (GF := GF) pfx last k ∗ watchChain pfx k bs ⊢ certChain (etcdStepCert pfx) last bs := by
  cases bs with
  | nil => iintro _; iapply certChain_nil
  | cons b bs =>
    have hab := habove b rfl
    unfold watchChain
    rw [certChain_cons, etcdStepCert_cert]
    iintro ⟨#Ht, #Hb, %Hlt, H⟩
    isplitl []
    · unfold TailOk
      icases Ht with (%hle | ⟨%q, %hq, #Hs⟩)
      · iexists k
        isplitr
        · ipureintro; exact ⟨hle, hab⟩
        imodintro
        iexact Hb
      · iexists q
        isplitr
        · ipureintro; exact ⟨hq, hab⟩
        imodintro
        unfold etcdStepCertBody
        icases Hb with ⟨%cs, #Hm, #Hstep, %Hst, #Hre⟩
        iexists cs
        iframe Hm Hre
        isplitl
        · iapply etcdStep_compose q k (batchRev b) pfx cs $$ [$Hs $Hstep]
        · ipureintro; exact Hst
    iapply watchChain_certChain pfx (batchRev b) bs $$ H

/-- etcd's watch contract for a response that is not an error: its pure part, the chain of
its batches from the cursor, and, for a progress notification, that etcd has reached its
revision. -/
theorem watchRespOk_case (pfx : GoString) (k k' : w64)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) (hne : ¬ watchErr v) :
    watchRespOk (GF := GF) pfx k k' v r ⊢
      ⌜WatchCase pfx k k' r⌝ ∗ watchChain pfx k (splitBatches r.events) ∗
        □ (⌜r.isProgressNotify = true⌝ -∗ etcdReached r.hdrRev) ∗
        □ (⌜r.isProgressNotify = true⌝ -∗ ⌜k = r.hdrRev⌝ ∨ EtcdStep k r.hdrRev pfx []) := by
  unfold watchRespOk
  iintro (⟨%H, -⟩ | %H | ⟨%H, #Hs, #Hre⟩ | ⟨%H, #Hc⟩)
  · exact absurd H.1 hne
  · isplitr
    · ipureintro; exact Or.inl H.2
    isplitr
    · rw [H.2.1]; unfold splitBatches watchChain; itrivial
    isplitr
    · imodintro; iintro %Hp
      rw [H.2.2.1] at Hp
      cases Hp
    imodintro; iintro %Hp
    rw [H.2.2.1] at Hp
    cases Hp
  · isplitr
    · ipureintro; exact Or.inr (Or.inl H.2)
    isplitr
    · rw [isProgressNotify_events H.2.1]; unfold splitBatches watchChain; itrivial
    isplitr
    · imodintro; iintro -; iexact Hre
    imodintro; iintro -; iexact Hs
  · isplitr
    · ipureintro; exact Or.inr (Or.inr H.2)
    iframe Hc
    isplitr
    · imodintro; iintro %Hp
      rw [isProgressNotify_false_of_events H.2.1] at Hp
      cases Hp
    imodintro; iintro %Hp
    rw [isProgressNotify_false_of_events H.2.1] at Hp
    cases Hp

/-- The close error of a response etcd's watch contract allows (`watchRespOk`) is one grpc's
`status` accepts (`statusErrOk`; its `Error()` returns some string): the contract says so of an
error response, and any other has none. -/
theorem watchRespOk_closeErr (pfx : GoString) (k k' : w64)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) :
    watchRespOk (GF := GF) pfx k k' v r ⊢ statusErrOk v.closeErr' := by
  unfold watchRespOk
  iintro (⟨%H, #He⟩ | %H | ⟨%H, -⟩ | ⟨%H, -⟩)
  · iexact He
  all_goals
    have hn : v.closeErr' = GoInterface.nil :=
      Classical.byContradiction fun h => H.1 (Or.inl h)
    rw [hn]; iapply statusErrOk_nil

/-- `context.errStringOk` (`Spec/context/Err.lean`) is the cache's `errStrOk`. -/
theorem errStrOk_of_ctx (err : GoInterface) :
    EtcdGrove.context.errStringOk (GF := GF) err ⊢ errStrOk err := by
  unfold EtcdGrove.context.errStringOk errStrOk _root_.Perennial.fmt.stringMethodSpec errorStringSpec
  iintro #H
  iexact H

/-- `TailOk` is quiet: nothing under the prefix after `last` up to the cursor
(`etcdStep_restrict`). -/
theorem tailOk_quiet (pfx : GoString) (last : Int) (p : w64) :
    TailOk (GF := GF) pfx last p ⊢ etcdQuiet pfx last (sint.Z p) := by
  unfold TailOk
  iintro (%h | ⟨%q, %hq, #Hs⟩)
  · iapply etcdQuiet_nil pfx last _ h
  · unfold etcdQuiet
    imodintro
    iintro %x %hx
    iexists q
    isplitr
    · ipureintro; exact hq
    iapply (etcdStep_restrict q q x p pfx [] (Int.le_refl _) (by omega)
      (by rcases Int.lt_or_eq_of_le hx.2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨by word, rfl⟩))
    iexact Hs

/-- What `Broadcast` asks of the caller: the response's certificate, from the stream's state
`c` continuing the watch at the cursor `k`. -/
theorem watchEvents_respCert (pfx : GoString) (cap : Nat) (c : DemuxCore) (r : RespModel)
    (k k' : w64) (hinv : DemuxInv cap c)
    (hcase : WatchCase pfx k k' r) :
    CursorOk (GF := GF) pfx c k ⊢ watchChain pfx k (splitBatches r.events) -∗
      □ (⌜r.isProgressNotify = true⌝ -∗ etcdReached r.hdrRev) -∗
      □ (⌜r.isProgressNotify = true⌝ -∗ ⌜k = r.hdrRev⌝ ∨ EtcdStep k r.hdrRev pfx []) -∗
      ⌜c.minRev ≠ W64 0 ∧ validRevisions r c.maxRev = true⌝ -∗
        respCert (etcdStepCert pfx) c r := by
  iintro #Hk #Hc #Hpr #Hps %Hv
  ihave %Hkp := cursorOk_pure pfx c k $$ Hk
  iunfold CursorOk at Hk
  icases Hk with ⟨-, #Ht⟩
  rcases hcase with hc | hc | hc
  · unfold respCert
    rw [hc.2.1, hc.1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  · unfold respCert
    rw [hc.1]
    simp only [↓reduceIte]
    isplitr
    · ipureintro
      have := Hkp.2
      omega
    isplitr
    · rw [etcdStepCert_prog]
      imodintro
      iapply Hpr
      ipureintro; trivial
    ihave #Ht' : TailOk pfx c.lastRev r.hdrRev $$ []
    · icases Hps $$ %trivial with (%he | #Hs)
      · rw [← he]; iexact Ht
      · iapply tailOk_step pfx c.lastRev k r.hdrRev $$ [$Ht $Hs]
    rw [show (etcdStepCert (GF := GF) pfx).quiet c.lastRev (sint.Z r.hdrRev) =
      etcdQuiet pfx c.lastRev (sint.Z r.hdrRev) from rfl]
    imodintro
    iapply tailOk_quiet pfx c.lastRev r.hdrRev $$ Ht'
  · obtain ⟨hne, -, hrevs, -⟩ := hc
    unfold respCert
    rw [isProgressNotify_false_of_events hne]
    simp only [Bool.false_eq_true, ↓reduceIte, hne]
    have hvr := Hv.2
    unfold validRevisions at hvr
    rw [isProgressNotify_false_of_events hne] at hvr
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hvr
    iapply watchChain_certChain_tail pfx c.lastRev k _ ?_ $$ [$Ht $Hc]
    intro b hb
    obtain ⟨x, hx, hxr⟩ := splitBatches_rev_mem r.events b (List.mem_of_mem_head? hb)
    rw [← hxr]
    have hmx := hvr x hx
    have hkx := (hrevs x hx).1
    unfold DemuxCore.lastRev
    cases hl : c.stream.getLast? with
    | none => dsimp only; have := Hkp.2; omega
    | some b' =>
      dsimp only
      have := hinv.stream_le b' (List.mem_of_getLast? hl)
      omega

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

theorem Cache.watchEvents.wp_proof
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_WithProgressNotify : WithProgressNotify.spec (GF := GF) (hG := hG))
    (wp_WithCreatedNotify : WithCreatedNotify.spec (GF := GF) (hG := hG))
    (wp_Set : ready.Set.spec (GF := GF) (hG := hG))
    (wp_Err : WatchResponse.Err.spec (GF := GF) (hG := hG))
    (wp_Reset : ready.Reset.spec (GF := GF) (hG := hG))
    (wp_Broadcast : demux.Broadcast.spec (GF := GF) (hG := hG))
    (wp_ctxErr : EtcdGrove.context.Err.spec (GF := GF) (hG := hG)) :
    Cache.watchEvents.spec (GF := GF) (hG := hG) := by
  intro c cf γr γd cap rev aec γa P Ws Wc ro c0
  wp_start as ⟨#Hc, #Hae, Haec, #Honce, Hw, %Hrev, #Hrd0, #Hk0⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  unfold isCacheFields
  iNamed Hc
  icases HisICtx with ⟨%ics, #Hctxi, #HoCi, #Hcci⟩
  ihave #Hctxi' := Hctxi
  iNamed Hctxi'
  imod monoNatLbOwn_0 (GF := GF) γr.epoch with #Hlb0
  ihave #Hlb0' : readyEpochLb γr 0 $$ []
  · iunfold readyEpochLb; iexact Hlb0
  wp_auto
  wp_apply wp_WithPrefix as %f1 #Hf1
  wp_apply wp_WithRev rev as %f2 #Hf2
  wp_apply wp_WithProgressNotify as %f3 #Hf3
  wp_apply wp_WithCreatedNotify as %f4 #Hf4
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  wp_auto
  generalize hsl : slice.mk sl _ _ = optsSl
  have hfs : (([f1, zero_val GoFunc, zero_val GoFunc, zero_val GoFunc].set
      (sint.nat (W64 (0 + 1))) f2).set (sint.nat (W64 (0 + 1 + 1))) f3).set
      (sint.nat (W64 (0 + 1 + 1 + 1))) f4 = [f1, f2, f3, f4] := rfl
  ihave #Hopts : optsAt optsSl ([withPrefixM, withRevM rev, withProgressNotifyM,
      withCreatedNotifyM] : List (OpFull → OpFull)) $$ []
  · iunfold optsAt
    iexists _
    iframe Hsl
    isplitr
    · ipureintro; rw [hfs]; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rw [hfs] at Hf
    rcases i with _ | _ | _ | _ | i
    · cases Hf; cases Hg; iexact Hf1
    · cases Hf; cases Hg; iexact Hf2
    · cases Hf; cases Hg; iexact Hf3
    · cases Hf; cases Hg; iexact Hf4
    · simp at Hf
  iunfold isEtcdWatcher at HisWatcher
  ihave #HW := HisWatcher $$ %cf.ictx %ics
    %cf.pfx %optsSl
    %([withPrefixM, withRevM rev, withProgressNotifyM, withCreatedNotifyM] : List (OpFull → OpFull))
    %rev
  wp_apply HW $$ [] as %wch %γw ⟨#Hwch, Hcons⟩
  · iframe Hctxi HoCi Hopts Hrd0
    ipureintro
    exact ⟨(watchEvents_opts cf.pfx rev).1, (watchEvents_opts cf.pfx rev).2, Hrev,
      cacheWatch_size rev Hpfx⟩
  try ipersist c
  try ipersist readyOnce
  try ipersist applyErr
  try ipersist rev
  try ipersist watchCh
  ihave HI : (∃ (k : w64) (n : Nat) (cc : DemuxCore),
      "Hcons" ∷ etcdWatchConsumer γw n k ∗ "Hw" ∷ cacheWriter cf γd cap cc ∗
      "Haec" ∷ handoffConsumer γa false ∗
      "%Hle" ∷ ⌜sint.Z (rev - W64 1) ≤ sint.Z k⌝ ∗ "#Hkc" ∷ CursorOk cf.pfx cc k ∗
        "#Hk0c" ∷ CursorOk cf.pfx cc (rev - W64 1) : IProp GF)
    $$ [Hcons Hw Haec]
  · iexists rev - W64 1, 0, c0
    simp only [named]
    iframe Hcons Hw Haec
    isplitr
    · ipureintro; exact Int.le_refl _
    isplitr
    · iexact Hk0
    iexact Hk0
  wp_for HI
  wp_apply +noauto HDone as %ch1 %γ1 #Hdone
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-c.internalCtx.Done()`: return `ctx.Err()`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch1, γ1
    isplit
    · ipureintro; rfl
    isplit
    · iapply context.isContextDone_is_chan $$ Hdone
    iapply context.isContextDone_receive _ _ _ _ $$ Hdone
    iintro -
    wp_auto
    ihave #HErrU := wp_ctxErr _ _ Broadcast.Unknown $$ Hctxi
    wp_apply HErrU as %err - #HcS
    wp_for_post
    iapply HΦ
    iexists cc
    iframe Hw
    isplitr
    · iexact Hk0c
    ileft; iframe Haec; iapply errStrOk_of_ctx; iexact HcS
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-watchCh`
    simp only [chan.blockingClausePre]
    iexists go_etcd_io.etcd.client.v3.WatchResponse, inferInstance, inferInstance, inferInstance,
      inferInstance, wch, γw.spsc.chanName
    isplit
    · ipureintro; rfl
    isplit
    · iunfold isEtcdWatchChan at Hwch; icases Hwch with ⟨%Pw, #Hsp, -⟩
      iunfold isSpsc at Hsp; icases Hsp with ⟨$, -⟩
    iapply etcdWatch_recv_au wch γw cf.pfx n k _ $$ Hwch [$Hlc1 $Hlc2] Hcons
    inext
    iintro %v %ok H
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases H with %Hv
      wp_auto
      wp_for_post
      iapply HΦ
      iexists cc
      iframe Hw
      isplitr
      · iexact Hk0c
      ileft; iframe Haec; iapply errStrOk_nil
    simp only [↓reduceIte]
    imod H with ⟨%r, %k', #Hr, #Hok, Hcons⟩
    wp_auto
    wp_apply sync.Once.wp_Do ro iprop(True) iprop(True) _ $$ [$Hsync $Honce]
    · imodintro
      iintro %Ψ - HΨ
      wp_apply wp_Set cf.ready γr 0 $$ [$HisReady $Hlb0'] as -
      iapply HΨ
      itrivial
    ihave #Hcse := watchRespOk_closeErr $$ Hok
    wp_apply wp_Err resp_ptr v (DFrac.own 1) $$ [$resp $Hcse] as %err ⟨resp, %Herr, #HwE, -, -⟩
    cases err with
    | ok e =>
      -- `resp.Err() != nil`: reset `ready`, return the error
      wp_auto
      wp_apply wp_Reset cf.ready γr 0 $$ [$HisReady $Hlb0'] as -
      wp_for_post
      iapply HΦ
      iexists cc
      iframe Hw
      isplitr
      · iexact Hk0c
      ileft; iframe Haec; iapply HwE; iapply errStrOk_of_statusErrOk; iexact Hcse
    | nil =>
    have hnw : ¬ watchErr v := by
      have h := Herr.1 rfl
      unfold watchErr
      rintro (h' | h' | h') <;> simp_all
    icases watchRespOk_case cf.pfx k k' v r hnw $$ Hok with ⟨%Hcase, #Hch, #Hpr, #Hps⟩
    unfold cacheWriter
    icases Hw with ⟨Hdw, #Hwo, %B, Hbd⟩
    icases demuxWriter_inv $$ Hdw with ⟨Hdw, %Hinv⟩
    ihave #Hcert0 := watchEvents_respCert cf.pfx cap cc r k k' Hinv Hcase $$ Hkc Hch Hpr Hps
    imod respCert_cacheCert_cond cf cc r B _ $$ [$Hcert0 $Hbd] with ⟨%B', #Hcert, Hbd⟩
    wp_auto
    wp_apply wp_Broadcast cf.demux γd cap (cacheCert cf) cc v r
      $$ [$HisDemux $Hdw $Hr $Hcert] as %berr ⟨#HbS, Hb⟩
    · ipureintro; exact watchCase_pre Hcase
    cases hb : broadcastCore cap cc r with
    | none =>
      icases Hb with ⟨Hdw, %Hberr⟩
      obtain ⟨e, rfl⟩ := Hberr
      wp_auto
      wp_apply wp_Reset cf.ready γr 0 $$ [$HisReady $Hlb0'] as -
      wp_for_post
      iapply HΦ
      iexists cc
      iframe Hdw
      isplitl [Hbd]
      · isplitr
        · iexact Hwo
        iexists B'; iexact Hbd
      isplitr
      · iexact Hk0c
      ileft; iframe Haec; iexact HbS
    | some c' =>
      have hc' : c' = updResp cap cc r := by
        unfold broadcastCore at hb
        split at hb
        · cases hb
        split at hb
        · cases hb
        exact (Option.some.inj hb).symm
      subst hc'
      icases Hb with ⟨Hdw, %Hberr⟩
      subst Hberr
      icases demuxWriter_inv $$ Hdw with ⟨Hdw, %Hinv'⟩
      ihave Ha := watchEvents_after cf.pfx cap cc r k k' rev Hinv' Hle Hcase $$ [$Hwo $Hkc $Hk0c $Hps]
      icases Ha with ⟨#Hwo', #Hkc', #Hk0c', %Hle'⟩
      wp_auto
      wp_for_post
      iframe HΦ «$res0»
      iexists k', n + 1, updResp cap cc r
      simp only [named]
      iframe Hcons Hdw Haec
      isplitl [Hbd]
      · isplitr
        · iexact Hwo'
        iexists B'; iexact Hbd
      isplitr
      · ipureintro; exact Hle'
      isplitr
      · iexact Hkc'
      iexact Hk0c'
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-applyErr`: reset `ready`, return what was received
    simp only [chan.blockingClausePre]
    iexists GoError, inferInstance, inferInstance, inferInstance, inferInstance, aec,
      γa.chanName
    isplit
    · ipureintro; rfl
    isplit
    · iunfold isHandoff at Hae; icases Hae with ⟨$, -⟩
    iapply handoff_rcv_au γa aec P Ws Wc false _ $$ Hae Hlc1 Haec
    inext
    iintro %v %ok ⟨Haec, Hgot⟩
    wp_auto
    wp_apply wp_Reset cf.ready γr 0 $$ [$HisReady $Hlb0'] as -
    wp_for_post
    iapply HΦ
    iexists cc
    iframe Hw
    isplitr
    · iexact Hk0c
    iright
    iframe Haec
    cases ok
    · simp only [handoffGot, Bool.false_eq_true, ↓reduceIte]
      icases Hgot with ⟨%Hv, HWc⟩
      iright
      iframe HWc
      ipureintro; exact Hv
    · simp only [handoffGot, Bool.false_eq_true, ↓reduceIte]
      ileft; iexact Hgot
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
