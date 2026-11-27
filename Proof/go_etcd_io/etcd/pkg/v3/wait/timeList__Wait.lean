/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/wait/timeList__Wait.lean`. Lean-first (no Rocq counterpart); the
request path's unit 4b.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.wait.timeList__Wait
public import Spec.go_etcd_io.etcd.pkg.v3.wait.deadlineHeap__push
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.wait.Assumptions]

theorem wait.timeList.Wait.wp_proof
    (hpush : wait.deadlineHeap.push.spec (GF := GF) (hG := hG)) :
    wait.timeList.Wait.spec (GF := GF) (hG := hG) := by
  intro tl P d
  wp_start as #Htl
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isTimeList at Htl
  icases Htl with ⟨%mref, #Hm, #Hmu, #Hmono, #Hcl, %Hrb⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HR⟩
  iunfold timeListR at HR
  icases HR with ⟨%last, %M, %sl, %xs, Hlast, HM, #Hlastp, Hh, Hho, Hrc, %Hxs, Hchs⟩
  (try wp_auto)
  wp_if_destruct
  · -- already triggered: `closec`
    ihave #Hcl' := Hcl
    iunfold waitClosecInit at Hcl'
    icases Hcl' with ⟨%cc, %γc, #Hcc, #Hcci, #Hccv⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hlast HM Hh Hho Hrc Hchs]
    · inext; iunfold timeListR; iexists last, M, sl, xs; iframe; iframe #; ipureintro; exact Hxs
    (try wp_auto)
    iapply HΦ
    iexists iprop(True)
    isplitr
    · iunfold waitBcast; iright; iexists γc; iframe #; iintro !>; itrivial
    iintro !> -
    iunfold waitMono at Hmono
    iapply Hmono $$ %last %d %Hif Hlastp
  wp_apply wp_map_lookup1 $$ [$HM] as HM
  cases hk : M !! d with
  | none =>
    simp only [Option.getD_none]
    wp_apply chan.wp_make1 (V := Unit) as %ch %γch ⟨#Hch, %_, Hoc⟩
    imod alloc_broadcast_chan (E := ⊤) (P d) γch ch $$ Hch Hoc with Hbc
    icases bcast_pending_unknown _ _ _ $$ Hbc with ⟨Hbc, #Hbu⟩
    (try wp_auto)
    wp_apply +noauto wp_mapInsert $$ [$HM] as HM
    -- (etcd-io/etcd#22495) `tl.h.push(deadline)`, with a time receipt for the new element
    wp_take_receipt as Hr1
    wp_apply hpush (tlHeapAddr tl) sl xs d $$ [Hh Hho] as ⟨%sl', %ys, Hh, Hho, %Hys⟩
    · iframe
    (try wp_auto)
    ihave Hrc : (⧗ ys.length : IProp GF) $$ [Hrc Hr1]
    · rw [Hys.length_eq, List.length_append, List.length_singleton]
      iapply (receipt_add (GF := GF) _ _).2; iframe
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hlast HM Hh Hho Hrc Hchs Hbc]
    · inext; iunfold timeListR; iexists last, _, sl', ys; iframe; iframe #
      isplitr
      · ipureintro
        have hdn : d ∉ xs := fun hm => by
          have := Hxs.2 d hm; rw [hk] at this; exact Bool.false_ne_true this
        refine ⟨Hys.nodup_iff.2 (List.nodup_append.2 ⟨Hxs.1, (by simp),
          fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact fun h => hdn (h ▸ ha)⟩), ?_⟩
        intro x hx
        rcases List.mem_append.1 (Hys.mem_iff.1 hx) with hx | hx
        · by_cases hxd : x = d
          · subst hxd; rw [GMap.lookup_insert]; rfl
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm hxd)]; exact Hxs.2 x hx
        · rw [List.mem_singleton] at hx; subst hx; rw [GMap.lookup_insert]; rfl
      iapply (BigSepM.bigSepM_insert (Φ := fun d ch =>
        iprop(∃ γ : ChanNames, ownBroadcastChan ch γ (P d) Broadcast.Pending)) hk).2
      iframe
    (try wp_auto)
    iapply HΦ
    iexists P d
    isplitr
    · iunfold waitBcast; ileft; iexists γch; iexact Hbu
    iintro !> H
    iexact H
  | some ch =>
    simp only [Option.getD_some]
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun d ch =>
        iprop(∃ γ : ChanNames, ownBroadcastChan ch γ (P d) Broadcast.Pending)) hk).1 $$ Hchs
      with ⟨⟨%γ, Hb⟩, Hchs⟩
    ihave #Hisch := ownBroadcastChan_is_chan _ _ _ _ $$ Hb
    ihave %Hnn := isChan_not_null _ _ _ $$ Hisch
    rw [decide_eq_false (show ¬ ch = chan.nil from Hnn)]
    wp_auto
    icases bcast_pending_unknown _ _ _ $$ Hb with ⟨Hb, #Hbu⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hlast HM Hh Hho Hrc Hchs Hb]
    · inext; iunfold timeListR; iexists last, M, sl, xs; iframe; iframe #
      isplitr
      · ipureintro; exact Hxs
      iapply Hchs; iexists γ; iexact Hb
    (try wp_auto)
    iapply HΦ
    iexists P d
    isplitr
    · iunfold waitBcast; ileft; iexists γ; iexact Hbu
    iintro !> H
    iexact H

end proof

end EtcdGrove
end Perennial
