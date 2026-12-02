/-
The send steps over `CSys` (the part `EpaxosStar/`'s own; `Epaxos/`'s `GhostSend.lean`'s `ep_sendUpdB`,
`ep_sendLostB`): `SendMsg` takes the head `m` of replica `i`'s outbox to `to` (`CStep.hand`) and either
writes the wire message `w` (`absMsg w = some m`) at the next position of the wire list, tagged with it in
the stream's relation (`netOk`), or drops it (writer `nil`, or a peer the code skipped: the lead's
decision (c′) on the `alive` reads, plan §12.9), tagged `none`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostSimple

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The streams' relation across a hand-over -/

/-- `S` after `SendMsg` took the head of `i`'s outbox to `to`. -/
def handed' (S : CSys) (i to : Nat) (rest : List (model.Msg WCmd)) : CSys :=
  { S with outbox := upd S.outbox i (upd (S.outbox i) to rest) }

theorem handed'_outbox_other (S : CSys) (i to : Nat) (rest : List (model.Msg WCmd)) (j t : Nat)
    (h : (j, t) ≠ (i, to)) : (handed' S i to rest).outbox j t = S.outbox j t := by
  simp only [handed']
  by_cases hj : j = i
  · subst hj; have : t ≠ to := fun e => h (by rw [e]); simp [this]
  · simp [hj]

theorem netOk_other {S : CSys} {i to : Nat} {rest : List (model.Msg WCmd)} {fr t : Nat}
    (h : (fr, t) ≠ (i, to)) {ws : List wmsg.Msg} {tags : List (Option Nat)} {dl : List Nat} :
    netOk (handed' S i to rest) fr t ws tags dl ↔ netOk S fr t ws tags dl := by
  unfold netOk
  rw [handed'_outbox_other S i to rest fr t h]
  rfl

theorem netOk_drop {S : CSys} {i to : Nat} {m : model.Msg WCmd} {rest : List (model.Msg WCmd)}
    {ws : List wmsg.Msg} {tags : List (Option Nat)} {dl : List Nat}
    (h : netOk S i to ws tags dl) (hob : S.outbox i to = m :: rest) :
    netOk (handed' S i to rest) i to ws (tags ++ [none]) dl := by
  obtain ⟨mid, hnet, hlen, htag, hnd, hiff⟩ := h
  refine ⟨mid ++ [m], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [handed', upd_same]; rw [hnet, hob]; simp
  · simp [hlen]
  · intro j k hj
    by_cases hjl : j < tags.length
    · rw [List.getElem?_append_left hjl] at hj
      obtain ⟨w, m', hw, hm, hab⟩ := htag j k hj
      exact ⟨w, m', hw, by rw [List.getElem?_append_left (by omega)]; exact hm, hab⟩
    · rw [List.getElem?_append_right (by omega)] at hj
      by_cases e : j - tags.length = 0
      · rw [e] at hj; simp at hj
      · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · simpa using hnd
  · intro k; rw [hiff k]; simp

theorem netOk_write {S : CSys} {i to : Nat} {m : model.Msg WCmd} {rest : List (model.Msg WCmd)}
    {ws : List wmsg.Msg} {tags : List (Option Nat)} {dl : List Nat} {w : wmsg.Msg}
    (h : netOk S i to ws tags dl) (hob : S.outbox i to = m :: rest) (hw : absMsg w = some m) :
    netOk (handed' S i to rest) i to (ws ++ [w]) (tags ++ [some ws.length]) dl := by
  obtain ⟨mid, hnet, hlen, htag, hnd, hiff⟩ := h
  refine ⟨mid ++ [m], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [handed', upd_same]; rw [hnet, hob]; simp
  · simp [hlen]
  · intro j k hj
    by_cases hjl : j < tags.length
    · rw [List.getElem?_append_left hjl] at hj
      obtain ⟨w', m', hw', hm, hab⟩ := htag j k hj
      have hk : k < ws.length := (hiff k).2 (Or.inl (List.mem_filterMap.2 ⟨some k,
        List.mem_of_getElem? hj, rfl⟩))
      exact ⟨w', m', by rw [List.getElem?_append_left hk]; exact hw',
        by rw [List.getElem?_append_left (by omega)]; exact hm, hab⟩
    · rw [List.getElem?_append_right (by omega)] at hj
      by_cases e : j - tags.length = 0
      · rw [e] at hj; simp at hj; subst hj
        refine ⟨w, m, by simp, ?_, hw⟩
        rw [List.getElem?_append_right (by omega), show j - mid.length = 0 by omega]; rfl
      · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · have hx : ws.length ∉ tags.filterMap id ++ dl := by
      intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact Nat.lt_irrefl _ ((hiff _).2 (Or.inl hm))
      · exact Nat.lt_irrefl _ ((hiff _).2 (Or.inr hm))
    have e : (tags ++ [some ws.length]).filterMap id ++ dl = tags.filterMap id ++ ws.length :: dl := by
      simp
    rw [e]
    exact (List.perm_middle).nodup_iff.2 (List.nodup_cons.2 ⟨hx, hnd⟩)
  · intro k
    have := hiff k
    simp only [List.length_append, List.length_singleton, List.filterMap_append, List.mem_append,
      List.filterMap_cons, List.filterMap_nil, id, List.mem_singleton]
    constructor
    · intro hk
      by_cases e : k = ws.length
      · exact Or.inl (Or.inr e)
      · rcases this.1 (by omega) with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    · rintro ((h | h) | h)
      · have := this.2 (Or.inl h); omega
      · omega
      · have := this.2 (Or.inr h); omega

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-- The stream `f → t`'s cell, taken out of the streams' part (the others re-read at `S'`, whose
relation there is `S`'s). -/
theorem netInvB_acc (γ : EpNames) (S S' : CSys) (f t : Nat) (hf : f < nR) (ht : t < nR)
    (hne : f ≠ t) (h : ∀ f' t', (f', t') ≠ (f, t) → netEntryB (GF := GF) γ S' f' t' = netEntryB γ S f' t') :
    netInvB (GF := GF) γ S ⊢ netEntryB γ S f t ∗ (netEntryB γ S' f t -∗ netInvB γ S') := by
  iintro H
  iunfold netInvB at H
  ihave ⟨Hrow, Hrows⟩ := BigSepL.bigSepL_lookup_acc_impl (range_getElem? hf) $$ H
  ihave ⟨Hc, Hrow⟩ := BigSepL.bigSepL_lookup_acc_impl (range_getElem? ht) $$ Hrow
  irevert Hc
  simp only [netCellB, hne, ite_false]
  iintro Hc
  iframe Hc
  iintro Hc
  ispecialize Hrow $$ %(fun _ to => netCellB (GF := GF) γ S' f to)
  ihave Hrow := Hrow $$ [] [Hc]
  · imodintro
    iintro %k %t' %hk %hkt H
    obtain ⟨rfl, -⟩ := range_getElem?_eq hk
    simp only []
    unfold netCellB
    rw [h f t' (by simp [hkt])]
    iexact H
  · simp only [netCellB, hne, ite_false]; iexact Hc
  iunfold netInvB
  iapply Hrows $$ %(fun _ fr => iprop([∗list] to ∈ List.range nR, netCellB (GF := GF) γ S' fr to)) [] Hrow
  imodintro
  iintro %k %f' %hk %hkf H
  obtain ⟨rfl, -⟩ := range_getElem?_eq hk
  simp only []
  iapply BigSepL.bigSepL_mono ?_ $$ H
  intro _ t' _
  unfold netCellB
  rw [h f' t' (by simp [hkf])]

theorem netEntryB_other (γ : EpNames) (S : CSys) (i to : Nat) (rest : List (model.Msg WCmd))
    (f' t' : Nat) (h : (f', t') ≠ (i, to)) :
    netEntryB (GF := GF) γ (handed' S i to rest) f' t' = netEntryB γ S f' t' := by
  unfold netEntryB
  congr 1; funext ws; congr 1; funext tags; congr 1; funext dl
  rw [show netOk (handed' S i to rest) f' t' ws tags dl = netOk S f' t' ws tags dl from
    propext (netOk_other h)]

theorem handed'_step (S : CSys) (i to : Nat) (m : model.Msg WCmd) (rest : List (model.Msg WCmd))
    (hob : S.outbox i to = m :: rest) : CStep S (handed' S i to rest) :=
  CStep.hand S i to m rest hob

/-- **The send update** a handler hands to `SendMsg(to, w)` for the head `m` of its outbox, `w` its
wire form: inside (at `⊤`, holding `r.M`), the code-level `hand` step, the protocol layer's half and
the framework's appended together, `w` tagged with its position. -/
theorem ep_sendUpdB (γ : EpNames) (N : Namespace) (i to : Nat) (m : model.Msg WCmd)
    (rest : List (model.Msg WCmd)) (w : wmsg.Msg) (hw : absMsg w = some m) (hne : i ≠ to) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ outboxFragB γ i to (m :: rest) -∗
      ∀ ms, sentHalf γ i to ms ={⊤}=∗ sentHalf γ i to (ms ++ [w]) ∗ outboxFragB γ i to rest := by
  iintro #Hinv Hob %ms Hh
  iinv Hinv with Hi Hclose
  iunfold epInvB at Hi
  icases Hi with ⟨%S, >Ha, >%hR, Hkv, Hfired, >Hn, Hops⟩
  ihave %hob := outbox_agreeB γ S i to _ $$ Ha Hob
  ihave %hit : ⌜i < nR ∧ to < nR⌝ $$ [Hob]
  · iunfold outboxFragB at Hob; icases Hob with ⟨%h, -⟩; ipureintro; exact h
  let S' := handed' S i to rest
  have hR' : CReachable S' := creachable_step hR (handed'_step S i to m rest hob)
  ihave ⟨He, Hn⟩ := netInvB_acc γ S S' i to hit.1 hit.2 hne
    (fun f' t' h => netEntryB_other γ S i to rest f' t' h) $$ Hn
  iunfold netEntryB at He
  icases He with ⟨%ws, %tags, %dl, Hc, %hok, Hd⟩
  ihave %he := sentHalf_agree $$ Hc Hh
  subst he
  imod sentHalf_append $$ Hc Hh with ⟨Hc, Hh⟩
  imod outbox_updateB γ S S' i to (m :: rest) (fun j t h => handed'_outbox_other S i to rest j t h)
    ⟨rfl, rfl, rfl, fun _ => List.Subperm.refl _⟩ ⟨rfl, rfl⟩ $$ Ha Hob with ⟨Ha, Hob⟩
  ihave Hn := Hn $$ [Hc Hd]
  · iunfold netEntryB
    iexists ws ++ [w], tags ++ [some ws.length], dl
    iframe Hc Hd
    ipureintro; exact netOk_write hok hob hw
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S'
    iframe Ha
    isplitr; · ipureintro; exact hR'
    iframe
    rw [show S'.fired = S.fired from rfl]; iexact Hfired
  imodintro
  iframe Hh
  simp [S', handed']
  iexact Hob

/-- `SendMsg` found the peer's writer `nil` (or the code skipped the peer): nothing written, the
code-level `hand` step, the message tagged as dropped. -/
theorem ep_sendLostB (γ : EpNames) (N : Namespace) (E : CoPset) (i to : Nat) (m : model.Msg WCmd)
    (rest : List (model.Msg WCmd)) (hE : ↑N ⊆ E) (hne : i ≠ to) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ outboxFragB γ i to (m :: rest) ={E}=∗ outboxFragB γ i to rest := by
  iintro #Hinv Hob
  iinv Hinv with Hi Hclose
  iunfold epInvB at Hi
  icases Hi with ⟨%S, >Ha, >%hR, Hkv, Hfired, >Hn, Hops⟩
  ihave %hob := outbox_agreeB γ S i to _ $$ Ha Hob
  ihave %hit : ⌜i < nR ∧ to < nR⌝ $$ [Hob]
  · iunfold outboxFragB at Hob; icases Hob with ⟨%h, -⟩; ipureintro; exact h
  let S' := handed' S i to rest
  have hR' : CReachable S' := creachable_step hR (handed'_step S i to m rest hob)
  ihave ⟨He, Hn⟩ := netInvB_acc γ S S' i to hit.1 hit.2 hne
    (fun f' t' h => netEntryB_other γ S i to rest f' t' h) $$ Hn
  iunfold netEntryB at He
  icases He with ⟨%ws, %tags, %dl, Hc, %hok, Hd⟩
  imod outbox_updateB γ S S' i to (m :: rest) (fun j t h => handed'_outbox_other S i to rest j t h)
    ⟨rfl, rfl, rfl, fun _ => List.Subperm.refl _⟩ ⟨rfl, rfl⟩ $$ Ha Hob with ⟨Ha, Hob⟩
  ihave Hn := Hn $$ [Hc Hd]
  · iunfold netEntryB
    iexists ws, tags ++ [none], dl
    iframe Hc Hd
    ipureintro; exact netOk_drop hok hob
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S'
    iframe Ha
    isplitr; · ipureintro; exact hR'
    iframe
    rw [show S'.fired = S.fired from rfl]; iexact Hfired
  imodintro
  simp [S', handed']
  iexact Hob

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
