/-
# The volatile divergence clause's laws (2026-11-30, #66 tier 2, T2 stage 1b: F4)

`cutWitV γ id D0 b l` (`GhostState.lean`): every position of the volatile log `(b, l)` new to the
last cut's durable state `D0` has a witness (`witE`). Here, how each log-changing step keeps it and
how the cut uses it:

* `cutWitV_reset`: at a cut, against the cut's own state (nothing is new to it);
* `cutWitV_ext`, `cutWitV_append_self`: a leader's append (`propose`, `win`), witnessed by the
  leader's own full log;
* `cutWitV_accept`: an accepted `MsgApp` (`app_accept`), witnessed by the message's leader;
* `cutWitV_restore`: a restored `MsgSnap` (`snap_restore`), the base witnessed with the leader's
  commit;
* `cutWitV_cut`: at the cut, the batch's first new position's witness as `cutWitM` (what the lag
  cut laws take), given F3 of every message (stage 2's `isMessage_msgF3`, a hypothesis until then)
  and the `RawNode`'s (H1) a pending snapshot is the volatile base, (H2) without one, the batch's
  first entry is in the volatile log (stage 3).

The packet's "T2" (`notes/kvraft-noatomic-packet.md`); `/shared/tmp/i66/tier2-plan.md` 2.4.
-/
module

public import Proof.go_etcd_io.raft.v3.Protocol.EnterCutLag

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- A position at or above a durable state's base reads its log as its full log `F`. -/
theorem durFull_termAt (S : RaftState) (F : List EntryM) (j : w64) :
    DurFull S F → uint.Z S.base.index' ≤ uint.Z j →
    plogTermAt S.base S.ents j = plogTermAt base0 F j := by
  intro ⟨He, Hf⟩ Hj
  have h := full_term_at S.base (F.take (uint.nat S.base.index')) (F.drop (uint.nat S.base.index'))
    j Hf Hj
  rw [List.take_append_drop] at h
  rw [He, h]

/-- A position of a durable state's full log is not new to it. -/
theorem not_DNew_of_full (D0 : RaftState) (F : List EntryM) (f : entryID) :
    DurFull D0 F → plogTermAt base0 F f.index' = some f.term' → ¬ DNew D0 f := by
  intro HD Hf ⟨Hlt, Hne⟩
  exact Hne (by rw [durFull_termAt D0 F f.index' HD (by omega), Hf])

/-- The entries `truncateAndAppend` leaves are the log's or the batch's. -/
theorem plogTruncateAppend_mem (b : entryID) (es ents : List EntryM) (e : EntryM) :
    e ∈ plogTruncateAppend b es ents → e ∈ es ∨ e ∈ ents := by
  cases ents with
  | nil => intro h; simp only [plogTruncateAppend] at h; exact Or.inl h
  | cons e0 rest =>
    intro h
    simp only [plogTruncateAppend] at h
    rcases List.mem_append.1 h with h1 | h1
    · exact Or.inl (List.mem_of_mem_take h1)
    · exact Or.inr h1

/-- The entries `maybeAppend` leaves are the log's or the batch's. -/
theorem plogMaybeAppend_mem (b : entryID) (es : List EntryM) (prev : entryID) (ents : List EntryM)
    (li : w64) (es' : List EntryM) :
    plogMaybeAppend b es prev ents = some (li, es') → ∀ e ∈ es', e ∈ es ∨ e ∈ ents := by
  unfold plogMaybeAppend
  split
  · intro h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro e he
    split at he
    · exact Or.inl he
    · rcases plogTruncateAppend_mem b es _ e he with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_of_mem_drop h1)
  · intro h; cases h

end pure

section laws
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

instance witE_persistent (γ : RaftNames) (id : w64) (D0 : RaftState) (f : entryID) (b : Bool) :
    Persistent (witE (GF := GF) γ id D0 f b) := by
  unfold witE; infer_instance

/-- F3 of an append request. -/
theorem msgF3_app (γ : RaftNames) (m : Msg) :
    m.ty = .app →
    ⊢ msgF3 (GF := GF) γ m -∗ ⌜∀ e ∈ m.entries, e.Term' = m.term⌝ ∨ ∃ i, ackFrag γ m.dst m.term i := by
  intro Hty
  unfold msgF3; rw [Hty]
  iintro H; iexact H

/-- F3 of a snapshot message. -/
theorem msgF3_snap (γ : RaftNames) (m : Msg) :
    m.ty = .snap →
    ⊢ msgF3 (GF := GF) γ m -∗ ⌜m.logterm = m.term⌝ ∨ ∃ i, ackFrag γ m.dst m.term i := by
  intro Hty
  unfold msgF3; rw [Hty]
  iintro H; iexact H

/-- A snapshot message's leader log, with its commit at the snapshot. -/
private theorem isMessage_snap_lead (γ : RaftNames) (m : Msg) :
    m.ty = .snap →
    ⊢ isMessage (GF := GF) γ m -∗ ∃ bL l fp, leadPrefix γ m.src m.term bL l ∗
      ⌜plogTermAt bL l m.index = some m.logterm⌝ ∗ lpfull γ m.src m.term bL l fp ∗
      commitIn γ (fp ++ l) m.index m.term := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro ⟨-, -, ⟨%bL, %l, %fp, #H1, %H2, #H3, #H4, -⟩, -⟩
  iexists bL, l, fp
  isplitr; · iexact H1
  isplitr; · ipureintro; exact H2
  isplitr; · iexact H3
  iexact H4

/-- (2026-11-30, T2) **F3 discharges the interim disjunct**: with F3 of every message, a witness's
disjunct is `cutWitM`'s (the message's term is `L'`: all of the message is of it, or the receiver
acknowledged it). -/
theorem witDis_elim (γ : RaftNames) (id : w64) (D0 : RaftState) (L' : w64) (f : entryID) :
    ⊢ (□ ∀ m, isMessage (GF := GF) γ m -∗ msgF3 γ m) -∗
      (⌜L' = D0.term ∨ uint.Z L' ≤ uint.Z f.term'⌝ ∨ (∃ i, ackFrag γ id L' i) ∨
        ∃ m, isMessage γ m ∗ ⌜MsgCarries id L' f m⌝) -∗
      (⌜L' = D0.term ∨ uint.Z L' ≤ uint.Z f.term'⌝ ∨ ∃ i, ackFrag γ id L' i) := by
  iintro #HF H
  icases H with (%H | #H | ⟨%m, #Hm, %Hc⟩)
  · ileft; ipureintro; exact H
  · iright; iexact H
  obtain ⟨Ht, Hd, Hk⟩ := Hc
  subst Ht; subst Hd
  ihave #H3 := HF $$ %m Hm
  rcases Hk with ⟨Hty, e, He, Hef⟩ | ⟨Hty, Hf⟩
  · subst Hef
    icases msgF3_app γ m Hty $$ H3 with (%Hall | #Ha)
    · ileft; ipureintro; right
      have h := Hall e He
      show uint.Z m.term ≤ uint.Z e.Term'
      exact Int.le_of_eq (by rw [h])
    · iright; iexact Ha
  · subst Hf
    icases msgF3_snap γ m Hty $$ H3 with (%Hlt | #Ha)
    · ileft; ipureintro; right
      show uint.Z m.term ≤ uint.Z m.logterm
      exact Int.le_of_eq (by rw [Hlt])
    · iright; iexact Ha

/-- (2026-11-30, T2) **The reset at a cut**: a volatile log `(b, l)` whose full log is the cut state
`S`'s has nothing new to `S`. -/
theorem cutWitV_reset (γ : RaftNames) (id : w64) (S : RaftState) (b : entryID) (fp l : List EntryM) :
    DurFull S (fp ++ l) → FullOk b fp → PlogWf b l → ⊢ cutWitV (GF := GF) γ id S b l := by
  intro HD Hfp Hwf
  unfold cutWitV
  imodintro
  isplitr
  · iintro %H
    iexfalso; ipureintro
    refine not_DNew_of_full S (fp ++ l) b HD ?_ H
    rw [full_term_at b fp l b.index' Hfp (Int.le_refl _)]
    exact plogTermAt_base b l
  · iintro %e %He
    iexfalso; ipureintro
    obtain ⟨Hel, Hn⟩ := He
    refine not_DNew_of_full S (fp ++ l) (entId e) HD ?_ Hn
    obtain ⟨k, Hk⟩ := List.getElem?_of_mem Hel
    have Hki := Hwf k e Hk
    show plogTermAt base0 (fp ++ l) e.Index' = some e.Term'
    rw [full_term_at b fp l e.Index' Hfp (by push_cast at Hki; omega)]
    exact plogTermAt_lookup b l e.Index' k e Hk Hki

/-- (2026-11-30, T2) **A log grown by positions with witnesses**: each entry of `l'` is `l`'s or
satisfies `P`, whose new entries have witnesses; the base kept. -/
theorem cutWitV_ext (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l l' : List EntryM)
    (P : EntryM → Prop) :
    (∀ e ∈ l', e ∈ l ∨ P e) →
    ⊢ cutWitV (GF := GF) γ id D0 b l -∗
      □ (∀ e, ⌜P e ∧ DNew D0 (entId e)⌝ -∗ witE γ id D0 (entId e) false) -∗
      cutWitV γ id D0 b l' := by
  intro Hsub
  iintro #Hw #Hn
  iunfold cutWitV at Hw
  icases Hw with ⟨#HA, #HB⟩
  unfold cutWitV
  imodintro
  isplitr
  · iexact HA
  iintro %e %He
  rcases Hsub e He.1 with h | h
  · iapply HB; ipureintro; exact ⟨h, He.2⟩
  · iapply Hn; ipureintro; exact ⟨h, He.2⟩

/-- (2026-11-30, T2) **A leader's own entry has a witness**: its full log of its term, the entry of
that term. -/
theorem witE_self (γ : RaftNames) (id : w64) (D0 : RaftState) (T : w64) (X : List EntryM)
    (e : EntryM) :
    uint.Z D0.term ≤ uint.Z T → e.Term' = T → plogTermAt base0 X e.Index' = some e.Term' →
    ⊢ leadFull (GF := GF) γ T X -∗ witE γ id D0 (entId e) false := by
  intro H1 H2 H3
  iintro #HX
  unfold witE
  iexists T, X
  isplitr; · iexact HX
  isplitr; · ipureintro; exact ⟨H1, H3⟩
  isplitr
  · ileft; ipureintro; right
    show uint.Z T ≤ uint.Z e.Term'
    exact Int.le_of_eq (by rw [H2])
  ileft; ipureintro; rfl

/-- (2026-11-30, T2) **A leader's append** (`propose`, `win`): entries of its term in its full log
`X` of that term. -/
theorem cutWitV_append_self (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID)
    (l es : List EntryM) (T : w64) (X : List EntryM) :
    uint.Z D0.term ≤ uint.Z T →
    (∀ e ∈ es, e.Term' = T ∧ plogTermAt base0 X e.Index' = some e.Term') →
    ⊢ cutWitV (GF := GF) γ id D0 b l -∗ leadFull γ T X -∗ cutWitV γ id D0 b (l ++ es) := by
  intro HT Hes
  iintro #Hw #HX
  iapply cutWitV_ext γ id D0 b l (l ++ es) (· ∈ es) (fun e he => List.mem_append.1 he) $$ Hw
  imodintro
  iintro %e %He
  obtain ⟨h1, h2⟩ := Hes e He.1
  iapply witE_self γ id D0 T X e HT h1 h2 $$ HX

/-- (2026-11-30, T2) **An append request's entry has a witness** (interim: the message itself, to
`id`): its leader's full log of the message's term. -/
theorem witE_app (γ : RaftNames) (id : w64) (D0 : RaftState) (m : Msg) (e : EntryM) :
    m.ty = .app → m.dst = id → uint.Z D0.term ≤ uint.Z m.term → e ∈ m.entries →
    ⊢ isMessage (GF := GF) γ m -∗ witE γ id D0 (entId e) false := by
  intro Hty Hdst Hle He
  iintro #Hm
  icases isMessage_app_inv γ m Hty $$ Hm with
    ⟨%Hpay, -, ⟨%bL, %l, %fp, #Hlp, %Hpure, #Hfull, -⟩, -⟩
  icases lpfull_fp γ m.src m.term bL l fp $$ Hfull with ⟨-, %Hfp⟩
  unfold witE
  iexists m.term, fp ++ l
  isplitr; · iapply leadFull_intro γ m.src m.term bL l fp $$ Hlp Hfull
  isplitr
  · ipureintro
    refine ⟨Hle, ?_⟩
    obtain ⟨Hwf, Hnw⟩ := Hpay
    obtain ⟨k, Hk⟩ := List.getElem?_of_mem He
    have Hki := Hwf k e Hk
    have Hkl : k < m.entries.length := (List.getElem?_eq_some_iff.1 Hk).1
    have Hb := plog_prefix_batch bL l (entryID.mk m.logterm m.index) m.entries Hnw Hpure.1 Hpure.2
      e.Index' (by simp only at Hki ⊢; push_cast at Hki; omega)
      (by simp only at Hki ⊢; push_cast at Hki; omega)
    have Hr := (plogTermAt_some_range _ _ _ _ Hpure.1).1
    show plogTermAt base0 (fp ++ l) e.Index' = some e.Term'
    rw [full_term_at bL fp l _ Hfp.1 (by simp only at Hki Hr; push_cast at Hki; omega), Hb]
    exact plogTermAt_lookup _ _ _ k e Hk (by simp only at Hki ⊢; exact Hki)
  isplitr
  · iright; iright; iexists m
    isplitr; · iexact Hm
    ipureintro; exact ⟨rfl, Hdst, Or.inl ⟨Hty, e, He, rfl⟩⟩
  ileft; ipureintro; rfl

/-- (2026-11-30, T2) **An accepted `MsgApp`** (`app_accept`): the new log's entries are the old
log's or the message's (`plogMaybeAppend_mem`), which the message's leader witnesses. -/
theorem cutWitV_accept (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l l' : List EntryM)
    (m : Msg) :
    m.ty = .app → m.dst = id → uint.Z D0.term ≤ uint.Z m.term →
    (∀ e ∈ l', e ∈ l ∨ e ∈ m.entries) →
    ⊢ cutWitV (GF := GF) γ id D0 b l -∗ isMessage γ m -∗ cutWitV γ id D0 b l' := by
  intro Hty Hdst Hle Hsub
  iintro #Hw #Hm
  iapply cutWitV_ext γ id D0 b l l' (· ∈ m.entries) Hsub $$ Hw
  imodintro
  iintro %e %He
  iapply witE_app γ id D0 m e Hty Hdst Hle He.1 $$ Hm

/-- (2026-11-30, T2) **A restored `MsgSnap`** (`snap_restore`): the new base, the snapshot, has its
leader's log with the leader's commit at it (interim: the message itself, to `id`); the log is
empty. -/
theorem cutWitV_restore (γ : RaftNames) (id : w64) (D0 : RaftState) (m : Msg) :
    m.ty = .snap → m.dst = id → uint.Z D0.term ≤ uint.Z m.term →
    ⊢ isMessage (GF := GF) γ m -∗ cutWitV γ id D0 (entryID.mk m.logterm m.index) [] := by
  intro Hty Hdst Hle
  iintro #Hm
  icases isMessage_snap_lead γ m Hty $$ Hm with ⟨%bL, %l, %fp, #Hlp, %Hidx, #Hfull, #Hcm⟩
  icases lpfull_fp γ m.src m.term bL l fp $$ Hfull with ⟨-, %Hfp⟩
  have Hr := (plogTermAt_some_range _ _ _ _ Hidx).1
  have HX : plogTermAt base0 (fp ++ l) m.index = some m.logterm := by
    rw [full_term_at bL fp l _ Hfp.1 Hr]; exact Hidx
  unfold cutWitV
  imodintro
  isplitr
  · iintro %_
    unfold witE
    iexists m.term, fp ++ l
    isplitr; · iapply leadFull_intro γ m.src m.term bL l fp $$ Hlp Hfull
    isplitr; · ipureintro; exact ⟨Hle, HX⟩
    isplitr
    · iright; iright; iexists m
      isplitr; · iexact Hm
      ipureintro; exact ⟨rfl, Hdst, Or.inr ⟨Hty, rfl⟩⟩
    iright; iexact Hcm
  · iintro %e %He
    exact absurd He.1 (by simp)

/-- (2026-11-30, T2) **The cut-side lemma**: at a cut of the batch `D0.next … snap es` where `CutOk`
allows a lag cut (`snap` or at least one entry), the volatile clause of the node's log `(b, l)`
against `D0` gives the batch's divergence witness as the lag cut laws take it (`cutWitM`), given F3
of every message (stage 2) and (H1) a pending snapshot is the volatile base, (H2) without one, the
batch's first entry is in the volatile log (stage 3, the `RawNode`'s `Ready`). -/
theorem cutWitV_cut (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l : List EntryM)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    CutOk D0 snap es k → (snap.isSome ∨ 0 < k) →
    (∀ sn, snap = some sn → entryID.mk sn.Metadata'.Term' sn.Metadata'.Index' = b) →
    (snap = none → ∀ e0, es.head? = some e0 → e0 ∈ l) →
    ⊢ (□ ∀ m, isMessage (GF := GF) γ m -∗ msgF3 γ m) -∗ cutWitV γ id D0 b l -∗
      cutWitM γ id D0 snap es := by
  intro Hcut Hk H1 H2
  iintro #HF #Hw
  iunfold cutWitV at Hw
  icases Hw with ⟨#HA, #HB⟩
  obtain ⟨Hk0, Hc⟩ := Hcut
  cases snap with
  | some sn =>
    have Hb := H1 sn rfl
    subst Hb
    ihave #Hwe := HA $$ %(⟨Hc.1, Hc.2⟩ : DNew D0 _)
    iunfold witE at Hwe
    icases Hwe with ⟨%L', %X, #HX, %Hp, Hdis, Hcm⟩
    ihave Hdis' := witDis_elim γ id D0 L' _ $$ HF Hdis
    unfold cutWitM
    iexists L', X
    isplitr; · iexact HX
    isplitr
    · ipureintro
      refine ⟨Hp.1, fun f hf => ?_⟩
      simp only [firstNew, Option.some.injEq] at hf
      subst hf; exact Hp.2
    isplitl [Hdis']
    · icases Hdis' with (%H | #H)
      · ileft; ipureintro
        intro f hf
        simp only [firstNew, Option.some.injEq] at hf
        subst hf; exact H
      · iright; iexact H
    icases Hcm with (%H | #H)
    · exact absurd H (by decide)
    · iexact H
  | none =>
    have Hk' : 0 < k := by
      rcases Hk with h | h
      · exact absurd h (by simp)
      · exact h
    obtain ⟨e0, rest, rfl⟩ : ∃ e0 rest, es = e0 :: rest := by
      cases es with
      | nil =>
        rcases Hk0 with h | h
        · omega
        · simp at h
      | cons e0 rest => exact ⟨e0, rest, rfl⟩
    have Hn := Hc (by omega) e0 rfl
    have Hmem := H2 rfl e0 rfl
    ihave #Hwe := HB $$ %e0 %(⟨Hmem, Hn.1, Hn.2.2⟩ : e0 ∈ l ∧ DNew D0 (entId e0))
    iunfold witE at Hwe
    icases Hwe with ⟨%L', %X, #HX, %Hp, Hdis, -⟩
    ihave Hdis' := witDis_elim γ id D0 L' _ $$ HF Hdis
    unfold cutWitM
    iexists L', X
    isplitr; · iexact HX
    isplitr
    · ipureintro
      refine ⟨Hp.1, fun f hf => ?_⟩
      simp only [firstNew, List.head?_cons, Option.map_some, Option.some.injEq] at hf
      subst hf; exact Hp.2
    isplitl [Hdis']
    · icases Hdis' with (%H | #H)
      · ileft; ipureintro
        intro f hf
        simp only [firstNew, List.head?_cons, Option.map_some, Option.some.injEq] at hf
        subst hf; exact H
      · iright; iexact H
    ipureintro; trivial

/-! #### At a node's state (`durWit`): what each step of `ownRaftGhost`'s will use -/

/-- (2026-11-30, T2 stage 1b) **A step that keeps the log and its base**, not lowering the term. -/
theorem durWit_congr (γ : RaftNames) (id : w64) (s s' : PState) :
    s'.base = s.base → s'.log = s.log → uint.Z s.term ≤ uint.Z s'.term →
    ⊢ durWit (GF := GF) γ id s -∗ durWit γ id s' := by
  intro Hb Hl Ht
  iintro #H
  iunfold durWit at H
  icases H with ⟨%D0, #Hw, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Hl]
  isplitr; · iexact Hw
  ipureintro; omega

/-- (2026-11-30, T2 stage 1b) **The reset at a cut** (or a boot): against the cut state `S`, whose
full log is the node's. -/
theorem durWit_reset (γ : RaftNames) (id : w64) (s : PState) (S : RaftState) (fp : List EntryM) :
    DurFull S (fp ++ s.log) → FullOk s.base fp → PlogWf s.base s.log →
    uint.Z S.term ≤ uint.Z s.term →
    ⊢ durWit (GF := GF) γ id s := by
  intro HD Hfp Hwf Ht
  unfold durWit
  iexists S
  isplitr
  · iapply cutWitV_reset γ id S s.base fp s.log HD Hfp Hwf
  ipureintro; exact Ht

/-- (2026-11-30, T2 stage 1b) **A leader's append** (`propose`, `win`): entries of its new term in
its full log `X`. -/
theorem durWit_append_self (γ : RaftNames) (id : w64) (s s' : PState) (es X : List EntryM) :
    s'.base = s.base → s'.log = s.log ++ es → uint.Z s.term ≤ uint.Z s'.term →
    (∀ e ∈ es, e.Term' = s'.term ∧ plogTermAt base0 X e.Index' = some e.Term') →
    ⊢ durWit (GF := GF) γ id s -∗ leadFull γ s'.term X -∗ durWit γ id s' := by
  intro Hb Hl Ht Hes
  iintro #H #HX
  iunfold durWit at H
  icases H with ⟨%D0, #Hw, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Hl]
  isplitr
  · iapply cutWitV_append_self γ id D0 s.base s.log es s'.term X (by omega) Hes $$ Hw HX
  ipureintro; omega

/-- (2026-11-30, T2 stage 1b) **An accepted `MsgApp`** (`app_accept`; `plogMaybeAppend_mem` gives
the new log's membership premise). -/
theorem durWit_accept (γ : RaftNames) (id : w64) (s s' : PState) (m : Msg) :
    m.ty = .app → m.dst = id → m.term = s.term → s'.base = s.base → s'.term = s.term →
    (∀ e ∈ s'.log, e ∈ s.log ∨ e ∈ m.entries) →
    ⊢ durWit (GF := GF) γ id s -∗ isMessage γ m -∗ durWit γ id s' := by
  intro Hty Hdst Hmt Hb Ht Hsub
  iintro #H #Hm
  iunfold durWit at H
  icases H with ⟨%D0, #Hw, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Ht]
  isplitr
  · iapply cutWitV_accept γ id D0 s.base s.log s'.log m Hty Hdst (by rw [Hmt]; exact Hle) Hsub
      $$ Hw Hm
  ipureintro; exact Hle

/-- (2026-11-30, T2 stage 1b) **A restored `MsgSnap`** (`snap_restore`): the snapshot the base, the
log empty. -/
theorem durWit_restore (γ : RaftNames) (id : w64) (s s' : PState) (m : Msg) :
    m.ty = .snap → m.dst = id → m.term = s.term → s'.base = entryID.mk m.logterm m.index →
    s'.log = [] → s'.term = s.term →
    ⊢ durWit (GF := GF) γ id s -∗ isMessage γ m -∗ durWit γ id s' := by
  intro Hty Hdst Hmt Hb Hl Ht
  iintro #H #Hm
  iunfold durWit at H
  icases H with ⟨%D0, -, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Hl, Ht]
  isplitr
  · iapply cutWitV_restore γ id D0 m Hty Hdst (by rw [Hmt]; exact Hle) $$ Hm
  ipureintro; exact Hle

end laws


end EtcdGrove
end Perennial
