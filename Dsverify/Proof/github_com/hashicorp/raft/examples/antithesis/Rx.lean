/-
Lean-first (no Rocq counterpart).

# #68 H2b: the receive path's flight state, the client's side (helper he, 2026-12-01; design (d) of
`notes/hraft-antithesis-h2-refinement.md` §11 rows B1-B4, I1-I4, J1, with §12.0's D1, D3 and F1)

The σ link's steps of a delivery's flight (`Proto/Link.lean`'s `srvSlot`), which the receive path's laws (`rxLaws`) are
proved over:

* **the set step** (`ant_setFlight`, rows B1-B4): at the idle cell (`cellH none`) and a fresh response channel (its
  consumer's token at nothing received: a closed entry holds its used consumer token, `chanUsed_fresh`), a new open entry,
  pending; the cell at the channel; raft's flight token minted (`ftH (some m)`, D1) and the channel's pending fragment
  (raft's `chan`);
* **the flight's end at an error answer** (`ant_endErr`, rows I4, J1, F1): raft gives back its flight token and the
  pending fragment; the entry is closed keeping both its used consumer token and the fragment (no stale `chan`);
* **the flight's end at the reply's report** (`ant_endRep`, rows I1, I2, D3): the open answered entry is closed with its
  report's record (`γ.rp`, persistent: the commit read and an append success's term), the tokens the report minted kept
  in the slot (`repB`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Flight

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img imgQ gprotN)

/-! ## Pure: the slot's invariant at the flight's steps -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- A new open entry, pending, at the idle cell (the set step). -/
theorem slotOk_new {m : Img} {a : ArmV} {Md : GMap Nat GName} {kc : Nat} {F : GMap SpscNames (NetMsg × FSt)}
    {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)} {E : GMap SpscNames Ent}
    (h : SlotOk m a Md kc F FD E none) (k : SpscNames) (mm : NetMsg) (he : E.lookup k = none) :
    SlotOk m a Md kc (F.insert k (mm, .pend)) FD (E.insert k ⟨mm, .pend, false, false⟩) (some k) := by
  have hfd : FD.lookup k = none := by
    cases hx : FD.lookup k with
    | none => rfl
    | some x => obtain ⟨e, he', -⟩ := h.fdm k x hx; rw [he] at he'; cases he'
  refine ⟨h.kc, h.arm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert, GMap.lookup_insert]; rfl
    · rw [GMap.lookup_insert_ne _ _ hj, GMap.lookup_insert_ne _ _ hj]; exact h.fl j
  · intro j x hx
    have hj : k ≠ j := by rintro rfl; rw [hfd] at hx; cases hx
    obtain ⟨e0, he0, h1, h2⟩ := h.fdm j x hx
    exact ⟨e0, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, h1, h2⟩
  · intro j e0 he0 hp
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; exact absurd rfl hp
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.fdn j e0 he0 hp
  · intro j e0 he0
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; simp
    · rw [GMap.lookup_insert_ne _ _ hj] at he0
      have h0 := h.opn j e0 he0
      constructor
      · intro hc; exact absurd (h0.1 hc) (by simp)
      · intro ho; cases ho; exact absurd rfl hj
  · intro j hj; cases hj; rw [GMap.lookup_insert]; simp
  · intro j e0 he0 ho
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; cases ho
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.out j e0 he0 ho
  · intro j x ho hx; cases ho; rw [hfd] at hx; cases hx

theorem slotXOk_new {RP : GMap SpscNames RepV} {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)}
    {E : GMap SpscNames Ent} (h : RpOk RP FD E) (k : SpscNames) (mm : NetMsg) (he : E.lookup k = none) :
    FtOk (some mm) (E.insert k ⟨mm, .pend, false, false⟩) (some k) ∧
      RpOk RP FD (E.insert k ⟨mm, .pend, false, false⟩) := by
  unfold RpOk at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro m' hm; cases hm; exact ⟨k, _, rfl, GMap.lookup_insert _ _ _, rfl, rfl⟩
  · intro j x hx
    obtain ⟨e0, y, he0, hc, hy, hok⟩ := h1 j x hx
    have hj : k ≠ j := by rintro rfl; rw [he] at he0; cases he0
    exact ⟨e0, y, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, hc, hy, hok⟩
  · intro j e0 he0 hc hp
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; cases hc
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h2 j e0 he0 hc hp

/-- The open entry closed (the cell idle again), its stage kept. -/
theorem slotOk_close {m : Img} {a : ArmV} {Md : GMap Nat GName} {kc : Nat} {F : GMap SpscNames (NetMsg × FSt)}
    {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)} {E : GMap SpscNames Ent} (k : SpscNames)
    (h : SlotOk m a Md kc F FD E (some k)) (e : Ent) (he : E.lookup k = some e) :
    SlotOk m a Md kc F FD (E.insert k ⟨e.m, e.st, true, false⟩) none := by
  refine ⟨h.kc, h.arm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert, h.fl k, he]; rfl
    · rw [GMap.lookup_insert_ne _ _ hj]; exact h.fl j
  · intro j x hx
    obtain ⟨e0, he0, h1, h2⟩ := h.fdm j x hx
    by_cases hj : k = j
    · subst hj; rw [he] at he0; cases he0; exact ⟨_, GMap.lookup_insert _ _ _, h1, h2⟩
    · exact ⟨e0, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, h1, h2⟩
  · intro j e0 he0 hp
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; exact h.fdn k e he hp
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.fdn j e0 he0 hp
  · intro j e0 he0
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; simp
    · rw [GMap.lookup_insert_ne _ _ hj] at he0
      have h0 := h.opn j e0 he0
      constructor
      · intro hc; have h1 := h0.1 hc; cases h1; exact absurd rfl hj
      · intro ho; cases ho
  · intro j hj; cases hj
  · intro j e0 he0 ho
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; cases ho
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.out j e0 he0 ho
  · intro j x ho; cases ho

/-- The extras at the flight's end at an error answer (the token given back, the entry pending). -/
theorem slotXOk_closeErr {RP : GMap SpscNames RepV} {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)}
    {E : GMap SpscNames Ent} (h : RpOk RP FD E) (k : SpscNames) (e : Ent) (he : E.lookup k = some e)
    (hc : e.cl = false) (hp : e.st = .pend) :
    FtOk none (E.insert k ⟨e.m, e.st, true, false⟩) none ∧ RpOk RP FD (E.insert k ⟨e.m, e.st, true, false⟩) := by
  unfold RpOk at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨(fun _ h => by cases h), ?_, ?_⟩
  · intro j x hx
    obtain ⟨e0, y, he0, hc0, hy, hok⟩ := h1 j x hx
    have hj : k ≠ j := by rintro rfl; rw [he] at he0; cases he0; rw [hc] at hc0; cases hc0
    exact ⟨e0, y, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, hc0, hy, hok⟩
  · intro j e0 he0 hc0 hp0
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; exact absurd hp hp0
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h2 j e0 he0 hc0 hp0

/-- The extras at the flight's end at the reply's report: no token out (the open entry is answered), the report's record
made. -/
theorem slotXOk_closeRep {f : Option NetMsg} {RP : GMap SpscNames RepV} {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)}
    {E : GMap SpscNames Ent} {o : Option SpscNames} (h : FtOk f E o ∧ RpOk RP FD E) (k : SpscNames) (e : Ent)
    (he : E.lookup k = some e) (ho : o = some k) (hp : e.st ≠ .pend) (y : NetMsg × Bool × Nat × Img)
    (hy : FD.lookup k = some y) (x : RepV) (hx : aeOk y → x.2 = some y.2.2.1 ∧ aeLow y.1 ≤ x.1) :
    f = none ∧ FtOk none (E.insert k ⟨e.m, e.st, true, false⟩) none ∧
      RpOk (RP.insert k x) FD (E.insert k ⟨e.m, e.st, true, false⟩) := by
  obtain ⟨hf, hr⟩ := h
  unfold RpOk at hr ⊢
  obtain ⟨h1, h2⟩ := hr
  refine ⟨?_, (fun _ h => by cases h), ?_, ?_⟩
  · cases f with
    | none => rfl
    | some mm =>
      obtain ⟨k', e', ho', he', hs, -⟩ := hf mm rfl
      rw [ho] at ho'; cases ho'; rw [he] at he'; cases he'; exact absurd hs hp
  · intro j x' hx'
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at hx'; cases hx'
      exact ⟨_, y, GMap.lookup_insert _ _ _, rfl, hy, hx⟩
    · rw [GMap.lookup_insert_ne _ _ hj] at hx'
      obtain ⟨e0, y0, he0, hc0, hy0, hok⟩ := h1 j x' hx'
      exact ⟨e0, y0, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, hc0, hy0, hok⟩
  · intro j e0 he0 hc0 hp0
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert]; simp
    · rw [GMap.lookup_insert_ne _ _ hj] at he0 ⊢; exact h2 j e0 he0 hc0 hp0

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

open github_com.hashicorp.raft (RPCResponse)

/-! ## The entries' bodies at the flight's steps -/

theorem entB_used (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.cl = true) :
    entB (GF := GF) γ i k e ⊢ chanUsed k ∗ iprop(True) := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h
  subst h
  simp only [entB, clB, usedC, chanUsed]
  iintro ⟨H, -⟩
  iframe H

theorem entB_new (γ : AntNames) (i : SID) (k : SpscNames) (m : NetMsg) :
    ⊢ entB (GF := GF) γ i k ⟨m, .pend, false, false⟩ := by
  simp only [entB, clB, stB]
  iintro
  isplitl <;> itrivial

theorem entB_mkErr (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.st = .pend) :
    chanUsed (GF := GF) k ∗ k ↪[γ.fl i] (e.m, FSt.pend) ⊢ entB γ i k ⟨e.m, e.st, true, false⟩ := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h
  subst h
  simp only [entB, clB, stB, usedC, chanUsed]
  iintro ⟨H1, H2⟩
  iframe H1 H2

/-- An open answered entry (not out) closed by its reply's report: the parked half or the sent stage's fragment kept,
the used consumer token added (a sent entry's producer token dropped). -/
theorem entB_closeRep (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (hp : e.st ≠ .pend) (hc : e.cl = false)
    (ho : e.out = false) :
    entB (GF := GF) γ i k e ∗ chanUsed k ⊢ entB γ i k ⟨e.m, e.st, true, false⟩ := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at hp hc ho
  subst hc; subst ho
  rcases st with _ | _ | _
  · exact absurd rfl hp
  · simp only [entB, clB, stB, usedC, chanUsed]
    iintro ⟨⟨-, H⟩, Hu⟩
    iframe H Hu
  · simp only [entB, clB, stB, usedC, chanUsed]
    iintro ⟨⟨-, H, -⟩, Hu⟩
    iframe H Hu

/-! ## The steps -/

/-- (helper he, rows B1-B4, D1) **The set step**: at the idle cell, a fresh channel `γc` gets a new open entry pending
`m`; the cell at `γc`; raft's flight token minted, and the channel's pending fragment (raft's `chan`). -/
theorem ant_setFlight (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (m : NetMsg) (γc : SpscNames) :
    antInv ac ∗ cellH ac.γ i none ∗ spscConsumer (V := RPCResponse) γc [] ∗ vfP ac.γ i m ⊢
      |={⊤}=> spscConsumer (V := RPCResponse) γc [] ∗ cellH ac.γ i (some γc) ∗ ftH ac.γ i (some m) ∗
        γc ↪[ac.γ.fl i] (m, FSt.pend) := by
  iintro ⟨#Hinv, Hcn, Hsc, Hvp⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcn⟩ := cellH_agree ac.γ i o none $$ [Hc Hcn]
  · iframe Hc Hcn
  subst ho
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, -, Hta, %hx⟩
  rw [taOf_none]
  have hf : f = none := by
    cases f with
    | none => rfl
    | some mm => obtain ⟨_, _, h, _⟩ := hx.1 mm rfl; cases h
  subst hf
  -- (B2) the channel is fresh: a closed entry holds its used consumer token
  cases hE : EE.lookup γc with
  | some e =>
    have hcl : e.cl = true := by
      have h0 := hok.opn γc e hE
      cases h : e.cl
      · exact absurd (h0.1 h) (by simp)
      · rfl
    ihave ⟨Hk, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun k e => entB (GF := GF) ac.γ i k e)
      ((gmap_get?_eq EE γc).trans hE)).1 $$ HE
    ihave ⟨Hu, -⟩ := entB_used ac.γ i γc e hcl $$ Hk
    unfold chanUsed spscConsumer
    icases Hu with ⟨%v, Hu⟩
    ihave %h := dghostVar_agree _ _ _ _ _ $$ Hu Hsc
    simp at h
  | none =>
    have hF : F.lookup γc = none := by rw [hok.fl γc, hE]; rfl
    imod ghost_map_insert γc (m, FSt.pend) hF $$ HF with ⟨HF, Hfrag⟩
    unfold ftB ftH
    imod ghostVar_update_halves (some m) (ac.γ.ft i) _ _ $$ Hf Hfb with ⟨Hf, Hft⟩
    unfold cellH
    imod ghostVar_update_halves (some γc) (ac.γ.cell i) _ _ $$ Hc Hcn with ⟨Hc, Hcn⟩
    ihave Hn := entB_new (GF := GF) ac.γ i γc m
    ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e) (x := ⟨m, .pend, false, false⟩)
      ((gmap_get?_eq EE γc).trans hE)).2 $$ [Hn HE]
    · iframe Hn HE
    imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hrp Hrpm Hvp Hta] with -
    · unfold srvSlot
      iexists a, Md, kc, F.insert γc (m, FSt.pend), FD, EE.insert γc ⟨m, .pend, false, false⟩, some γc
      unfold cellH
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hrp Hrpm Hvp Hta]
      · unfold slotX
        iexists some m, RP
        unfold ftH
        rw [openMsg_open (GMap.lookup_insert EE γc (⟨m, .pend, false, false⟩ : Ent)),
          taOf_open (GMap.lookup_insert EE γc (⟨m, .pend, false, false⟩ : Ent)), taOfM_pend]
        simp only [vfO]
        iframe Hf Hrp Hrpm Hvp Hta
        isplitr
        · simp only [ftB]; itrivial
        ipureintro; exact slotXOk_new hx.2 γc m hE
      ipureintro; exact slotOk_new hok γc m hE
    imodintro
    iframe Hsc Hfrag Hcn Hft

/-- (helper he, rows I4, J1, F1) **The flight's end at an error answer**: raft gives back its flight token and the
pending fragment; the entry is closed (keeping the used consumer token and the fragment), the cell idle. -/
theorem ant_endErr (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (m : NetMsg) (γc : SpscNames) :
    antInv ac ∗ ftH ac.γ i (some m) ∗ γc ↪[ac.γ.fl i] (m, FSt.pend) ∗ cellH ac.γ i (some γc) ∗ chanUsed γc ⊢
      |={⊤}=> cellH ac.γ i none ∗ vfP ac.γ i m := by
  iintro ⟨#Hinv, Hft, Hfr, Hcs, Hu⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γc) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, -, Hrp, Hrpm, Hvo, Hta, %hx⟩
  unfold ftH
  ihave %hf := ghostVar_agree _ _ _ _ _ $$ Hf Hft
  subst hf
  icombine HF Hfr gives %hF
  obtain ⟨e, he, hem, hes⟩ := slot_entry hok.fl γc m .pend hF
  subst hem
  have hcl : e.cl = false := (hok.opn γc e he).2 rfl
  rw [openMsg_open he, taOf_open he, hes, taOfM_pend]
  imod ghostVar_update_halves (none : Option NetMsg) (ac.γ.ft i) _ _ $$ Hf Hft with ⟨Hf, Hft⟩
  unfold cellH
  imod ghostVar_update_halves (none : Option SpscNames) (ac.γ.cell i) _ _ $$ Hc Hcs with ⟨Hc, Hcs⟩
  ihave ⟨-, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
    ((gmap_get?_eq EE γc).trans he)).1 $$ HE
  ihave Hk := entB_mkErr ac.γ i γc e hes $$ [Hu Hfr]
  · iframe Hu Hfr
  ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e) (x := ⟨e.m, e.st, true, false⟩)
    ((gmap_get?_eq _ γc).trans (GMap.lookup_delete EE γc))).2 $$ [Hk HE]
  · iframe Hk HE
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hft Hrp Hrpm Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F, FD, (EE.delete γc).insert γc ⟨e.m, e.st, true, false⟩, none
    unfold cellH
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hft Hrp Hrpm Hta]
    · unfold slotX
      iexists none, RP
      unfold ftB ftH
      rw [openMsg_none, taOf_none]
      iframe Hf Hft Hrp Hrpm Hta
      isplitr; · unfold vfO; itrivial
      ipureintro
      rw [GMap.insert_delete]
      exact slotXOk_closeErr hx.2 γc e he hcl hes
    ipureintro
    rw [GMap.insert_delete]
    exact slotOk_close γc hok e he
  imodintro
  iframe Hcs
  unfold vfO; iexact Hvo

/-- (helper he, rows I1, I2, D3) **The flight's end at the reply's report**: the open answered entry of record `y` is
closed with its report's record `x` (persistent, `γ.rp`), the report's tokens kept (`repB`); the cell idle. -/
theorem ant_endRepG (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γc : SpscNames) (y : NetMsg × Bool × Nat × Img) (x : RepV)
    (hxy : aeOk y → x.2 = some y.2.2.1 ∧ aeLow y.1 ≤ x.1) (Z : IProp GF) :
    antInv ac ∗ γc ↪[ac.γ.fd i]□ y ∗ cellH ac.γ i (some γc) ∗ chanUsed γc ∗ repB ac.γ i x ∗
      ((∀ a, taH ac.γ i a ={⊤ \ ↑antN}=∗ taH ac.γ i none ∗ Z) ∨ ⌜∀ c, y.1 ≠ .tn c⌝ ∗ Z) ⊢
      |={⊤}=> cellH ac.γ i none ∗ γc ↪[ac.γ.rp i]□ x ∗ vfP ac.γ i y.1 ∗ Z := by
  iintro ⟨#Hinv, #Hy, Hcs, Hu, Hb, Htw⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γc) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvo, Hta, %hx⟩
  icombine Hy HFD gives %hy
  obtain ⟨e, he, hem, hp⟩ := hok.fdm γc y hy
  rw [openMsg_open he, hem, taOf_open he, hem]
  -- (#68 H2b, helper ia: §12.8.f) the slot's half of the answered TimeoutNow back to `none` (the caller's update at a
  -- TimeoutNow; nothing to do at another request)
  ihave Hta : (|={⊤ \ ↑antN}=> (taH (GF := GF) ac.γ i none ∗ Z)) $$ [Hta Htw]
  · icases Htw with (Htw | ⟨%htn, HZ⟩)
    · iapply Htw $$ Hta
    · rw [taOfM_other γc y.1 e.st htn]; imodintro; iframe Hta HZ
  imod Hta with ⟨Hta, HZ⟩
  have hcl : e.cl = false := (hok.opn γc e he).2 rfl
  obtain ⟨hf, hx'⟩ := slotXOk_closeRep hx γc e he rfl hp y hy x hxy
  subst hf
  have hRP : RP.lookup γc = none := by
    cases h : RP.lookup γc with
    | none => rfl
    | some x0 =>
      unfold RpOk at hx
      obtain ⟨e0, -, he0, hc0, -⟩ := hx.2.1 γc x0 h
      rw [he] at he0; cases he0; rw [hcl] at hc0; cases hc0
  ihave ⟨Hk, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
    ((gmap_get?_eq EE γc).trans he)).1 $$ HE
  -- (E6) not out: the entry's half of the cell would be a third
  cases hou : e.out
  rotate_left
  · have hs : e.st = .sent := (hok.out γc e he hou).1
    ihave ⟨-, Hch⟩ := entB_out ac.γ i γc e hs hcl hou $$ Hk
    unfold cellH
    ihave H3 := ghostVar_three (ac.γ.cell i) _ _ _ $$ [Hc Hch Hcs]
    · iframe Hc Hch Hcs
    icases H3 with ⟨⟩
  ihave Hk := entB_closeRep ac.γ i γc e hp hcl hou $$ [Hk Hu]
  · iframe Hk Hu
  ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e) (x := ⟨e.m, e.st, true, false⟩)
    ((gmap_get?_eq _ γc).trans (GMap.lookup_delete EE γc))).2 $$ [Hk HE]
  · iframe Hk HE
  imod ghost_map_insert_persist γc x hRP $$ Hrp with ⟨Hrp, #Hrx⟩
  ihave Hrpm := (BigSepM.bigSepM_insert (Φ := fun (_ : SpscNames) x => repB (GF := GF) ac.γ i x) (x := x)
    ((gmap_get?_eq RP γc).trans hRP)).2 $$ [Hb Hrpm]
  · iframe Hb Hrpm
  unfold cellH
  imod ghostVar_update_halves (none : Option SpscNames) (ac.γ.cell i) _ _ $$ Hc Hcs with ⟨Hc, Hcs⟩
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F, FD, (EE.delete γc).insert γc ⟨e.m, e.st, true, false⟩, none
    unfold cellH
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hfb Hrp Hrpm Hta]
    · unfold slotX
      iexists none, RP.insert γc x
      rw [openMsg_none, taOf_none]
      iframe Hf Hfb Hrp Hrpm Hta
      isplitr; · unfold vfO; itrivial
      ipureintro
      rw [GMap.insert_delete]
      exact hx'
    ipureintro
    rw [GMap.insert_delete]
    exact slotOk_close γc hok e he
  imodintro
  iframe Hcs Hrx HZ
  unfold vfO; iexact Hvo

/-- `ant_endRepG` at a request other than a TimeoutNow (the slot's half of the answered TimeoutNow stays `none`). -/
theorem ant_endRep (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γc : SpscNames) (y : NetMsg × Bool × Nat × Img) (x : RepV)
    (hxy : aeOk y → x.2 = some y.2.2.1 ∧ aeLow y.1 ≤ x.1) (htn : ∀ c, y.1 ≠ .tn c := by intro c h; cases h) :
    antInv ac ∗ γc ↪[ac.γ.fd i]□ y ∗ cellH ac.γ i (some γc) ∗ chanUsed γc ∗ repB ac.γ i x ⊢
      |={⊤}=> cellH ac.γ i none ∗ γc ↪[ac.γ.rp i]□ x ∗ vfP ac.γ i y.1 := by
  iintro ⟨#Hinv, #Hy, Hcs, Hu, Hb⟩
  imod ant_endRepG ac γa hlk i hi γc y x hxy iprop(True) $$ [Hcs Hu Hb] with ⟨Hc, Hr, Hv, -⟩
  · iframe Hinv Hy Hcs Hu Hb
    iright; isplitr; · ipureintro; exact htn
    itrivial
  imodintro; iframe

end defs

end HraftAnt
end EtcdGrove
end Perennial
