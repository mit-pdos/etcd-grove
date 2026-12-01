/-
Lean-first (no Rocq counterpart).

# #68 H2b: the follower commit's record, `AeFolH` and `AppFolH` proved (helper hj, 2026-12-01;
`notes/hraft-antithesis-h2-refinement.md` §12.2, rows F-1..F-16, P-1..P-9)

A follower commit `c` of server `i` (raft's `cidxFol`/`cidxFolAt`) names the answer's record `done … γc true T`
(FC1: `respLaw` runs before the commit moves). **The lookup** (`ant_folRec`) finds the flight map's entry `γc`:

* **closed** (by its reply's report: an error closes only pending entries, F1): its report's record (D3, `RpOk`) has
  the commit read `c' ≥ min lci (prev + |ents|)` (FC2's bound, `aeLow`) and the tokens it minted (`repB`:
  `Tok.cidx i c'`, `Tok.reci T c'`);
* **open** (answered, the cell's): the image is frozen at the answer's (`SlotOk.frz`), so `i`'s term is at most `T`
  and its log the answer's; the entry's `vfP` gives the view's `flight` (agreement with the report state's half of the
  pin) and the request's sender's leadership of `T` (its token in the invariant's map, `Sim.leaders`), not `i`.

`ant_appFol`: closed, `ApWhy.seen`; open, `ApWhy.fol` (the request's `AEok` and `i`'s ack from raft's provenance, the
agreement from `IAcks` at a term at most `T`). `ant_aeFol`: closed, the record's `Tok.reci`; open, refuted (`i` leads
`T ≥ Tf` with its term at most `Tf`: it leads `Tf`, which the request's sender `≠ i` leads).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Flight
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerApply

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

/-! ## Pure -/

section pure
variable [GooseExts]

/-- A reported leadership is raft's (`Sim.leaders`). -/
theorem leader_of_tok {cfg : HraftCheck.Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {ℓ : SID} {T : Nat} (h : TokOk S (.leader (nameOf ℓ) (T : Int))) : σ.leader T = some ℓ := by
  simp only [TokOk] at h
  obtain ⟨ℓ', T', he, hl⟩ := hS.leaders _ h
  simp only [LeaderRec.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  have e1 : ℓ = ℓ' := nameOf_inj h1
  have e2 : T = T' := by exact_mod_cast h2
  subst e1; subst e2
  exact hl

end pure

/-! ## The view, optionally -/

section defs0
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

theorem repB_some (γ : AntNames) (i : SID) (c T : Nat) :
    repB (GF := GF) γ i (c, some T) =
      iprop(tokF γ (.cidx (nameOf i) (c : Int)) ∗ tokF γ (.reci (T : Int) (c : Int))) := rfl

/-- A token is in the invariant's map. -/
theorem tokF_lookup (γ : AntNames) (Tm : GMap Tok Unit) (t : Tok) :
    ghostMapAuth (GF := GF) γ.tok 1 Tm ∗ tokF γ t ⊢ ghostMapAuth γ.tok 1 Tm ∗ ⌜Tm.lookup t = some ()⌝ := by
  unfold tokF
  iintro ⟨Ha, #Ht⟩
  ihave %h := ghost_map_lookup $$ Ha Ht
  iframe Ha
  ipureintro; exact h

end defs0

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A view of node `i` and the report state's half of its flight pin, if any (the apply's lookup has them, the send's
none). -/
def viewO (γ : AntNames) (i : SID) : Option NodeV → IProp GF
  | some v => iprop(viewH γ i v ∗ vfH γ i v.flight)
  | none => iprop(True)

/-- The invariant's view is the tracer's (its half of `viewH`). -/
theorem nodes_viewO (ac : AntCtx GF) (X : AntSt) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hnd : ac.ids.Nodup) (ov : Option NodeV) :
    viewO ac.γ i ov ∗ ([∗list] k ↦ j ∈ ac.ids, nodeAt ac X k j) ⊢
      viewO ac.γ i ov ∗ ([∗list] k ↦ j ∈ ac.ids, nodeAt ac X k j) ∗ ⌜∀ v, ov = some v → X.V i = v⌝ := by
  cases ov with
  | none =>
    iintro ⟨Hv, Hn⟩
    iframe Hv Hn
    ipureintro; intro v h; cases h
  | some v =>
    simp only [viewO]
    iintro ⟨⟨Hv, Hvf⟩, Hnodes⟩
    ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
    ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
    iunfold nodeInv at Hk
    icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, Hep, %hn, Hcs⟩
    unfold viewH
    ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
    ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hep Hcs]
    · unfold nodeAt nodeInv viewH
      iexists x
      isplitr; · ipureintro; exact hx
      iexists n, r, w, Rm
      iframe Hs Ht Hr Hvi Hep Hcs
      ipureintro; exact hn
    ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hnd (fun _ _ => rfl) (fun _ _ => rfl) rfl
    ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
    iframe Hv Hvf Hnodes
    ipureintro; intro v' h; cases h; exact hvv

/-! ## Raft's facts at one state -/

variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- The request's validity and `i`'s ack, at one lower bound. -/
theorem ant_aeAckLb (γ : GNames) (i : SID) (T prev pt : Nat) (ents : RLog) (lci n : Nat) :
    gprot.Inv (GF := GF) γ ∗ gprot.aeValid γ T prev pt ents lci ∗ gprot.ackIs γ i T n ⊢
      |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ AEok σ T prev pt ents lci ∧ σ.acked i T n⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hv, #Ha⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := gprot.H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hh, %hack⟩ := gprot.H_ack_lookup γ σ i T n $$ [Hh Ha]
  · iframe Hh Ha
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro; exact ⟨hg, hae, hack⟩

/-- A leadership, at one lower bound. -/
theorem ant_leaderLb (γ : GNames) (T : Nat) (ℓ : SID) :
    gprot.Inv (GF := GF) γ ∗ gprot.leaderIs γ T ℓ ⊢
      |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ σ.leader T = some ℓ⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hl⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hl⟩ := gprot.H_leader_lookup γ σ T ℓ $$ [Hh Hl]
  · iframe Hh Hl
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro; exact ⟨hg, hl⟩

/-! ## The lookup -/

/-- **(helper hj) The follower commit's record** (§12.2's `ant_folRec`): the answer `done … γc true T` to the append
`m` of `snd` is closed by its reply's report, whose record has the commit read `c' ≥ min lci (prev + |ents|)` and the
tokens it minted; or open, and then at a state `σ` later than `σ0`: the request's sender leads `T` and is not `i`, `i`'s
term is at most `T`, and the view given (if any) has the request in flight, the term `T` and `σ`'s log of `i`. -/
theorem ant_folRec (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (ov : Option NodeV)
    (σ0 : PState) (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (γc : SpscNames) :
    antInv ac ∗ gprot.Inv ac.γg ∗ gprot.psLb ac.γg σ0 ∗ antDone ac.γ i (.ae snd T prev pt ents lci) γc true T ∗
      viewO ac.γ i ov ⊢
    |={⊤}=> viewO ac.γ i ov ∗
      ((∃ c' : Nat, ⌜Nat.min lci (prev + ents.length) ≤ c'⌝ ∗ tokF ac.γ (.cidx (nameOf i) (c' : Int)) ∗
          tokF ac.γ (.reci (T : Int) (c' : Int))) ∨
       ∃ σ : PState, ⌜gprot.GInv ac.γg σ ∧ GrowsH σ0 σ ∧ σ.leader T = some snd ∧ snd ≠ i ∧ σ.term i ≤ T ∧
         ∀ v, ov = some v → v.flight = some (aeFact snd i T prev pt ents lci) ∧ v.dur.term = T ∧
           v.dur.log = σ.log i⌝ ∗ gprot.psLb ac.γg σ) := by
  iintro ⟨#Hinv, #Hg, #H0, #Hdn, Hvo⟩
  iunfold antDone at Hdn
  icases Hdn with ⟨%im, %hfr, #Hy⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  unfold antInv
  imod inv_acc_timeless (show (↑antN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  ihave ⟨Hvo, Hnodes, %hvv⟩ := nodes_viewO ac X k i hik hp.2.2.2.1 ov $$ [Hvo Hnodes]
  · iframe Hvo Hnodes
  unfold lkC
  icases Hl with ⟨%M, HM, %hM, Hss⟩
  ihave ⟨Hsl, Hscl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => srvSlot (GF := GF) ac.γ γa j (M j)) $$ Hss
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvp, Hta, %hx⟩
  icombine Hy HFD gives %hy
  obtain ⟨e, he, hem, hp0⟩ := hok.fdm γc _ hy
  cases hcl : e.cl
  rotate_left
  · -- closed: its report's record
    have hrp : RP.lookup γc ≠ none := hx.2.2 γc e he hcl hp0
    obtain ⟨x, hxl⟩ : ∃ x, RP.lookup γc = some x := by
      cases h : RP.lookup γc with
      | none => exact absurd h hrp
      | some x => exact ⟨x, rfl⟩
    obtain ⟨e', y', he', -, hy', hok'⟩ := hx.2.1 γc x hxl
    rw [hy] at hy'
    cases hy'
    obtain ⟨hxT, hxc⟩ := hok' ⟨rfl, snd, T, prev, pt, ents, lci, rfl⟩
    ihave ⟨Hb, Hbcl⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : SpscNames) x => repB (GF := GF) ac.γ i x)
      ((gmap_get?_eq RP γc).trans hxl)).1 $$ Hrpm
    obtain ⟨c', ox⟩ := x
    simp only [aeLow] at hxT hxc
    subst hxT
    rw [repB_some]
    icases Hb with ⟨#Ht1, #Ht2⟩
    ihave Hrpm := Hbcl $$ [Ht1 Ht2]
    · iframe Ht1 Ht2
    ihave Hsl : srvSlot ac.γ γa i (M i) $$ [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp Hta]
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, o
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp Hta]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp Hta
        ipureintro; exact hx
      ipureintro; exact hok
    ihave Hss := Hscl $$ %(fun j => srvSlot (GF := GF) ac.γ γa j (M j)) %(fun _ _ => rfl) Hsl
    imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Hss Hnodes] with -
    · iexists X
      iapply (antAt_lk ac γa hlk X).2
      iframe Hcoll Htok Hcp Hall Hlb Hnodes
      isplitr; · ipureintro; exact hp
      unfold lkC
      iexists M
      iframe HM Hss
      ipureintro; exact hM
    imodintro
    iframe Hvo
    ileft
    iexists c'
    iframe Ht1 Ht2
    ipureintro; exact hxc
  · -- open: the image frozen at the answer's, the entry's `vfP`
    have ho : o = some γc := (hok.opn γc e he).1 hcl
    subst ho
    obtain ⟨hfz, -⟩ := hok.frz γc _ rfl hy
    have hem' : e.m = NetMsg.ae snd T prev pt ents lci := hem
    ihave ⟨Hq, #Hlt, %hne⟩ : iprop(vfQ ac.γ i (some (aeFact snd i T prev pt ents lci)) ∗
        tokF ac.γ (.leader (nameOf snd) (T : Int)) ∗ ⌜snd ≠ i⌝) $$ [Hvp]
    · rw [openMsg_open he, hem']; simp only [vfO, vfP]; iexact Hvp
    -- the sender's leadership, raft's (its token in the invariant's map)
    ihave ⟨Htok, %htk⟩ := tokF_lookup ac.γ X.Tm _ $$ [Htok Hlt]
    · iframe Htok Hlt
    have hlX : X.σ.leader T = some snd := leader_of_tok hp.1 (hp.2.2.2.2.2.1 _ _ htk)
    -- the view's flight, by the pin
    ihave ⟨Hvo, Hq, %hfl⟩ : iprop(viewO ac.γ i ov ∗ vfQ ac.γ i (some (aeFact snd i T prev pt ents lci)) ∗
        ⌜∀ v, ov = some v → v.flight = some (aeFact snd i T prev pt ents lci)⌝) $$ [Hvo Hq]
    · cases ov with
      | none =>
        iframe Hvo Hq
        ipureintro; intro v h; cases h
      | some v =>
        simp only [viewO]
        icases Hvo with ⟨Hv, Hvf⟩
        unfold vfH vfQ
        ihave %h := ghostVar_agree _ _ _ _ _ $$ Hvf Hq
        iframe Hv Hvf Hq
        ipureintro; intro v' hv; cases hv; exact h
    -- a state later than `σ0` and the copy, with the image
    ihave ⟨Hqi, Hqcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ HM
    have hgi : (↑gprotN : CoPset) ⊆ (⊤ : CoPset) \ ↑antN := by unfold gprotN antN; solve_ndisj
    imod gprot.psLb_img (⊤ \ ↑antN) hgi ac.γg σ0 X.σ [i]
      (fun j hj => by rw [List.mem_singleton.mp hj, hids]; exact hi) M $$ [Hqi] with ⟨%σ, %hσ, #Hlb2, Hqi⟩
    · iframe Hg H0 Hlb
      iapply BigSepL.bigSepL_cons.2
      iframe Hqi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    ihave ⟨Hqi, -⟩ := BigSepL.bigSepL_cons.1 $$ Hqi
    ihave HM := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M j)) %(fun _ _ => rfl) Hqi
    ihave Hvp : vfO ac.γ i (openMsg EE (some γc)) $$ [Hq]
    · rw [openMsg_open he, hem']; simp only [vfO, vfP]; iframe Hq Hlt; ipureintro; exact hne
    ihave Hsl : srvSlot ac.γ γa i (M i) $$ [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp Hta]
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, some γc
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp Hta]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp Hta
        ipureintro; exact hx
      ipureintro; exact hok
    ihave Hss := Hscl $$ %(fun j => srvSlot (GF := GF) ac.γ γa j (M j)) %(fun _ _ => rfl) Hsl
    imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Hss Hnodes] with -
    · iexists X
      iapply (antAt_lk ac γa hlk X).2
      iframe Hcoll Htok Hcp Hall Hlb Hnodes
      isplitr; · ipureintro; exact hp
      unfold lkC
      iexists M
      iframe HM Hss
      ipureintro; exact hM
    imodintro
    iframe Hvo
    iright
    iexists σ
    iframe Hlb2
    ipureintro
    obtain ⟨hgσ, hg0, hgX, himg⟩ := hσ
    obtain ⟨m1, -, -, -, m5⟩ := himg i List.mem_cons_self
    have hub : (M i).ub = T := by
      have h1 := hfz.1
      have h2 := hfr.1
      simp only at h1 h2
      omega
    refine ⟨hgσ, hg0, hgX.2.2.1 T snd hlX, hne, by omega, fun v hv => ⟨hfl v hv, ?_, ?_⟩⟩
    · have hd := (hM i hi).2
      unfold ImgD durs at hd
      rw [hvv v hv] at hd
      omega
    · have hd := (hM i hi).2
      unfold ImgD durs at hd
      rw [hvv v hv] at hd
      rw [← hd.1, m1]

/-! ## The two laws -/

/-- **(helper hj) `AppFolH`, proved** (§12.2 F-3..F-7): the lookup at the view; closed, the reported commit
(`ApWhy.seen`); open, the request in flight with its facts at a lower bound (`ApWhy.fol`). -/
theorem ant_appFol (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (rc : RCtx GF)
    (hdone : rc.hk.net.done = fun j m γc ok rt => iprop(<pers> antDone ac.γ j m γc ok rt)) :
    antInv ac ∗ gprot.Inv ac.γg ⊢ AppFolH ac rc i := by
  iintro #⟨Hinv, Hg⟩
  unfold AppFolH
  iintro !> %v %c Hv Hvf %hann #Hd #Hf
  unfold cidxFol
  simp only [hdone]
  icases Hf with ⟨%T, %prev, %pt, %ents, %lci, %snd, %γc, #Hval, -, -, #Hdn, #Hack, %hc⟩
  imod ant_aeAckLb ac.γg i T prev pt ents lci (prev + ents.length) $$ [Hg Hval Hack] with ⟨%σ1, %h1, #H1⟩
  · iframe Hg Hval Hack
  imod ant_folRec ac γa hlk hids k i hik (some v) σ1 snd T prev pt ents lci γc $$ [Hvf Hv]
    with ⟨Hvo, Hr⟩
  · iframe Hinv Hg H1 Hdn
    simp only [viewO]; iframe Hv Hvf
  simp only [viewO]
  icases Hvo with ⟨Hv, Hvf⟩
  icases Hr with (⟨%c', %hc', #Ht1, -⟩ | ⟨%σ, %hσ, #Hlb⟩)
  · imodintro
    iframe Hv Hvf
    ileft
    iexists c'
    iframe Ht1
    ipureintro
    exact Nat.le_trans (Nat.le_min.mpr hc) hc'
  · obtain ⟨hgσ, hg1, hl, -, hterm, hview⟩ := hσ
    obtain ⟨hfl, hdt, hdl⟩ := hview v rfl
    obtain ⟨-, hae, hack⟩ := h1
    have hcur : v.cur = v.dur := by unfold NodeV.cur; rw [hann]; rfl
    have hack' : σ.acked i T (prev + ents.length) := hg1.2.2.2.2.2.2.1 _ _ _ hack
    have hagree : agree (σ.log i) (σ.llog T) (prev + ents.length) := by
      have hIA := hgσ.1.2.2.2.2.2.1
      rcases (hIA i T _ hack').2.2.2.2 (prev + ents.length) (Nat.le_refl _) with h | ⟨T'', h1, h2, -⟩
      · exact h
      · omega
    imodintro
    iframe Hv Hvf
    iright
    iexists snd, prev, pt, ents, lci, σ
    iframe Hlb
    ipureintro
    rw [hcur, hdt]
    exact ⟨hfl, hc.1, hc.2, hl, hack', AEok_growsH hg1 hae, by rw [hdl]; exact hagree⟩

/-- **(helper hj) `AeFolH`, proved** (§12.2 F-8, F-9): the lookup; closed, the record's `Tok.reci Tf c'`; open,
refuted (`i` leads `T ≥ Tf` with its term at most `Tf`, so it leads `Tf`, as the request's sender `≠ i` does). -/
theorem ant_aeFol (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (rc : RCtx GF)
    (hdone : rc.hk.net.done = fun j m γc ok rt => iprop(<pers> antDone ac.γ j m γc ok rt)) :
    antInv ac ∗ gprot.Inv ac.γg ⊢ AeFolH ac rc i := by
  iintro #⟨Hinv, Hg⟩
  unfold AeFolH
  iintro !> %T %Tf %c #Hl %hTf #Hd #Hf
  unfold cidxFolAt
  simp only [hdone]
  icases Hf with ⟨%prev, %pt, %ents, %lci, %snd, %γc, -, -, -, #Hdn, -, %hc⟩
  imod ant_leaderLb ac.γg T i $$ [Hg Hl] with ⟨%σ1, %h1, #H1⟩
  · iframe Hg Hl
  imod ant_folRec ac γa hlk hids k i hik none σ1 snd Tf prev pt ents lci γc $$ [] with ⟨-, Hr⟩
  · iframe Hinv Hg H1 Hdn
    simp only [viewO]; itrivial
  icases Hr with (⟨%c', %hc', -, #Ht2⟩ | ⟨%σ, %hσ, -⟩)
  · imodintro
    iexists c'
    iframe Ht2
    ipureintro
    exact Nat.le_trans (Nat.le_min.mpr hc) hc'
  · exfalso
    obtain ⟨hgσ, hg1, hls, hne, hterm, -⟩ := hσ
    have hli : σ.leader T = some i := hg1.2.2.1 T i h1.2
    have hTi : T ≤ σ.term i := leader_le_term hgσ.1 hli
    have hTT : T = Tf := by omega
    subst hTT
    rw [hli] at hls
    exact hne (Option.some.inj hls).symm

end defs

end HraftAnt
end EtcdGrove
end Perennial
