/-
Lean-first (no Rocq counterpart).

# #68 H2b: the tracer's per-node invariant, the client's half (helper tv, 2026-11-30)

The deployment's report state of node `i` (the sink's `R`, `antRV`), refining helper dl's `antR`
(`TracerLaws.lean`) with what the tracer itself keeps true of its view `v` between reports:

* `idleTok`: the view and the slot, idle (the report protocol's, `Proto/Defs.lean`), and a time receipt per
  report (`⧗ r`, the sink counter's bound, helper dl);
* **no write announced** (`v.ann = none`): a write's report (`Sink.Begin`) and its commit happen under the
  sink's lock, and the report's continuation gives the report state back only once the write is made
  (`antCl`, `ant_disarm`: the view after it, `madeOf`, announces nothing);
* **the arm slot empty** (`armH γa i none`, the σ link's, `Proto/Link.lean`): the tracer's half, which a
  write's report arms (`ant_arm`) and the made write's token gives back;
* **the role reported** (`roleG γr i v.role`): half of a ghost variable whose other half is the tracer's
  `roleMu` invariant's (`roleR`, `antRoleR`): the role last reported (`lastRole`) is the view's;
* **the tokens the view entitles** (`viewToks`: as leader, its leadership of its term; having voted in its
  term, its vote), minted by the reports that made the view so (`accOk_roleLeader`,
  `accOk_stableSetVoteTerm`).

Proved here (no axiom, no `sorry`):
* `antV_report`: **a report, generically**, over `antRV`: the caller's acceptance of the report at the
  view it finds (`hC`, an entailment from the view's facts and the caller's resources to the report's
  `AccOkC`, its tokens and a lower bound of raft's state), registered on a synced state
  (`ant_register_syncC`), acknowledged and claimed (`antV_ack`);
* `antV_write`: **a write's report** (`stWriteLaw`/`logWriteLaw`/`logDelLaw`'s shape): registered, armed
  (`ant_arm`), and from the made token (`antCl`) back to the report state, the made view the tracer's own
  (helper tv's `slotQ`/`armRec` in the arm slot, `Proto/Link.lean`);
* `antV_roleOther`: **a follower or candidate role report** (`roleStep1`'s report branch at any view:
  `sim_roleOther`, the node's `Tok.ready`), updating `lastRole`'s ghost.

What the remaining laws need beyond this (the coupling of the view with raft's own state, which raft does
not export to the client): `notes/hraft-antithesis-h2-refinement.md` §8, "Helper tv".
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

/-! ## The view's tokens -/

section pure
variable [GooseExts]

/-- **The tokens node `i`'s view `v` entitles it to**: as leader, its leadership of its term
(`Tok.leader`, minted by its `role leader` report); having voted in its term, its vote (`Tok.vote`, minted by
its `stable.set LastVoteTerm` report). -/
def viewToks (i : SID) (v : NodeV) : List Tok :=
  (if v.role = leader then [Tok.leader (nameOf i) (v.dur.term : Int)] else []) ++
  (if v.dur.vterm = v.dur.term ∧ 0 < v.dur.term ∧ v.dur.vcand ≠ [] then
    [Tok.vote (nameOf i) (v.dur.term : Int) (nameOf v.dur.vcand)] else [])

/-- A view that is no leader's, its stores unchanged, is entitled to no more. -/
theorem viewToks_sub (i : SID) (v v' : NodeV) (hr : v'.role ≠ leader) (hd : v'.dur = v.dur) :
    ∀ t ∈ viewToks i v', t ∈ viewToks i v := by
  intro t ht
  unfold viewToks at ht ⊢
  split at ht
  · exact absurd ‹_› hr
  · rw [List.nil_append, hd] at ht
    exact List.mem_append_right _ ht

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

theorem tokSet_sub (γ : AntNames) (l1 l2 : List Tok) (h : ∀ t ∈ l2, t ∈ l1) :
    tokSet (GF := GF) γ l1 ⊢ tokSet γ l2 := by
  unfold tokSet
  iintro #H !> %t %ht
  iapply H; ipureintro; exact h t ht

/-- Half of node `i`'s **role reported** (the other half is `roleMu`'s, `antRoleR`). -/
def roleG (γr : SID → GName) (i : SID) (role : Str) : IProp GF := ghostVar (γr i) (1 : Qp).half role

/-- **`roleMu`'s ghost content** (`TracerCtx.roleR`): the role last reported, half of `roleG`. -/
def antRoleR (γr : SID → GName) (i : SID) : GoString → IProp GF := fun role => roleG γr i role

/-- **Node `i`'s report state after `r` reports** (the deployment's sink `R`): idle at a view `v` that
announces no write, its arm slot empty, the role it reported, the tokens it is entitled to, and a time
receipt per report. -/
def antRV (ac : AntCtx GF) (γa γr : SID → GName) (i : SID) (r : Nat) : IProp GF :=
  iprop(∃ v : NodeV, idleTok ac i r v ∗ ⧗ r ∗ armH γa i none ∗ roleG γr i v.role ∗ ⌜v.ann = none⌝ ∗
    tokSet ac.γ (viewToks i v))

/-- **The sink's context of raft server `i`** (`antSC` over `antRV`). -/
def antSCV (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) : SinkCtx GF :=
  { P := antProto ac, id := W64 ((k + 1 : Nat) : Int), name := nameOf i, gen := W64 1, R := antRV ac γa γr i }

theorem antSCV_R (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) :
    (antSCV ac γa γr k i).R = antRV ac γa γr i := rfl

/-- **A report's acceptance from the caller** (`antV_report`'s premise): at the view `v` it finds (no write
announced, the role reported, the view's tokens) and with its resources `P`, the caller shows the report of
`ev` accepted to the view `f v` (same stores): its `AccOkC`, its token premises, its tickets, a lower bound
`σ1` of raft's state with the protocol premise, and what it keeps once the minted tokens are in (`Post v`). -/
def RepAcc (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV) (P : IProp GF)
    (Post : NodeV → IProp GF) : Prop :=
  ∀ v : NodeV, iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i v) ∗ P) ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (c : CpIO) (σ1 : PState),
      ⌜AccOkC ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A c.1 ∧ AStableT i v A ∧ A σ1 ∧
        CpOk (atNode (nameOf i) ev) c ∧ (f v).dur = v.dur⌝ ∗
      tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ gprot.psLb ac.γg σ1 ∗ (tokSet ac.γ nt -∗ cpOut ac.γ c -∗ Post v)

/-- **The acknowledgment of a report claims its answer** (`ant_ack` for `antSCV`). -/
theorem antV_ack (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (r : Nat) (ev : Event) (v' : NodeV) (nt : List Tok) (c : CpIO) :
    antInv ac ∗ waitTokC ac i (r + 1) (atNode (nameOf i) ev) v' nt c ∗
      sendOk (antSCV ac γa γr k i).P (repOf (antSCV ac γa γr k i) (r + 1) ev) ⊢
    |={⊤}=> idleTok ac i (r + 1) v' ∗ tokSet ac.γ nt ∗ cpOut ac.γ c := by
  iintro ⟨#Hinv, Hw, Hok⟩
  unfold sendOk repOf
  simp only [antSCV, antProto]
  icases Hok with (Ht | Hst)
  · have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn]
    iapply ant_claimC ac ⊤ CoPset.subseteq_top k i (r + 1) (atNode (nameOf i) ev) v' nt c hik
    iframe Hinv Hw
    iexact Ht
  · unfold antStale
    icases Hst with %h
    exfalso
    have : uint.nat (W64 1) = 1 := by word
    omega

variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **A report, generically, over the report state `antRV`**: the caller's acceptance `hC` of the event `ev`
at the view `v` it finds (with the view's facts: no write announced, the role reported, the view's tokens,
and the caller's resources `P`), to a view `f v` with the same stores: the report's `AccOkC`, its token
premises, its tickets, a lower bound `σ1` of raft's state with the protocol premise, and what the caller
keeps once the tokens minted are in (`Post`). The report is registered on a synced state
(`ant_register_syncC`) and claimed on its acknowledgment; the continuation gets the registration's
record, the view idle at `f v`, the receipts, the empty arm slot and `Post`. -/
theorem antV_report (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF) (Post : NodeV → IProp GF)
    (hC : RepAcc ac γr i ev f P Post)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ P ∗
      (∀ (r' : Nat) (v : NodeV) (x : RegV), regF ac.γ i r' x -∗ ⌜x.2.1 = f v⌝ -∗ idleTok ac i r' (f v) -∗
        ⧗ r' -∗ armH γa i none -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, HP, Hk⟩
  iunfold emitStep
  rw [show (antSCV ac γa γr k i).R r = antRV ac γa γr i r from rfl]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, #Hvt⟩
  ihave ⟨%hb, Hrs⟩ := receipt_add_one_lt r $$ [Hrc Hrs]
  · iframe Hrc Hrs
  have hle := ReceiptBoundLe.le (GF := GF) (2 ^ 62)
  have hr : r + 1 < 2 ^ 64 := by omega
  imod hC v $$ [Hrole HP] with ⟨%toks, %nt, %A, %c, %σ1, %hacc, #Hts, Hcin, #Hlb, HPost⟩
  · iframe Hrole Hvt HP
    ipureintro; exact hann
  obtain ⟨hacc, hst, hA1, hcp, hvd⟩ := hacc
  imod ant_register_syncC ac hs hL ⊤ CoPset.subseteq_top hE' k i r v (atNode (nameOf i) ev) (f v) toks nt A c
    σ1 hik hr hacc hst hboot hvd hcp hA1 $$ [Hinv Hidle Hts Hcin Hg Hlb] with ⟨Hw, Hsent⟩
  · iframe Hinv Hidle Hts Hcin Hg Hlb
  imodintro
  isplitr
  · ipureintro; exact ⟨hr, hfit⟩
  isplitl [Hsent]
  · simp only [antSCV, antProto]
    have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn, w64_succ]
    iexact Hsent
  iintro #Hok
  iunfold waitTokC at Hw
  icases Hw with ⟨Hsl, #Hreg, %hr'⟩
  imod antV_ack ac γa γr k i hik hk r ev (f v) nt c $$ [Hinv Hsl Hreg Hok] with ⟨Hidle, #Hnt, Hout⟩
  · iframe Hinv Hok
    unfold waitTokC
    iframe Hsl Hreg
    ipureintro; exact hr'
  iapply Hk $$ %(r + 1) %v %((atNode (nameOf i) ev, f v, nt, c) : RegV) Hreg [] Hidle Hrs Harm [HPost Hout]
  · ipureintro; rfl
  iapply HPost $$ Hnt Hout

/-- **A report that keeps the view's facts** (`antV_report` whose `Post` gives the role reported, the
tokens and no write announced at `f v`): the continuation gets the report state back. -/
theorem antV_reportKeep (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF)
    (Post : IProp GF)
    (hC : RepAcc ac γr i ev f P
      (fun v => iprop(⌜(f v).ann = none⌝ ∗ roleG γr i (f v).role ∗ tokSet ac.γ (viewToks i (f v)) ∗ Post)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, HP, Hk⟩
  iapply antV_report ac hs hL hE' γa γr k i hik hk ev f hboot P _ hC r hfit Q
  iframe Hinv Hg HP
  iintro %r' %v %x - - Hidle Hrs Harm ⟨%hann, Hrole, #Hvt, HPo⟩
  iapply Hk $$ %r' [Hidle Hrs Harm Hrole] HPo
  iunfold antRV
  iexists f v
  iframe Hidle Hrs Harm Hrole Hvt
  ipureintro; exact hann

/-! ## A write's report -/

/-- **A write's report** (the store laws' shape, `stWriteLaw`/`logWriteLaw`/`logDelLaw`): the caller's
acceptance of the event `ev` announcing the write `w` at the view it finds (`hC`: as `antV_report`'s, to the
view `{v with ann := some w}`; it gives back the role reported and the tokens of the view after the write,
`madeOf`, and keeps `W`); the step registers the report, arms the write (`ant_arm`: the store's evidence
`antAr`, which the store hands raft), and from the made token (`antCl`, which raft hands back) disarms it
(`ant_disarm`), the view made the tracer's own (`slotQ`, `armRec`), back to the report state. -/
theorem antV_write (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64) (ev : Event) (w : Write) (hboot : ev.e ≠ go!"boot")
    (P W : IProp GF)
    (hC : RepAcc ac γr i ev (fun v => { v with ann := some w }) P
      (fun v => iprop(roleG γr i v.role ∗ tokSet ac.γ (viewToks i (madeOf { v with ann := some w })) ∗ W)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) :
    antInv ac ∗ gprot.Inv ac.γg ∗ P ⊢
    emitStep (antSCV ac γa γr k i) ev r
      (fun r' => iprop(W ∗ antAr γa i (wop w) ∗ (antCl γa i (wop w) ={⊤}=∗ antRV ac γa γr i r'))) := by
  iintro ⟨#Hinv, #Hg, HP⟩
  iapply antV_report ac hs hL hE' γa γr k i hik hk ev (fun v => { v with ann := some w }) hboot P _ hC r hfit
  iframe Hinv Hg HP
  iintro %r' %v %x #Hreg %hx Hidle Hrs Harm ⟨Hrole, #Hvt, HW⟩
  iunfold idleTok at Hidle
  icases Hidle with ⟨Hsl, Hview⟩
  ihave ⟨Hq1, Hq2⟩ := (slotH_split ac.γ i r').1 $$ Hsl
  imod ant_arm ac γa hlk ⊤ CoPset.subseteq_top k i hik r' { v with ann := some w } w rfl
    $$ [Hinv Hq1 Hview Harm Hreg] with Harm
  · iframe Hinv Hq1 Hview Harm
    unfold armRec
    iexists x
    iframe Hreg
    ipureintro; exact hx
  imodintro
  iframe HW
  isplitl [Harm]
  · unfold antAr
    iexists w, r', { v with ann := some w }
    iframe Harm
    ipureintro; rfl
  iintro Hcl
  unfold antCl
  icases Hcl with ⟨%w2, %r2, %v2, %hw2, Hcl⟩
  imod ant_disarm ac γa hlk ⊤ CoPset.subseteq_top k i hik r2 v2 w2 $$ [Hinv Hcl]
    with ⟨Harm, Hq, Hview, #Hrec2, %hann2⟩
  · iframe Hinv Hcl
  iunfold armRec at Hrec2
  icases Hrec2 with ⟨%x2, #Hreg2, %hx2⟩
  unfold slotQ
  ihave %hsl := ghostVar_agree _ _ _ _ _ $$ Hq Hq2
  simp only [Prod.mk.injEq, and_true] at hsl
  subst hsl
  unfold regF
  ihave %hxx := ghostMapElem_agree _ _ _ _ _ _ $$ Hreg Hreg2
  subst hxx
  have hv2 : v2 = { v with ann := some w } := by rw [← hx2, hx]
  subst hv2
  imodintro
  iunfold antRV
  iexists madeOf { v with ann := some w }
  iframe Hrs Harm Hvt
  isplitl [Hq Hq2 Hview]
  · unfold idleTok
    iframe Hview
    iapply (slotH_split ac.γ i r2).2
    unfold slotQ
    iframe Hq Hq2
  isplitl [Hrole]
  · rw [show (madeOf ({ v with ann := some w } : NodeV)).role = v.role from rfl]
    iexact Hrole
  ipureintro; rfl

/-! ## The role reports -/

theorem evRoleV_eq (role : Str) : evRoleV role = evRole role := rfl

/-- **A follower or candidate role report** (`roleStep1`'s report branch, `old ≠ role`): from any view (the
role reported `old`, `roleMu`'s half), the node's readiness (`Tok.ready`, minted by its boot report) and raft's
invariant, the report (`sim_roleOther`), both halves of the role reported moved to `role`. -/
theorem antV_roleOther (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (old role : Str) (hrole : role = follower ∨ role = candidate) (Q : IProp GF)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ roleG γr i old ∗ Q ⊢
    emitStep (antSCV ac γa γr k i) (evRoleV role) r
      (fun r' => iprop(antRV ac γa γr i r' ∗ roleG γr i role ∗ Q)) := by
  have hnl : role ≠ leader := by
    rcases hrole with h | h <;> subst h <;> decide
  have hC : RepAcc ac γr i (evRoleV role) (fun v => roleV v role)
      iprop(roleG γr i old ∗ tokF ac.γ (.ready (nameOf i)) ∗ gprot.Inv ac.γg)
      (fun v => iprop(⌜(roleV v role).ann = none⌝ ∗ roleG γr i (roleV v role).role ∗
        tokSet ac.γ (viewToks i (roleV v role)) ∗ roleG γr i role)) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hold, #Hrd, #Hg⟩
    unfold roleG
    imod ghostVar_update_halves role (γr i) _ _ $$ Hrole Hold with ⟨Hrole, Hold⟩
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, %_, #Hlb⟩
    imodintro
    iexists [Tok.ready (nameOf i)], [], (fun _ => True), cpNone, σ1
    isplitr
    · ipureintro
      refine ⟨?_, fun _ _ h _ _ _ => h, trivial, ?_, rfl⟩
      · rw [evRoleV_eq]
        exact (accOk_roleOther simLaws.roleOther ac.cfg i v role hrole).c _
      · have hk : (atNode (nameOf i) (evRoleV role)).kind = [] := rfl
        have he : (atNode (nameOf i) (evRoleV role)).e = go!"role" := rfl
        exact cpOk_none (by rw [hk]; decide) (by rw [he]; decide) (by rw [he]; decide)
    isplitr
    · iapply tokSet_cons
      iframe Hrd
      iapply tokSet_nil
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    isplitr
    · iexact Hlb
    iintro - -
    dsimp only
    rw [show (roleV v role).role = role from rfl]
    iframe Hrole Hold
    isplitr
    · ipureintro; exact hann
    iapply tokSet_sub ac.γ _ _ (viewToks_sub i v (roleV v role) hnl rfl)
    iexact Hvt
  iintro ⟨#Hinv, #Hg, #Hrd, Hold, HQ⟩
  iapply antV_reportKeep ac hs hL hE' γa γr k i hik hk (evRoleV role) (fun v => roleV v role)
    (by show go!"role" ≠ go!"boot"; decide) _ (roleG γr i role) hC r hfit
  iframe Hinv Hg Hold Hrd
  iintro %r' HR Hro
  imodintro
  iframe HR Hro HQ

/-! ## The role mirror and the role laws -/

/-- **The deployment's mirror of raft's role** (hook R6's `hk.elect.role`, kept in raft's `state` cell's
invariant): raft's state is a follower, candidate or leader, and as leader the facts its election gave the
observers (`LF`, persistent: the deployment's choice of what `obsArg`'s leader case gives, `ant_roleLaw`'s
`hLF`). -/
def antMirror (LF : SID → IProp GF) (i : SID) (st : w32) : IProp GF :=
  iprop(⌜uint.nat st ≤ 2⌝ ∗ □ (⌜st = stLeader⌝ -∗ LF i))

instance antMirror_persistent LF i st : Persistent (antMirror (GF := GF) LF i st) := by
  unfold antMirror; infer_instance

/-- **The deployment's role law** (`NewRaft`'s premise `roleLaw`) for the mirror `antMirror`, when the
leader's observation facts give `LF`. -/
theorem ant_roleLaw (γ : gprot.GNames) (rc : RCtx GF) (i : SID) (LF : SID → IProp GF)
    (hrole : rc.hk.elect.role = antMirror LF)
    (hLF : ∀ s : SState, obsArg γ rc.hk i s (interface.mkOk RaftState.ty #stLeader) ⊢ LF i) :
    roleLaw γ rc i := by
  intro st0 st s hst
  rw [hrole]
  iintro ⟨#Harg, -⟩
  imodintro
  unfold antMirror
  isplitr
  · ipureintro
    rcases hst with h | h | h <;> subst h
    all_goals first | (unfold stFollower; word) | (unfold stCandidate; word) | (unfold stLeader; word)
  iintro !> %hl
  subst hl
  iapply hLF s
  iexact Harg

/-- **The leader report's acceptance** (what `ant_syncLaw` takes): from the leader's facts `LF` (the mirror
at `Leader`), the role last reported `old` (not `leader`), the node's readiness and the protocol's
invariants, the report `role leader` accepted at the view found, both halves of the role reported moved to
`leader`. Not provable from what the tracer holds (`notes/hraft-antithesis-h2-refinement.md` §8, "Helper
tv": `sim_roleLeader` needs the view a candidate's at the election's term, its log the leader's log and its
own vote recorded, which raft does not export). -/
def LeadAcc (ac : AntCtx GF) (γr : SID → GName) (i : SID) (LF : SID → IProp GF) : Prop :=
  ∀ old : Str, old ≠ leader → RepAcc ac γr i (evRoleV leader) (fun v => { v with role := leader, xfer := false })
    iprop(LF i ∗ roleG γr i old ∗ tokF ac.γ (.ready (nameOf i)) ∗ gprot.Inv ac.γg)
    (fun v => iprop(⌜({ v with role := leader, xfer := false } : NodeV).ann = none⌝ ∗
      roleG γr i ({ v with role := leader, xfer := false } : NodeV).role ∗
      tokSet ac.γ (viewToks i { v with role := leader, xfer := false }) ∗ roleG γr i leader))

theorem roleNameV_0 : roleNameV 0 = follower := rfl
theorem roleNameV_1 : roleNameV 1 = candidate := rfl
theorem roleNameV_2 : roleNameV 2 = leader := rfl

/-- **The deployment's `syncLaw`**: a role report off raft's main goroutine (`syncStep`), for the tracer of
node `i` over the deployment's sink (`antSCV`), `lastRole`'s ghost (`antRoleR`) and the mirror (`antMirror`):
a follower or candidate report is accepted (`antV_roleOther`), a leader report by `LeadAcc` (a hypothesis:
see its docstring); every role report fits (helper rf: `repFits_role`, from the deployment's sizes `AntSizes`). -/
theorem ant_syncLaw (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR γr i) (hmir : tc.rc.hk.elect.role = antMirror LF) (hi : tc.i = i)
    (hsz : AntSizes ac)
    (hLead : LeadAcc ac γr i LF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢ syncLaw tc := by
  have hn : (antSCV ac γa γr k i).name.length ≤ 68 := by
    show (nameOf i).length ≤ 68
    have := nameOf_len i
    have := hsz.2.1 i (List.mem_of_getElem? hik)
    omega
  have hfit : ∀ (role : Str), role.length ≤ 32 → ∀ r : Nat,
      repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role)) :=
    fun role hr r => repFits_role _ _ _ hn hr
  iintro #⟨Hinv, Hg, Hrd⟩
  unfold syncLaw syncStep roleStep1
  rw [hsc, hrR, hmir, hi]
  iintro !> %old Hold %st #Hmir
  imodintro
  isplitr
  · iexact Hmir
  unfold antMirror
  icases Hmir with ⟨%hst, #HLF⟩
  isplit
  · iintro %_
    imodintro
    iframe Hold
  iintro %hne %r
  unfold antRoleR
  rw [antSCV_R]
  have h3 : uint.nat st = 0 ∨ uint.nat st = 1 ∨ uint.nat st = 2 := by omega
  rcases h3 with h | h | h
  · rw [h, roleNameV_0]
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old follower (Or.inl rfl) iprop(True) r
      (hfit _ (by decide) r)
    iframe Hinv Hg Hrd Hold
  · rw [h, roleNameV_1]
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old candidate (Or.inr rfl) iprop(True) r
      (hfit _ (by decide) r)
    iframe Hinv Hg Hrd Hold
  · have hst2 : st = stLeader := by unfold stLeader; word
    rw [h, roleNameV_2] at hne ⊢
    ihave #HL := HLF $$ %hst2
    iapply antV_reportKeep ac hs hL hE' γa γr k i hik hk (evRoleV leader)
      (fun v => { v with role := leader, xfer := false }) (by show go!"role" ≠ go!"boot"; decide) _
      (roleG γr i leader) (hLead old hne) r (hfit _ (by decide) r)
    iframe Hinv Hg HL Hold Hrd
    iintro %r' HR Hro
    imodintro
    iframe HR Hro

end defs

end HraftAnt
end EtcdGrove
end Perennial
