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
* (helper sl: `antV_write` became `TracerStores.lean`'s `antV_writeV`, its acceptance lent the view);
* `antV_roleOther`: **a follower or candidate role report** (`roleStep1`'s report branch at any view:
  `sim_roleOther`, the node's `Tok.ready`), updating `lastRole`'s ghost.

(helper rw, 2026-11-30) Also proved here:
* `ant_winView`: **a write's window against the tracer's view**: the deployment keeps raft's crash token
  (`inv antCrN (srvCrashTok rc)`), so it opens raft's crash state itself and reads, against the quarters a
  window lends (`srvVPq`, `stVq`), that the view's log and vote term are the window's state's, its stored
  term and candidate the stable store's, coupled to the state (`termDurOk`, `voteMatches`) (`ant_durPeek`,
  `durBody_peek`);
* (helper lcd) the role protocol over raft's role mirror, the pending observation and the synced flag (`roleSI`,
  `RInv`, the hooks `antElect`), `ant_roleLaw`, and the view-lending report (`RepAccL`, `antV_reportL`); the syncs and
  `ant_obsLaw`, with the leader reports, are in `TracerLead.lean`.

What the remaining laws need beyond this (the role reported against the window's role, which needs an
exclusive client piece in raft's windows; the leader report; terms below `2^63`):
`notes/hraft-antithesis-h2-refinement.md` §8, "Helper tv" and "Helper rw".
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Link
public import Dsverify.Proof.github_com.hashicorp.raft.core.ObsHelpers
public import Dsverify.Proof.github_com.hashicorp.raft.core.Crash

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img imgQ srvOwn gprotN)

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


/-- **Node `i`'s report state after `r` reports** (the deployment's sink `R`): idle at a view `v` that
announces no write, its arm slot empty, the role it reported, (helper sl) a stored term of at least `1` (the
boot's; terms only grow, the writes' laws show it of the view they make) and below `2^63` (raft's terms are
below `2^62`, gprot's receipts), the tokens it is entitled to, a time
receipt per report, and (helper fa) its half of the FSM position at the view's `applied` (`appH`: the traced
FSM's state holds the other half, so an apply report knows the view's last command applied). -/
def antRV (ac : AntCtx GF) (γa γr : SID → GName) (i : SID) (r : Nat) : IProp GF :=
  iprop(∃ v : NodeV, idleTok ac i r v ∗ ⧗ r ∗ armH γa i none ∗ roleG γr i v.role ∗ ⌜v.ann = none⌝ ∗
    ⌜1 ≤ v.dur.term ∧ v.dur.term < 2 ^ 63⌝ ∗ tokSet ac.γ (viewToks i v) ∗ appH ac.γ i v.applied ∗
    vfH ac.γ i v.flight)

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

/-- (helper lcd) **A report's acceptance with the view lent** (`RepAcc` with the tracer's half of its view `v`, given
back): the acceptance may read raft's state against the view (`ant_winView`). -/
def RepAccL (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV) (P : IProp GF)
    (Post : NodeV → IProp GF) : Prop :=
  ∀ v : NodeV, iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i v) ∗ viewH ac.γ i v ∗ P) ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (c : CpIO) (σ1 : PState),
      ⌜AccOkC ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A c.1 ∧ AStableT i v A ∧ A σ1 ∧
        CpOk (atNode (nameOf i) ev) c ∧ (f v).dur = v.dur⌝ ∗
      tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ gprot.psLb ac.γg σ1 ∗ viewH ac.γ i v ∗
      (tokSet ac.γ nt -∗ cpOut ac.γ c -∗ Post v)

theorem repAccL_of (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV) (P : IProp GF)
    (Post : NodeV → IProp GF) (h : RepAcc ac γr i ev f P Post) : RepAccL ac γr i ev f P Post := by
  intro v
  iintro ⟨%hann, Hrole, #Hvt, Hv, HP⟩
  imod h v $$ [Hrole HP] with ⟨%toks, %nt, %A, %c, %σ1, %hacc, #Hts, Hcin, #Hlb, HPost⟩
  · iframe Hrole Hvt HP; ipureintro; exact hann
  imodintro
  iexists toks, nt, A, c, σ1
  iframe Hts Hcin Hlb Hv HPost
  ipureintro; exact hacc

/-- (helper lcd) `antV_report` with the view lent to the acceptance (`RepAccL`).
 **A report, generically, over the report state `antRV`**: the caller's acceptance `hC` of the event `ev`
at the view `v` it finds (with the view's facts: no write announced, the role reported, the view's tokens,
and the caller's resources `P`), to a view `f v` with the same stores: the report's `AccOkC`, its token
premises, its tickets, a lower bound `σ1` of raft's state with the protocol premise, and what the caller
keeps once the tokens minted are in (`Post`). The report is registered on a synced state
(`ant_register_syncC`) and claimed on its acknowledgment; the continuation gets the registration's
record, the view idle at `f v`, the receipts, the empty arm slot, (helper fa) the FSM position's half at `v`'s
`applied` and `Post`. -/
theorem antV_reportL (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF) (Post : NodeV → IProp GF)
    (hC : RepAccL ac γr i ev f P Post)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗
      (∀ (r' : Nat) (v : NodeV) (x : RegV), regF ac.γ i r' x -∗ ⌜x.2.1 = f v⌝ -∗ idleTok ac i r' (f v) -∗
        ⧗ r' -∗ armH γa i none -∗ appH ac.γ i v.applied -∗ ⌜1 ≤ (f v).dur.term ∧ (f v).dur.term < 2 ^ 63⌝ -∗
        vfH ac.γ i v.flight -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iunfold emitStep
  rw [show (antSCV ac γa γr k i).R r = antRV ac γa γr i r from rfl]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, %ht1, #Hvt, Happ, Hvf⟩
  iunfold idleTok at Hidle
  icases Hidle with ⟨Hsl, Hview⟩
  ihave ⟨%hb, Hrs⟩ := receipt_add_one_lt r $$ [Hrc Hrs]
  · iframe Hrc Hrs
  have hle := ReceiptBoundLe.le (GF := GF) (2 ^ 62)
  have hr : r + 1 < 2 ^ 64 := by omega
  imod hC v $$ [Hrole HP Hview] with ⟨%toks, %nt, %A, %c, %σ1, %hacc, #Hts, Hcin, #Hlb, Hview, HPost⟩
  · iframe Hrole Hvt HP Hview
    ipureintro; exact hann
  ihave Hidle : idleTok ac i r v $$ [Hsl Hview]
  · unfold idleTok; iframe
  obtain ⟨hacc, hst, hA1, hcp, hvd⟩ := hacc
  imod ant_register_syncC ac hs hL ⊤ CoPset.subseteq_top hE' k i r v (atNode (nameOf i) ev) (f v) toks nt A c
    σ1 hik hr hacc hst hboot hvd hcp rfl hA1 $$ [Hinv Hidle Hts Hcin Hg Hlb Hrdy] with ⟨Hw, Hsent⟩
  · iframe Hinv Hidle Hts Hcin Hg Hlb Hrdy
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
  iapply Hk $$ %(r + 1) %v %((atNode (nameOf i) ev, f v, nt, c) : RegV) Hreg [] Hidle Hrs Harm Happ [] Hvf [HPost Hout]
  · ipureintro; rfl
  · ipureintro; rw [hvd]; exact ht1
  iapply HPost $$ Hnt Hout

/-- **A report, generically, over the report state `antRV`**: the caller's acceptance `hC` of the event `ev`
at the view `v` it finds (with the view's facts: no write announced, the role reported, the view's tokens,
and the caller's resources `P`), to a view `f v` with the same stores: the report's `AccOkC`, its token
premises, its tickets, a lower bound `σ1` of raft's state with the protocol premise, and what the caller
keeps once the tokens minted are in (`Post`). The report is registered on a synced state
(`ant_register_syncC`) and claimed on its acknowledgment; the continuation gets the registration's
record, the view idle at `f v`, the receipts, the empty arm slot, (helper fa) the FSM position's half at `v`'s
`applied` and `Post`. -/
theorem antV_report (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF) (Post : NodeV → IProp GF)
    (hC : RepAcc ac γr i ev f P Post)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗
      (∀ (r' : Nat) (v : NodeV) (x : RegV), regF ac.γ i r' x -∗ ⌜x.2.1 = f v⌝ -∗ idleTok ac i r' (f v) -∗
        ⧗ r' -∗ armH γa i none -∗ appH ac.γ i v.applied -∗ ⌜1 ≤ (f v).dur.term ∧ (f v).dur.term < 2 ^ 63⌝ -∗
        vfH ac.γ i v.flight -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  exact antV_reportL ac hs hL hE' γa γr k i hik hk ev f hboot P Post (repAccL_of ac γr i ev f P Post hC) r hfit Q

/-- **A report that keeps the view's facts** (`antV_report` whose `Post` gives the role reported, the
tokens and no write announced at `f v`): the continuation gets the report state back. -/
theorem antV_reportKeep (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF)
    (Post : IProp GF)
    (hC : RepAcc ac γr i ev f P
      (fun v => iprop(⌜(f v).ann = none⌝ ∗ roleG γr i (f v).role ∗ tokSet ac.γ (viewToks i (f v)) ∗ Post)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF)
    (hap : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hfl : ∀ v, (f v).flight = v.flight := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iapply antV_report ac hs hL hE' γa γr k i hik hk ev f hboot P _ hC r hfit Q
  iframe Hinv Hg Hrdy HP
  iintro %r' %v %x - - Hidle Hrs Harm Happ %ht1 Hvf ⟨%hann, Hrole, #Hvt, HPo⟩
  iapply Hk $$ %r' [Hidle Hrs Harm Hrole Happ Hvf] HPo
  iunfold antRV
  iexists f v
  rw [hap v, hfl v]
  iframe Hidle Hrs Harm Hrole Hvt Happ Hvf
  isplitr
  · ipureintro; exact hann
  ipureintro; exact ht1

/-- (helper lcd) `antV_reportKeep` with the view lent (`RepAccL`). **A report that keeps the view's facts** (`antV_report` whose `Post` gives the role reported, the
tokens and no write announced at `f v`): the continuation gets the report state back. -/
theorem antV_reportKeepL (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF)
    (Post : IProp GF)
    (hC : RepAccL ac γr i ev f P
      (fun v => iprop(⌜(f v).ann = none⌝ ∗ roleG γr i (f v).role ∗ tokSet ac.γ (viewToks i (f v)) ∗ Post)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF)
    (hap : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hfl : ∀ v, (f v).flight = v.flight := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iapply antV_reportL ac hs hL hE' γa γr k i hik hk ev f hboot P _ hC r hfit Q
  iframe Hinv Hg Hrdy HP
  iintro %r' %v %x - - Hidle Hrs Harm Happ %ht1 Hvf ⟨%hann, Hrole, #Hvt, HPo⟩
  iapply Hk $$ %r' [Hidle Hrs Harm Hrole Happ Hvf] HPo
  iunfold antRV
  iexists f v
  rw [hap v, hfl v]
  iframe Hidle Hrs Harm Hrole Hvt Happ Hvf
  isplitr
  · ipureintro; exact hann
  ipureintro; exact ht1

/-- **A report's acceptance with a frame** (`RepAcc`): resources `F` the acceptance does not use are kept, the
caller's continuation `Post'` made from the acceptance's and `F`. -/
theorem repAcc_frame (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV)
    (P : IProp GF) (Post Post' : NodeV → IProp GF) (F : IProp GF) (h : RepAcc ac γr i ev f P Post)
    (hw : ∀ v, iprop(Post v ∗ F) ⊢ Post' v) : RepAcc ac γr i ev f iprop(P ∗ F) Post' := by
  intro v
  iintro ⟨%hann, Hrole, #Hvt, HP, HF⟩
  imod h v $$ [Hrole HP] with ⟨%toks, %nt, %A, %c, %σ1, %hacc, #Hts, Hcin, #Hlb, HPost⟩
  · iframe Hrole Hvt HP; ipureintro; exact hann
  imodintro
  iexists toks, nt, A, c, σ1
  iframe Hts Hcin Hlb
  isplitr
  · ipureintro; exact hacc
  iintro Hnt Hout
  iapply hw v
  iframe HF
  iapply HPost $$ Hnt Hout

/-! ## Raft's state at a write's window, against the image (helper rw)

A write's window (`winRes`, `stWin`'s vote-candidate write) holds a quarter of raft's views of its state `s`
and of its stable store `D` (`srvVPq`, `stVq`), whose halves raft's crash state keeps (`durBody`), with the
couplings `voteMatches D s`, `termDurOk D s tp` and raft's quarter of its image at `D`'s stored values
(`imgDur`). The deployment keeps the generation's crash token (`srvCrashTok`, from `raft_arm`: nothing
crashes), so it opens raft's crash state itself (the other disjunct is the token's) and reads them: no export
from raft is needed for the window's state. -/

/-- The namespace of the deployment's invariant holding raft's crash token (one per server). -/
def antCrN : Namespace := nroot .@ "hraftantcr"

/-- The parts of raft's crash state a window's peek reads, and the rest back. -/
theorem durBody_peek [sem : go.Semantics] (γ : GNames) (rc : RCtx GF) (i : SID) (X : SrvDur) :
    durBody γ rc i X ⊢ (srvOwn γ i X.s ∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗
      ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged) ∗ imgDur γ i X.D ∗
      ⌜voteMatches X.D X.s ∧ termDurOk X.D X.s X.tp⌝) ∗
      (srvOwn γ i X.s -∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) -∗
        ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged) -∗ imgDur γ i X.D -∗ durBody γ rc i X) := by
  unfold durBody
  iintro ⟨Ho, H2, H3, H4, H5, Hsv, Hst, H8, H9, H10, H11, H12, #H13, H14, H15, H16, H17, H18, H19, H20, H21,
    H22, H23, Him⟩
  ihave %Hp := H13
  isplitl [Ho Hsv Hst Him]
  · iframe Ho Hsv Hst Him
    ipureintro; exact ⟨Hp.2.2.1, Hp.2.2.2.1⟩
  iintro Ho Hsv Hst Him
  iframe
  iexact H13

instance srvCrashTok_timeless (rc : RCtx GF) : Timeless (srvCrashTok (GF := GF) rc) := by
  unfold srvCrashTok; infer_instance

/-- **Raft's crash state against the image** (helper rw; helper sl: generic in what is compared): with raft's
crash token in the deployment's invariant, the client's quarter of the image `m`, and a resource `R` whose
agreement with the crash state's halves of raft's views (`hR`: e.g. a write window's quarters of its state and
stable store) says `Φ X` of the current crash state `X`: the image's log and vote term are `X.s`'s, its stored
term and candidate `X.D`'s, and `X.D` is coupled to `X.s` (`termDurOk`, `voteMatches`), with `X.s`'s bounds. -/
theorem ant_durPeek [sem : go.Semantics] (γ : GNames) (rc : RCtx GF) (i : SID) (E : CoPset) (hE1 : ↑antCrN ⊆ E)
    (hE2 : ↑durN ⊆ E \ ↑antCrN) (hE3 : ↑gprotN ⊆ (E \ ↑antCrN) \ ↑durN) (R : IProp GF) (Φ : SrvDur → Prop)
    (hR : ∀ X : SrvDur, R ∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗
      ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged) ⊢ ⌜Φ X⌝ ∗ R ∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗
      ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged)) (m : Img) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ gprot.Inv γ ∗ R ∗ imgQ γ i m ⊢
    |={E}=> R ∗ imgQ γ i m ∗ ∃ X : SrvDur,
      ⌜Φ X ∧ m.log = X.s.log ∧ m.vterm = X.s.vterm ∧ m.ub = curTermD X.D ∧ m.sc = candD X.D ∧
        termDurOk X.D X.s X.tp ∧ voteMatches X.D X.s ∧ X.s.term < 2 ^ 62 ∧ X.s.log.length < 2 ^ 62 ∧
        X.s.vterm ≤ X.s.term⌝ := by
  iintro ⟨#Hc, #Hd, #Hg, HR, Hq⟩
  imod inv_acc_timeless hE1 $$ Hc with ⟨Htok, Hccl⟩
  unfold srvDurInvRaw
  imod inv_acc hE2 $$ Hd with ⟨HB, Hdcl⟩
  icases later_or.1 $$ HB with (HX | HC)
  rotate_left
  · icases HC with ⟨-, >Htok2⟩
    unfold srvCrashTok
    icombine Htok Htok2 gives %h
    exact absurd h.1 (Qp_one_add_not_le _)
  imod later_exists_except0 $$ HX with ⟨%X, HX⟩
  ihave HX := later_mono (durBody_peek γ rc i X) $$ HX
  icases HX with ⟨⟨>Ho, >Hsv, >Hst, >Him, >%hX⟩, Hk⟩
  ihave ⟨%hΦ, HR, Hsv, Hst⟩ := hR X $$ [HR Hsv Hst]
  · iframe HR Hsv Hst
  iunfold imgDur at Him
  icases Him with ⟨%m', Hq', %hm'⟩
  ihave %hmm := (show imgQ (GF := GF) γ i m' ∗ imgQ γ i m ⊢ ⌜m' = m⌝ by
    unfold imgQ; iintro ⟨H1, H2⟩; iapply ghostVar_agree $$ H1 H2) $$ [Hq' Hq]
  · iframe Hq' Hq
  subst hmm
  imod gprot.imgQ_peek γ _ hE3 i X.s m' $$ [Hg Ho Hq'] with ⟨Ho, Hq', %hpk⟩
  · iframe Hg Ho Hq'
  -- (helper rp) the state's term and log length are below `2^62` (receipts, `srvOwn_facts`)
  imod gprot.srvOwn_facts γ _ hE3 i X.s $$ [Hg Ho] with ⟨Ho, -, %hf⟩
  · iframe Hg Ho
  imod Hdcl $$ [Ho Hsv Hst Hq' Hk] with -
  · inext
    ileft
    iexists X
    iapply Hk $$ Ho Hsv Hst
    iunfold imgDur
    iexists m'
    iframe Hq'
    ipureintro; exact hm'
  imod Hccl $$ Htok with -
  imodintro
  iframe HR Hq
  iexists X
  ipureintro
  exact ⟨hΦ, hpk.1, hpk.2.1, hm'.1, hm'.2, hX.2, hX.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.1⟩

/-- **Raft's crash state against the tracer's view** (helper rw; helper sl: generic in what is compared, as
`ant_durPeek`): with raft's crash token in the deployment's invariant, the tracer's half of its view `v` (idle: the
invariant's view is `v`, whose stores' contents the image holds, `ImgD`) and a resource `R` that says `Φ X` of the
crash state `X` (e.g. a window's quarters: `X.s` the window's state, `X.D` its stable store): `v`'s log and vote
term are `X.s`'s, its stored term and candidate `X.D`'s, and `X.D` is coupled to `X.s` (`termDurOk`, `voteMatches`;
with no term step pending, `v`'s term is `X.s`'s, `termDurOk_none`). -/
theorem ant_winView [sem : go.Semantics] (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (hE1 : ↑antCrN ⊆ E \ ↑antN) (hE2 : ↑durN ⊆ (E \ ↑antN) \ ↑antCrN)
    (hE3 : ↑gprotN ⊆ ((E \ ↑antN) \ ↑antCrN) \ ↑durN) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (rc : RCtx GF) (v : NodeV) (R : IProp GF) (Φ : SrvDur → Prop)
    (hR : ∀ X : SrvDur, R ∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗
      ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged) ⊢ ⌜Φ X⌝ ∗ R ∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗
      ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged)) :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗ R ⊢
    |={E}=> viewH ac.γ i v ∗ R ∗ ∃ X : SrvDur,
      ⌜Φ X ∧ v.dur.log = X.s.log ∧ v.dur.vterm = X.s.vterm ∧ v.dur.term = curTermD X.D ∧ v.dur.vcand = candD X.D ∧
        termDurOk X.D X.s X.tp ∧ voteMatches X.D X.s ∧ X.s.term < 2 ^ 62 ∧ X.s.log.length < 2 ^ 62 ∧
        X.s.vterm ≤ X.s.term⌝ := by
  iintro ⟨#Hinv, #Hc, #Hd, #Hg, Hv, HR⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, HM, %hM, Harm⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  ihave ⟨Hq, Hqcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ HM
  -- the tracer's view is the invariant's
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, Hep, %hn, Hcs⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  imod ant_durPeek ac.γg rc i (E \ ↑antN) hE1 hE2 hE3 R Φ hR (M i) $$ [Hc Hd Hg HR Hq]
    with ⟨HR, Hq, %Y, %hpk⟩
  · iframe Hc Hd Hg HR Hq
  ihave HM := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M j)) %(fun _ _ => rfl) Hq
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hep Hcs]
  · unfold nodeAt nodeInv viewH
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hep Hcs
    ipureintro; exact hn
  ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hp.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) rfl
  ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Harm Hnodes] with -
  · iexists X
    iapply (antAt_lk ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    isplitr; · ipureintro; exact hp
    unfold lkC
    iexists M
    iframe HM Harm
    ipureintro; exact hM
  imodintro
  iframe Hv HR
  iexists Y
  ipureintro
  have hd := (hM i hi).2
  unfold ImgD durs at hd
  rw [hvv] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hpk
  exact ⟨p0, d1.symm.trans p1, d3.symm.trans p2, d2.symm.trans p3, d4.symm.trans p4, p5, p6, p7, p8, p9⟩

/-! ## A write's report: `antV_writeV` (`TracerStores.lean`, helper sl) -/

/-! ## The role reports -/

theorem evRoleV_eq (role : Str) : evRoleV role = evRole role := rfl

/-! ## The role protocol (helper rp; helper lcd: the mirror, the pending observation, the synced flag)

The role reported (`lastRole`, the ghost variable `γr i`) is split three ways: the report state's half
(`antRV`'s `roleG`), `roleMu`'s quarter (`antRoleR`) and a quarter in the deployment's **role invariant**
(`roleSI`). A write's wrapper, holding its window's quarter of raft's role (`roleW rc st`), syncs the role
before its report (`beforeWrite` → `syncRole`); its sync, having read raft's role with the `state` cell's
half lent (`Raft.State()`'s third form: the role read is the window's), **deposits** the window's quarter in
the invariant once the role reported is `st`'s (`roleSI_deposit`), and its report withdraws it
(`roleSI_withdraw`): while a quarter is deposited, the role reported is the deposit's. Raft changes its role only
with its whole role ghost, so a deposit also pins raft's role.

(helper lcd) The invariant also holds the other halves of the hooks' ghosts (`antElect`): raft's **role mirror**
`m` (the `state` cell's value: the cell's invariant holds the hook's half), the **pending observation** `p` (`none`:
settled, the hook `ready`; `some (st0, st, k)`: the change from `st0` to `st` awaiting its observers, the hook
`due`, `k = 1` when an observer must run) and the **synced flag** `sy` (`0` until the first sync's read, which
brings raft's observer registration `obsRegW`; the hook `ran`, a lower bound `1`, says it is set). Once synced,
the role reported is the mirror's, or, while a change awaits its observer (`k = 1`), the role it changed from
(`REq`). The sync record `(opn, pin, pk)` (halves: `roleMu`'s, always at `pk = none` when `roleMu` is free, and the
invariant's) marks a sync between its read and its report (`pk = some (st, f)`: the role read `st`, `f` when the
pending change to `st` awaited its observer, which the sync's holding of `roleMu` then freezes; `PWin`). -/

/-- (helper lcd) **The per-server role names** (`γd`): the deposits, raft's role mirror, the pending observation and
the synced flag. -/
abbrev RoleD := GName × GName × GName × GName
def packD (a b c d : GName) : RoleD := (a, b, c, d)
def depN (γd : RoleD) : GName := γd.1
def mirN (γd : RoleD) : GName := γd.2.1
def pndN (γd : RoleD) : GName := γd.2.2.1
def synN (γd : RoleD) : GName := γd.2.2.2

theorem packD_dep (a b c d : GName) : depN (packD a b c d) = a := rfl
theorem packD_mir (a b c d : GName) : mirN (packD a b c d) = b := rfl
theorem packD_pnd (a b c d : GName) : pndN (packD a b c d) = c := rfl
theorem packD_syn (a b c d : GName) : synN (packD a b c d) = d := rfl

/-- The sync record: deposits open, the role they pin, a sync between its read and its report (helper af: with the
pending observation's term at its read, `q`), and (helper af) the term of the last leader report `lt`. -/
abbrev SyncRec := Bool × w32 × Option (w32 × Bool × Nat) × Nat
/-- A pending observation: the change `st0 → st`, `k = 1` if an observer must run. -/
abbrev PendObs := Option (w32 × w32 × Nat)
/-- (helper af) A pending observation with the term of its change (the hook `due`'s index). -/
abbrev PendV := PendObs × Nat

/-- (helper af) The sync's part of a sync record, without its term. -/
def pkB : Option (w32 × Bool × Nat) → Option (w32 × Bool)
  | none => none
  | some (st, f, _) => some (st, f)

/-- A quarter of node `i`'s role reported (`roleMu`'s, and the role invariant's). -/
def roleQ (γr : SID → GName) (i : SID) (role : Str) : IProp GF := ghostVar (γr i) (1 : Qp).half.half role

/-- The namespace of the deployment's role invariants. -/
def roleRN : Namespace := nroot .@ "hraftantrole"

/-- (helper lcd) **The synced flag is set** (persistent; the hook `ran`). -/
def synW (γd : RoleD) : IProp GF := monoNatLbOwn (synN γd) 1

instance synW_persistent γd : Persistent (synW (GF := GF) γd) := by unfold synW; infer_instance
instance synW_timeless γd : Timeless (synW (GF := GF) γd) := by unfold synW; infer_instance

/-- (helper lcd) **The role reported against the mirror** `m` and the pending observation `p`: the mirror's, or
the changed-from role while an observer must run. -/
def REq (r : Str) (m : w32) (p : PendObs) : Prop :=
  (p = none → r = roleNameV (uint.nat m)) ∧
  ∀ st0 st k, p = some (st0, st, k) → r = roleNameV (uint.nat st) ∨ (k = 1 ∧ r = roleNameV (uint.nat st0))

/-- (helper lcd) **A sync between its read of `st` and its report**: frozen (`f`: the change to `st` awaits its
observer, which cannot run), or the mirror at `st` and nothing pending away from it (helper af: nor awaiting an
observer), or one change from `st` awaiting its observer. -/
def PWin (st : w32) (f : Bool) (m : w32) (p : PendObs) : Prop :=
  (f = true → m = st ∧ ∃ x, p = some (x, st, 1)) ∧
  (f = false → (m = st ∧ (p = none ∨ ∃ x k, k ≠ 1 ∧ p = some (x, st, k))) ∨ (st ≠ m ∧ p = some (st, m, 1)))

/-- (helper lcd) **The role invariant's pure part**: a pending change is to the mirror, a leader's from a
candidate, and awaits an observer only once synced; a sync in its window has synced; synced and no sync in its
window, `REq`; a sync in its window, `PWin`. -/
def RInv (r : Str) (m : w32) (p : PendObs) (sy : Nat) (pk : Option (w32 × Bool)) : Prop :=
  (∀ st0 st k, p = some (st0, st, k) → m = st ∧ (st = stLeader → st0 = stCandidate) ∧ (sy = 0 → k ≠ 1)) ∧
  (pk ≠ none → 1 ≤ sy) ∧ (1 ≤ sy → (pk = none ∨ 2 ≤ sy) → REq r m p) ∧ (∀ st f, pk = some (st, f) → PWin st f m p)

/-- (helper af) **The leader report's freshness**: a change to `Leader` awaiting its observer, the role reported
`leader` and no unfrozen sync in its window: the last leader report was made at a term at least the change's. -/
def LdFresh (r : Str) (p : PendObs) (pk : Option (w32 × Bool × Nat)) (pt lt : Nat) : Prop :=
  (∃ x, p = some (x, stLeader, 1)) → r = leader → (∀ st q, pk ≠ some (st, false, q)) → pt ≤ lt

theorem roleNameV_stCandidate' : roleNameV (uint.nat stCandidate) = candidate := by
  have : uint.nat stCandidate = 1 := by unfold stCandidate; word
  rw [this]; rfl

/-- (#68 H2b, helper hu: §12.6.2) **The epoch part's relations**: the live epoch `c`, the closed counter `cl`, the
records `R`, the seen counter `sn`, against the role reported `r`, the mirror `m` and a sync in its window `pk`: records
are at most `cl`, below it once closed; a live epoch is `cl`'s, with its record, the mirror at `Candidate`, and, once a
sync reported `candidate` within it (`sn = e + 1`), the role reported `candidate` and a sync in its window read
`Candidate`. -/
def PvRel (c : Option (Nat × Nat × Nat × Nat)) (cl : Nat) (R : GMap Nat (Nat × Nat × Nat)) (sn : Nat) (r : Str)
    (m : w32) (pk : Option (w32 × Bool × Nat)) : Prop :=
  (∀ k x, R.lookup k = some x → k ≤ cl) ∧
  (c = none → (∀ k x, R.lookup k = some x → k < cl) ∧ sn ≤ cl) ∧
  (∀ e T li lt, c = some (e, T, li, lt) → e = cl ∧ R.lookup e = some (T, li, lt) ∧ m = stCandidate ∧ sn ≤ e + 1 ∧
    (sn = e + 1 → r = candidate ∧ ∀ st f q, pk = some (st, f, q) → st = stCandidate))

/-- (#68 H2b, helper hx: §12.8.d XR) **The TimeoutNow token's relation** in the role invariant: while the token `x` is
`true` (a TimeoutNow answered, raft a settled candidate then, X3), the mirror is `Candidate` and a sync in its window
read `Candidate`. -/
def XRel (x : Bool) (m : w32) (pk : Option (w32 × Bool × Nat)) : Prop :=
  x = true → m = stCandidate ∧ ∀ st f q, pk = some (st, f, q) → st = stCandidate

theorem xRel_false (m : w32) (pk : Option (w32 × Bool × Nat)) : XRel false m pk := fun h => nomatch h

/-- A sync's read of the mirror opens its window. -/
theorem xRel_peek {x m f q} (h : XRel x m none) : XRel x m (some (m, f, q)) := fun hx => by
  obtain ⟨hm, -⟩ := h hx
  refine ⟨hm, fun st f' q' hp => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  rw [← hp.1]; exact hm

/-- A window closed. -/
theorem xRel_pkNone {x m pk} (h : XRel x m pk) : XRel x m none := fun hx =>
  ⟨(h hx).1, fun _ _ _ hp => nomatch hp⟩

/-- The mirror moved to `Candidate`, the windows unchanged. -/
theorem xRel_cand {x m pk} (h : XRel x m pk) : XRel x stCandidate pk := fun hx => ⟨rfl, (h hx).2⟩

/-- (helper hu) **The role invariant's epoch part** (`roleSI`'s): its quarter of the live epoch, the closed counter's,
the records' and the seen counter's authorities, `PvRel`; (#68 H2b, helper hx: §12.8.d) its half of the TimeoutNow token
`x` (raft's the other, `xfStA`), `XRel`. -/
def pvPart (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) : IProp GF :=
  iprop(∃ (c : Option (Nat × Nat × Nat × Nat)) (cl : Nat) (R : GMap Nat (Nat × Nat × Nat)) (sn : Nat) (x : Bool),
    ghostVar (γ.pv i) (1 : Qp).half.half c ∗ monoNatAuthOwn (γ.pcl i) 1 cl ∗ ghostMapAuth (γ.prd i) 1 R ∗
    monoNatAuthOwn (γ.psn i) 1 sn ∗ ghostVar (γ.xf i) (1 : Qp).half x ∗ ⌜PvRel c cl R sn r m pk ∧ XRel x m pk⌝)

instance pvPart_timeless γ i r m pk : Timeless (pvPart (GF := GF) γ i r m pk) := by unfold pvPart; infer_instance

theorem pvPart_mono (γ : AntNames) (i : SID) (r r' : Str) (m m' : w32) (pk pk' : Option (w32 × Bool × Nat))
    (h : ∀ c cl R sn, PvRel c cl R sn r m pk → PvRel c cl R sn r' m' pk')
    (hx : ∀ x, XRel x m pk → XRel x m' pk') :
    pvPart (GF := GF) γ i r m pk ⊢ pvPart γ i r' m' pk' := by
  unfold pvPart
  iintro ⟨%c, %cl, %R, %sn, %x, H1, H2, H3, H4, H5, %hr⟩
  iexists c, cl, R, sn, x
  iframe
  ipureintro; exact ⟨h c cl R sn hr.1, hx x hr.2⟩

/-- (helper hu) **The epoch part at the draw**: no epoch, none closed, no record, none seen; (helper hx) the token
`false`. -/
theorem pvPart_init (γ : AntNames) (i : SID) :
    ghostVar (GF := GF) (γ.pv i) (1 : Qp).half.half (none : Option (Nat × Nat × Nat × Nat)) ∗
      monoNatAuthOwn (γ.pcl i) 1 0 ∗ ghostMapAuth (γ.prd i) 1 (∅ : GMap Nat (Nat × Nat × Nat)) ∗
      monoNatAuthOwn (γ.psn i) 1 0 ∗ ghostVar (γ.xf i) (1 : Qp).half false ⊢ pvPart γ i follower stFollower none := by
  unfold pvPart
  iintro ⟨H1, H2, H3, H4, H5⟩
  iexists none, 0, ∅, 0, false
  iframe
  ipureintro
  exact ⟨⟨fun k x h => by simp at h, fun _ => ⟨fun k x h => by simp at h, Nat.le_refl _⟩, fun _ _ _ _ h => (nomatch h)⟩,
    xRel_false _ _⟩

omit hRB in
/-- (#68 H2b, helper hx: §12.8.d K3, K10) **The TimeoutNow token taken back to `false`** (raft's half lent at `b`). -/
theorem pvPart_xfOff (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) (b : Bool) :
    xfStA (GF := GF) γ i b ∗ pvPart γ i r m pk ⊢ |==> (xfStA γ i false ∗ pvPart γ i r m pk) := by
  unfold xfStA pvPart
  iintro ⟨Hb, ⟨%c, %cl, %R, %sn, %x, H1, H2, H3, H4, H5, %hr⟩⟩
  imod ghostVar_update_halves false (γ.xf i) b x $$ Hb H5 with ⟨Hb, H5⟩
  imodintro
  iframe Hb
  iexists c, cl, R, sn, false
  iframe
  ipureintro; exact ⟨hr.1, xRel_false _ _⟩

omit hRB in
/-- (#68 H2b, helper hx: §12.8.d K1, row T-1) **The TimeoutNow token granted**: at a TimeoutNow's answer raft is a
settled candidate (X3: the mirror `m = Candidate`, nothing pending), so a sync in its window read `Candidate` (`PWin`
with nothing pending); the token moves to `true`. -/
theorem pvPart_xfOn (γ : AntNames) (i : SID) (r : Str) (pk : Option (w32 × Bool × Nat)) (b : Bool)
    (hpk : ∀ st f q, pk = some (st, f, q) → st = stCandidate) :
    xfStA (GF := GF) γ i b ∗ pvPart γ i r stCandidate pk ⊢ |==> (xfStA γ i true ∗ pvPart γ i r stCandidate pk) := by
  unfold xfStA pvPart
  iintro ⟨Hb, ⟨%c, %cl, %R, %sn, %x, H1, H2, H3, H4, H5, %hr⟩⟩
  imod ghostVar_update_halves true (γ.xf i) b x $$ Hb H5 with ⟨Hb, H5⟩
  imodintro
  iframe Hb
  iexists c, cl, R, sn, true
  iframe
  ipureintro; exact ⟨hr.1, fun _ => ⟨rfl, hpk⟩⟩

/-- (helper hu: §12.6.2 S1) **A sync's epoch, if any**: the record of the epoch the sync is for. -/
def pvRdO (γ : AntNames) (i : SID) : Option (Nat × Nat × Nat × Nat) → IProp GF
  | none => iprop(True)
  | some (e, T, li, lt) => pvRdA γ i e T li lt

instance pvRdO_persistent γ i oe : Persistent (pvRdO (GF := GF) γ i oe) := by
  rcases oe with _ | ⟨e, T, li, lt⟩ <;> (unfold pvRdO; infer_instance)

/-- (helper hu: S1) **What a sync's read says of its epoch**: the role read is `Candidate`, or the epoch is closed. -/
def pkOut (γ : AntNames) (i : SID) (oe : Option (Nat × Nat × Nat × Nat)) (st : w32) : IProp GF :=
  match oe with
  | none => iprop(True)
  | some (e, _, _, _) => iprop(⌜st = stCandidate⌝ ∨ deadA γ i e)

instance pkOut_persistent γ i oe st : Persistent (pkOut (GF := GF) γ i oe st) := by
  rcases oe with _ | ⟨e, T, li, lt⟩ <;> (unfold pkOut; infer_instance)

/-- (helper hu: S1) The epoch at a sync's read of the mirror `m`: live, the mirror is `Candidate`; closed, the record's
epoch is below the closed counter. -/
theorem pvPart_peekOut (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat))
    (oe : Option (Nat × Nat × Nat × Nat)) :
    pvPart (GF := GF) γ i r m pk ∗ pvRdO γ i oe ⊢ pvPart γ i r m pk ∗ pkOut γ i oe m := by
  rcases oe with _ | ⟨e, T, li, lt⟩
  · iintro ⟨H, -⟩; iframe H; dsimp only [pkOut]; itrivial
  dsimp only [pvRdO, pkOut]
  unfold pvPart pvRdA deadA
  iintro ⟨⟨%c, %cl, %R, %sn, %x, Hc, Hcl, HR, Hsn, Hx, %hr⟩, #Hrd⟩
  obtain ⟨hr, hxr⟩ := hr
  ihave %hl := ghost_map_lookup $$ HR Hrd
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hcl
  isplitl [Hc Hcl HR Hsn Hx]
  · iexists c, cl, R, sn, x; iframe; ipureintro; exact ⟨hr, hxr⟩
  rcases c with _ | ⟨e', T', li', lt'⟩
  · have := (hr.2.1 rfl).1 e _ hl
    iright; iapply monoNatLbOwn_le (e + 1) (by omega) $$ Hlb
  · ileft; ipureintro; exact (hr.2.2 e' T' li' lt' rfl).2.2.1

/-- A sync's read of the mirror `m` opens its window. -/
theorem pvRel_peek {c cl R sn r m f q} (h : PvRel c cl R sn r m none) : PvRel c cl R sn r m (some (m, f, q)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun e T li lt hc => ?_⟩
  obtain ⟨a, b, hm, d, e'⟩ := h3 e T li lt hc
  refine ⟨a, b, hm, d, fun hs => ⟨(e' hs).1, fun st f' q' hp => ?_⟩⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  rw [← hp.1]; exact hm

/-- A sync's report of its read `st` closes its window. -/
theorem pvRel_setSync {c cl R sn r m st f q} (h : PvRel c cl R sn r m (some (st, f, q))) :
    PvRel c cl R sn (roleNameV (uint.nat st)) m none := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun e T li lt hc => ?_⟩
  obtain ⟨a, b, hm, d, e'⟩ := h3 e T li lt hc
  refine ⟨a, b, hm, d, fun hs => ⟨?_, fun _ _ _ hp => (nomatch hp)⟩⟩
  rw [(e' hs).2 st f q rfl]; exact roleNameV_stCandidate'

/-- A window closed without a report. -/
theorem pvRel_pkNone {c cl R sn r m pk} (h : PvRel c cl R sn r m pk) : PvRel c cl R sn r m none := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun e T li lt hc => ?_⟩
  obtain ⟨a, b, hm, d, e'⟩ := h3 e T li lt hc
  exact ⟨a, b, hm, d, fun hs => ⟨(e' hs).1, fun _ _ _ hp => (nomatch hp)⟩⟩

/-- An observer reports the mirror's role. -/
theorem pvRel_setR {c cl R sn r m pk} (st : w32) (hm : m = st) (h : PvRel c cl R sn r m pk) :
    PvRel c cl R sn (roleNameV (uint.nat st)) m pk := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun e T li lt hc => ?_⟩
  obtain ⟨a, b, hm', d, e'⟩ := h3 e T li lt hc
  refine ⟨a, b, hm', d, fun hs => ⟨?_, (e' hs).2⟩⟩
  rw [← hm, hm']; exact roleNameV_stCandidate'

/-- The closed counter after closing `c`. -/
def closeCl (c : Option (Nat × Nat × Nat × Nat)) (cl : Nat) : Nat :=
  match c with
  | some _ => cl + 1
  | none => cl

theorem closeCl_le (c : Option (Nat × Nat × Nat × Nat)) (cl : Nat) : cl ≤ closeCl c cl := by
  cases c <;> simp [closeCl]

/-- Closing the live epoch (any mirror `m'`). -/
theorem pvRel_close {c cl R sn r m pk} (m' : w32) (h : PvRel c cl R sn r m pk) :
    PvRel none (closeCl c cl) R sn r m' pk := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k x hk => ?_, fun _ => ⟨fun k x hk => ?_, ?_⟩, fun _ _ _ _ hc => (nomatch hc)⟩
  · have := h1 k x hk; have := closeCl_le c cl; omega
  · rcases c with _ | ⟨e, T, li, lt⟩
    · exact (h2 rfl).1 k x hk
    · have := h1 k x hk; simp [closeCl]; omega
  · rcases c with _ | ⟨e, T, li, lt⟩
    · exact (h2 rfl).2
    · obtain ⟨a, -, -, d, -⟩ := h3 e T li lt rfl; simp [closeCl]; omega

/-- Opening the epoch `cl` (closed: no live one) for the request `(T, li, lt)`, the mirror at `Candidate`. -/
theorem pvRel_open {cl R sn r pk} (T li lt : Nat) (h : PvRel none cl R sn r stCandidate pk) :
    PvRel (some (cl, T, li, lt)) cl (R.insert cl (T, li, lt)) sn r stCandidate pk ∧ R.lookup cl = none := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨hlt, hsn⟩ := h2 rfl
  have hfr : R.lookup cl = none := by
    cases hk : R.lookup cl with
    | none => rfl
    | some x => exact absurd (hlt cl x hk) (Nat.lt_irrefl _)
  refine ⟨⟨fun k x hk => ?_, fun hc => (nomatch hc), fun e T' li' lt' hc => ?_⟩, hfr⟩
  · by_cases hkc : cl = k
    · omega
    · rw [GMap.lookup_insert_ne R _ hkc] at hk; exact Nat.le_of_lt (hlt k x hk)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    refine ⟨rfl, GMap.lookup_insert _ _ _, rfl, by omega, fun hs => by omega⟩

/-- A sync reported `candidate` within the live epoch `e` (no sync in its window). -/
theorem pvRel_seen {e T li lt cl R sn r m} (h : PvRel (some (e, T, li, lt)) cl R sn r m none) (hr : r = candidate) :
    PvRel (some (e, T, li, lt)) cl R (e + 1) r m none ∧ sn ≤ e + 1 := by
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨a, b, c, d, -⟩ := h3 e T li lt rfl
  exact ⟨⟨h1, fun hc => (nomatch hc), fun e' T' li' lt' hc => by
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    exact ⟨a, b, c, Nat.le_refl _, fun _ => ⟨hr, fun _ _ _ hp => (nomatch hp)⟩⟩⟩, d⟩

/-- **The role invariant of node `i`** (helper rp; helper lcd): its quarter of the role reported `r`; its half of
the sync record `(opn, pin, pk, lt)` (the other is `roleMu`'s); the deposits `M` (deposit `j` of raft's role quarter at
a role `s`, as a number), all at `pin`, open, below the next key `kc`, with the role reported `pin`'s, made once
synced; its halves of the mirror `m` and the pending observation `p` (helper af: with its term `pt`); the synced flag
`sy`, with raft's observer registration once set; `RInv`. (Helper af) A pending change to `Leader` has its term
reached (`termLb`); a frozen sync's read recorded that term; `LdFresh`. -/
def roleSI (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ (r : Str) (opn : Bool) (pin : w32) (pk : Option (w32 × Bool × Nat)) (lt kc : Nat) (M : GMap Nat Nat)
      (m : w32) (p : PendObs) (pt sy : Nat),
    roleQ γr i r ∗ ghostVar γo (1 : Qp).half ((opn, pin, pk, lt) : SyncRec) ∗ ghostMapAuth (depN γd) 1 M ∗
    ([∗map] _j ↦ s ∈ M, ∃ st : w32, roleW rc st ∗ ⌜uint.nat st = s⌝) ∗
    ghostVar (mirN γd) (1 : Qp).half m ∗ ghostVar (pndN γd) (1 : Qp).half ((p, pt) : PendV) ∗
    monoNatAuthOwn (synN γd) 1 sy ∗ (⌜sy = 0⌝ ∨ obsRegW rc) ∗
    (⌜∀ x k, p ≠ some (x, stLeader, k)⌝ ∨ gprot.termLb γg i pt) ∗ pvPart γ i r m pk ∗
    ⌜(∀ j s, M.lookup j = some s → j < kc ∧ opn = true ∧ s = uint.nat pin ∧ r = roleNameV (uint.nat pin) ∧ 1 ≤ sy) ∧
      RInv r m p sy (pkB pk) ∧ (∀ st q, pk = some (st, true, q) → q = pt) ∧ LdFresh r p pk pt lt⌝)

instance roleSI_timeless γ γg γr γo γd rc i : Timeless (roleSI (GF := GF) γ γg γr γo γd rc i) := by
  unfold roleSI roleQ roleW obsRegW gprot.termLb; infer_instance

/-- (helper tn) **Node `i` was reported leader** (of some term): its `Tok.leader`, minted by the report. -/
def ldTok (γ : AntNames) (i : SID) : IProp GF := iprop(∃ T : Nat, tokF γ (.leader (nameOf i) (T : Int)))

instance ldTok_persistent γ i : Persistent (ldTok (GF := GF) γ i) := by unfold ldTok tokF; infer_instance

/-- (helper af) **Node `i` was reported leader of `T`**, which its term reached. -/
def ldAt (γ : AntNames) (γg : GNames) (i : SID) (T : Nat) : IProp GF :=
  iprop(tokF γ (.leader (nameOf i) (T : Int)) ∗ gprot.termLb γg i T)

instance ldAt_persistent γ γg i T : Persistent (ldAt (GF := GF) γ γg i T) := by
  unfold ldAt tokF gprot.termLb; infer_instance

/-- (helper af) **Node `i` was reported leader at a term at least `T`**, which its term reached. -/
def ldRec (γ : AntNames) (γg : GNames) (i : SID) (T : Nat) : IProp GF :=
  iprop(∃ T' : Nat, ldAt γ γg i T' ∗ ⌜T ≤ T'⌝)

instance ldRec_persistent γ γg i T : Persistent (ldRec (GF := GF) γ γg i T) := by
  unfold ldRec; infer_instance

/-- **`roleMu`'s ghost content** (`TracerCtx.roleR`): its quarter of the role reported and its half of the
sync record, no sync in its window; (helper tn) the role reported `leader`, its token; (helper af) of the last leader
report's term `lt`, which the term reached. -/
def antRoleR (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (i : SID) : GoString → IProp GF :=
  fun role => iprop(roleQ γr i role ∗
    (∃ (opn : Bool) (pin : w32) (lt : Nat), ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      (⌜role ≠ leader⌝ ∨ ldAt γ γg i lt)))

/-- **A deposit** of raft's role quarter at `st` (the depositor's token). -/
def depTok (γd : RoleD) (st : w32) : IProp GF := iprop(∃ j : Nat, j ↪[depN γd] (uint.nat st))

/-! ### The hooks -/

/-- (helper lcd) **The deployment's role mirror** (hook `role`): raft's state is a follower, candidate or leader,
and the invariant's mirror (half). -/
def antRoleS (γd : RoleD) (st : w32) : IProp GF := iprop(⌜uint.nat st ≤ 2⌝ ∗ ghostVar (mirN γd) (1 : Qp).half st)
/-- (helper lcd) **No observation pending** (hook `ready`). -/
def antReadyS (γd : RoleD) : IProp GF := iprop(∃ T : Nat, ghostVar (pndN γd) (1 : Qp).half ((none, T) : PendV))
/-- (helper lcd) **The observation of a change to `st`** (hook `due`); (helper tn) settled at `Leader`, with the
leader report's token; (helper af) at the change's term `T` or later, which the term reached. -/
def antDueS (γ : AntNames) (γg : GNames) (i : SID) (γd : RoleD) (st : w32) (k T : Nat) : IProp GF :=
  iprop(∃ st0 : w32, ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗
    (⌜st ≠ stLeader ∨ k = 1⌝ ∨ ldRec γ γg i T))

/-- (helper lcd) **The deployment's election hooks** over the per-server packed names `γd`; (helper tn) `led`, the
leader report's token. -/
def antElect (γ : AntNames) (γg : GNames) (γd : SID → RoleD) : ElectHooks GF where
  role := fun i st => antRoleS (γd i) st
  ready := fun i => antReadyS (γd i)
  due := fun i st k T => antDueS γ γg i (γd i) st k T
  ran := fun i _ => synW (γd i)
  ran_pers := fun _ _ => by infer_instance
  ran_tl := fun _ _ => by infer_instance
  led := fun i T => tokF γ (.leader (nameOf i) (T : Int))
  led_pers := fun _ _ => by unfold tokF; infer_instance
  tnSt := fun i b => xfStA γ i b
  pvSt := fun i o => pvStA γ i o
  pvRd := fun i e T li lt => pvRdA γ i e T li lt
  pvRd_pers := fun _ _ _ _ _ => by unfold pvRdA; infer_instance

/-- (helper lcd) The election hooks of raft's context `rc` at server `i` are the deployment's, at `i`'s names. -/
structure ElAt (rc : RCtx GF) (i : SID) (γ : AntNames) (γg : GNames) (γd : RoleD) : Prop where
  role : ∀ st, rc.hk.elect.role i st = antRoleS γd st
  ready : rc.hk.elect.ready i = antReadyS γd
  due : ∀ st k T, rc.hk.elect.due i st k T = antDueS γ γg i γd st k T
  ran : ∀ T, rc.hk.elect.ran i T = synW γd
  led : ∀ T : Nat, rc.hk.elect.led i T = tokF γ (.leader (nameOf i) (T : Int))
  /-- (#68 H2b, helper hk: X1; helper hx: §12.8.d) the TimeoutNow token: raft's half of the node's `xf`. -/
  tn : ∀ b : Bool, rc.hk.elect.tnSt i b = xfStA γ i b
  /-- (#68 H2b, helper hr: P5; helper hu: §12.6.2) the pre-election epochs: raft's half of the live epoch, the records. -/
  pv : ∀ o : Option (Nat × Nat × Nat × Nat), rc.hk.elect.pvSt i o = pvStA γ i o
  rd : ∀ e T li lt : Nat, rc.hk.elect.pvRd i e T li lt = pvRdA γ i e T li lt

theorem elAt_of (rc : RCtx GF) (i : SID) (γ : AntNames) (γg : GNames) (γd : SID → RoleD)
    (h : rc.hk.elect = antElect γ γg γd) : ElAt rc i γ γg (γd i) :=
  ⟨fun st => by rw [h]; rfl, by rw [h]; rfl, fun st k T => by rw [h]; rfl, fun T => by rw [h]; rfl,
    fun T => by rw [h]; rfl, fun b => by rw [h]; rfl, fun o => by rw [h]; rfl, fun e T li lt => by rw [h]; rfl⟩

/-! ### The invariant's pure steps -/

/-- `f` of a sync's read of `st`: the change to `st` awaits its observer. -/
def pendK1 (st : w32) : PendObs → Bool
  | some (_, s', k) => decide (s' = st ∧ k = 1)
  | none => false

theorem pendK1_true {st : w32} {p : PendObs} : pendK1 st p = true → ∃ x, p = some (x, st, 1) := by
  rcases p with _ | ⟨x, s', k⟩
  · simp [pendK1]
  · intro h
    simp only [pendK1, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨x, rfl⟩

theorem pendK1_false {st x : w32} {p : PendObs} (h : pendK1 st p = false) : p ≠ some (x, st, 1) := by
  intro e; subst e; simp [pendK1] at h

theorem roleNameV_stLeader : roleNameV (uint.nat stLeader) = leader := by
  have : uint.nat stLeader = 2 := by unfold stLeader; word
  rw [this]; rfl
theorem roleNameV_stCandidate : roleNameV (uint.nat stCandidate) = candidate := by
  have : uint.nat stCandidate = 1 := by unfold stCandidate; word
  rw [this]; rfl

theorem rinv_peek (r : Str) (st : w32) (p : PendObs) (sy : Nat) (hR : RInv r st p sy none)
    (hL : st = stLeader → 1 ≤ sy) :
    RInv r st p (max sy 1) (some (st, pendK1 st p)) ∧
      (st = stLeader → r ≠ leader → pendK1 st p = true ∧ r = candidate) := by
  obtain ⟨h1, -, h3, -⟩ := hR
  refine ⟨⟨fun st0 st' k hp => ?_, fun _ => by omega,
    fun _ h => h.elim (fun h => (nomatch h)) (fun h2 => h3 (by omega) (Or.inr (by omega))), fun s f hpk => ?_⟩, ?_⟩
  · obtain ⟨a, b, -⟩ := h1 st0 st' k hp
    exact ⟨a, b, fun h => by omega⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hpk
    obtain ⟨rfl, rfl⟩ := hpk
    refine ⟨fun hf => ⟨rfl, pendK1_true hf⟩, fun hf0 => Or.inl ⟨rfl, ?_⟩⟩
    rcases p with _ | ⟨x, s', k⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨x, k, fun hk => ?_, by rw [(h1 x s' k rfl).1]⟩
      subst hk
      have e := (h1 x s' 1 rfl).1
      subst e
      simp [pendK1] at hf0
  · intro hst hr
    subst hst
    obtain ⟨hn, hs⟩ := h3 (hL rfl) (Or.inl rfl)
    rcases p with _ | ⟨x, s', k⟩
    · exact absurd ((hn rfl).trans roleNameV_stLeader) hr
    · obtain ⟨hm, hc, -⟩ := h1 x s' k rfl
      subst hm
      rcases hs x stLeader k rfl with h | ⟨hk, h⟩
      · exact absurd (h.trans roleNameV_stLeader) hr
      · subst hk
        rw [hc rfl, roleNameV_stCandidate] at h
        exact ⟨by simp [pendK1], h⟩

theorem rinv_setSync (r : Str) (m : w32) (p : PendObs) (sy : Nat) (st : w32) (f : Bool)
    (hR : RInv r m p sy (some (st, f))) : RInv (roleNameV (uint.nat st)) m p sy none ∧ 1 ≤ sy := by
  obtain ⟨h1, h2, -, h4⟩ := hR
  have hsy : 1 ≤ sy := h2 (by simp)
  refine ⟨⟨h1, fun h => absurd rfl h, fun _ _ => ?_, fun _ _ h => (nomatch h)⟩, hsy⟩
  obtain ⟨ht, hf⟩ := h4 st f rfl
  rcases f
  · rcases hf rfl with ⟨hm, hp⟩ | ⟨hne, hp⟩
    · subst hm
      refine ⟨fun _ => rfl, fun st0 st' k e => Or.inl ?_⟩
      rw [(h1 st0 st' k e).1]
    · refine ⟨(fun e => by rw [e] at hp; try cases hp), fun st0 st' k e => ?_⟩
      rw [e] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨hm, x, hp⟩ := ht rfl
    subst hm
    refine ⟨(fun e => by rw [e] at hp; try cases hp), fun st0 st' k e => Or.inl ?_⟩
    rw [(h1 st0 st' k e).1]

theorem rinv_obs (r : Str) (m : w32) (p : PendObs) (sy : Nat) (st0 st : w32) (k : Nat)
    (hR : RInv r m p sy none) (hp : p = some (st0, st, k)) :
    RInv (roleNameV (uint.nat st)) m (some (st0, st, 2)) sy none := by
  obtain ⟨h1, -, -, -⟩ := hR
  obtain ⟨hm, hc, -⟩ := h1 st0 st k hp
  refine ⟨fun a b c e => ?_, fun h => absurd rfl h, fun _ _ => ⟨fun e => (nomatch e), fun a b c e => ?_⟩,
    fun _ _ h => (nomatch h)⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨hm, hc, fun _ => by decide⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact Or.inl rfl

theorem rinv_law (r : Str) (st0 st : w32) (sy : Nat) (pk : Option (w32 × Bool)) (hR : RInv r st0 none sy pk)
    (hlc : st = stLeader → st0 = stCandidate) :
    RInv r st (some (st0, st, if st0 = st then 2 else if 1 ≤ sy then 1 else 0)) sy pk := by
  obtain ⟨-, h2, h3, h4⟩ := hR
  refine ⟨fun a b c e => ?_, h2, fun hs hpk => ⟨fun e => (nomatch e), fun a b c e => ?_⟩, fun s f hpk => ?_⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine ⟨rfl, hlc, fun h0 => ?_⟩
    split
    · decide
    · rw [if_neg (by omega)]; decide
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hr := (h3 hs hpk).1 rfl
    by_cases he : st0 = st
    · subst he; exact Or.inl hr
    · exact Or.inr ⟨by rw [if_neg he, if_pos hs], hr⟩
  · have hsy : 1 ≤ sy := h2 (by rw [hpk]; simp)
    obtain ⟨ht, hf⟩ := h4 s f hpk
    rcases f
    · rcases hf rfl with ⟨hm, -⟩ | ⟨-, hp⟩
      · subst hm
        refine ⟨fun h => (nomatch h), fun _ => ?_⟩
        by_cases he : st0 = st
        · subst he; exact Or.inl ⟨rfl, Or.inr ⟨st0, _, by rw [if_pos rfl]; decide, rfl⟩⟩
        · exact Or.inr ⟨he, by rw [if_neg he, if_pos hsy]⟩
      · cases hp
    · obtain ⟨-, x, hp⟩ := ht rfl
      cases hp

theorem rinv_back (r : Str) (m : w32) (sy : Nat) (pk : Option (w32 × Bool)) (st0 st : w32) (k : Nat)
    (hk : k ≠ 1) (hR : RInv r m (some (st0, st, k)) sy pk) : RInv r m none sy pk := by
  obtain ⟨h1, h2, h3, h4⟩ := hR
  obtain ⟨hm, -, -⟩ := h1 st0 st k rfl
  subst hm
  refine ⟨fun a b c e => (nomatch e), h2, fun hs hpk => ⟨fun _ => ?_, fun a b c e => (nomatch e)⟩, fun s f hpk => ?_⟩
  · rcases (h3 hs hpk).2 st0 m k rfl with h | ⟨h, -⟩
    · exact h
    · exact absurd h hk
  · obtain ⟨ht, hf⟩ := h4 s f hpk
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, x, hp⟩ := ht h
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      exact absurd hp.2.2 hk
    · rcases hf h with ⟨hm, -⟩ | ⟨-, hp⟩
      · exact Or.inl ⟨hm, Or.inl rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hp
        exact absurd hp.2.2 hk

theorem rinv_obsLead (r : Str) (m : w32) (p : PendObs) (sy : Nat) (st0 : w32) (k : Nat)
    (hR : RInv r m p sy none) (hsy : 1 ≤ sy) (hp : p = some (st0, stLeader, k)) (hr : r ≠ leader) :
    r = candidate := by
  obtain ⟨h1, -, h3, -⟩ := hR
  obtain ⟨-, hc, -⟩ := h1 st0 stLeader k hp
  rcases (h3 hsy (Or.inl rfl)).2 st0 stLeader k hp with h | ⟨-, h⟩
  · exact absurd (h.trans roleNameV_stLeader) hr
  · rw [hc rfl, roleNameV_stCandidate] at h; exact h

theorem roleNameV_inj_w32 {a b : w32} (h : uint.nat a = uint.nat b) : a = b := by word

theorem stLeader_ne_stCandidate : stLeader ≠ stCandidate := by unfold stLeader stCandidate; decide

theorem roleNameV_stCandidate_ne : roleNameV (uint.nat stCandidate) ≠ leader := by
  rw [roleNameV_stCandidate]; unfold candidate leader; decide

/-- (helper af) `LdFresh` at a sync's read (from no sync in its window). -/
theorem ldfresh_peek {r : Str} {p : PendObs} {pt lt : Nat} (st : w32) (f : Bool) (q : Nat)
    (h : LdFresh r p none pt lt) : LdFresh r p (some (st, f, q)) pt lt :=
  fun hx hr _ => h hx hr (fun _ _ e => nomatch e)

/-- (helper af) `LdFresh` once a sync's window closes (the role reported moved to the role read `st`, or kept at
it): a frozen read of `Leader` reported at a term `lt'` at least the read's `q`. -/
theorem ldfresh_close {r : Str} {m : w32} {p : PendObs} {sy : Nat} {pt lt' : Nat} (st : w32) (f : Bool) (q : Nat)
    (hR : RInv r m p sy (some (st, f))) (hq : f = true → q = pt) (hl : f = true → st = stLeader → q ≤ lt') :
    LdFresh (roleNameV (uint.nat st)) p none pt lt' := by
  intro ⟨x, hx⟩ hr _
  obtain ⟨h1, -, -, h4⟩ := hR
  obtain ⟨-, hc, -⟩ := h1 x stLeader 1 hx
  obtain ⟨ht, hf⟩ := h4 st f rfl
  rcases f
  · rcases hf rfl with ⟨-, hp⟩ | ⟨-, hp⟩
    · rcases hp with hp | ⟨y, k, hk, hp⟩
      · rw [hp] at hx; cases hx
      · rw [hp] at hx
        exact absurd (Prod.mk.inj (Prod.mk.inj (Option.some.inj hx)).2).2 hk
    · rw [hp] at hx
      obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj hx)
      rw [e, hc rfl] at hr
      exact absurd hr roleNameV_stCandidate_ne
  · obtain ⟨-, y, hp⟩ := ht rfl
    rw [hp] at hx
    obtain ⟨-, h2⟩ := Prod.mk.inj (Option.some.inj hx)
    obtain ⟨e, -⟩ := Prod.mk.inj h2
    exact hq rfl ▸ hl rfl e

/-- (helper af) `LdFresh` after a role change's store (`roleLaw`'s first part): a change to `Leader` is made from a
candidate reported as such, or with a sync in its window. -/
theorem ldfresh_law {r : Str} {st0 st : w32} {sy : Nat} {pk : Option (w32 × Bool × Nat)} {lt : Nat} (k T : Nat)
    (hR : RInv r st0 none sy (pkB pk)) (hlc : st = stLeader → st0 = stCandidate) (hsy : st = stLeader → 1 ≤ sy) :
    LdFresh r (some (st0, st, k)) pk T lt := by
  intro ⟨x, hx⟩ hr hnf
  obtain ⟨-, h2⟩ := Prod.mk.inj (Option.some.inj hx)
  obtain ⟨e, -⟩ := Prod.mk.inj h2
  obtain ⟨-, -, h3, h4⟩ := hR
  rcases pk with _ | ⟨st', f, q⟩
  · have := (h3 (hsy e) (Or.inl rfl)).1 rfl
    rw [hlc e] at this
    exact absurd (this.symm.trans hr) roleNameV_stCandidate_ne
  · rcases f
    · exact absurd rfl (hnf st' q)
    · obtain ⟨-, y, hp⟩ := (h4 st' true rfl).1 rfl
      cases hp

/-- The three parts of the role reported agree, and move together. -/
theorem role3_update (γr : SID → GName) (i : SID) (a b c role : Str) (E : CoPset) :
    roleG (GF := GF) γr i a ∗ roleQ γr i b ∗ roleQ γr i c ⊢
      |={E}=> ⌜b = a ∧ c = a⌝ ∗ roleG γr i role ∗ roleQ γr i role ∗ roleQ γr i role := by
  unfold roleG roleQ
  iintro ⟨Ha, Hb, Hc⟩
  icombine Ha Hb gives %h1
  icombine Ha Hc gives %h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  subst h1 h2
  ihave Hbc := (ghostVar_split_half (γr i) (1 : Qp).half a).2 $$ [Hb Hc]
  · iframe
  imod ghostVar_update_halves role (γr i) a a $$ Ha Hbc with ⟨Ha, Hbc⟩
  ihave ⟨Hb, Hc⟩ := (ghostVar_split_half (γr i) (1 : Qp).half role).1 $$ Hbc
  imodintro
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Ha]
  · iexact Ha
  isplitl [Hb]
  · iexact Hb
  iexact Hc

theorem roleRN_stateN : (↑roleRN : CoPset) ⊆ ⊤ \ ↑github_com.hashicorp.raft.stateN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' =>
    ndot_ne_disjoint nroot (show ("hraftantrole" : String) ≠ "raft" by decide) p
      ⟨hp, nclose_subseteq github_com.hashicorp.raft.raftN "state" p h'⟩⟩

theorem roleRN_law : (↑roleRN : CoPset) ⊆ (⊤ \ ↑github_com.hashicorp.raft.stateN) \ ↑github_com.hashicorp.raft.durN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨roleRN_stateN p hp, fun h' =>
    ndot_ne_disjoint nroot (show ("hraftantrole" : String) ≠ "raft" by decide) p
      ⟨hp, nclose_subseteq github_com.hashicorp.raft.raftN "dur" p h'⟩⟩

/-- A quarter of raft's role agrees with the `state` cell's half. -/
theorem roleW_agree_half (rc : RCtx GF) (a b : w32) :
    roleW rc a ∗ ghostVar rc.dur.role (1 : Qp).half.half b ⊢
      ⌜a = b⌝ ∗ roleW rc a ∗ ghostVar rc.dur.role (1 : Qp).half.half b := by
  unfold roleW
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  obtain ⟨-, h⟩ := h
  iframe
  ipureintro; exact h

/-- Two quarters of raft's role agree. -/
theorem roleW_agree (rc : RCtx GF) (a b : w32) :
    roleW rc a ∗ roleW rc b ⊢ ⌜a = b⌝ ∗ roleW rc a ∗ roleW rc b := by
  unfold roleW
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  obtain ⟨-, h⟩ := h
  iframe
  ipureintro; exact h

/-- The synced flag's authority against its lower bound. -/
theorem syn_or (γd : RoleD) (sy : Nat) (P : Prop) :
    monoNatAuthOwn (GF := GF) (synN γd) 1 sy ∗ (⌜P⌝ ∨ synW γd) ⊢
      monoNatAuthOwn (synN γd) 1 sy ∗ ⌜¬ P → 1 ≤ sy⌝ := by
  iintro ⟨Ha, (%h | #Hl)⟩
  · iframe Ha; ipureintro; intro hn; exact absurd h hn
  · unfold synW
    ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ Ha Hl
    iframe Ha; ipureintro; intro _; exact hv.2

/-- (helper lcd) **The deposits' facts, with a new role reported `role`** whose deposits' role is `role` when
open (`ho`). -/
theorem depFacts_set (M : GMap Nat Nat) (kc : Nat) (opn : Bool) (pin : w32) (r role : Str) (sy : Nat)
    (hM : ∀ j s, M.lookup j = some s → j < kc ∧ opn = true ∧ s = uint.nat pin ∧ r = roleNameV (uint.nat pin) ∧ 1 ≤ sy)
    (ho : opn = true → role = roleNameV (uint.nat pin)) :
    ∀ j s, M.lookup j = some s → j < kc ∧ opn = true ∧ s = uint.nat pin ∧ role = roleNameV (uint.nat pin) ∧ 1 ≤ sy := by
  intro j s h
  obtain ⟨a, b, c, -, e⟩ := hM j s h
  exact ⟨a, b, c, ho b, e⟩

/-- (helper af) A change's `Leader`-term fact, kept by a change of `k` with the same target. -/
theorem c1_keep (γg : GNames) (i : SID) (st0 st : w32) (k k' pt : Nat) :
    (⌜∀ x k'', (some (st0, st, k) : PendObs) ≠ some (x, stLeader, k'')⌝ ∨ gprot.termLb (GF := GF) γg i pt) ⊢
      ⌜∀ x k'', (some (st0, st, k') : PendObs) ≠ some (x, stLeader, k'')⌝ ∨ gprot.termLb γg i pt := by
  iintro (%h | #H)
  · ileft; ipureintro; intro x k'' e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨e3, -⟩ := Prod.mk.inj e2
    exact h x k (by rw [e1, e3])
  · iright; iexact H

/-- **The role invariant's allocation**: from its pieces at the first values (the role reported `follower`, the
sync record closed, no deposit, the mirror at `Follower`, nothing pending, not synced). -/
theorem roleSI_intro (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) :
    roleQ γr i follower ∗ ghostVar γo (1 : Qp).half ((false, (0 : w32), none, 0) : SyncRec) ∗
      ghostMapAuth (depN γd) 1 (∅ : GMap Nat Nat) ∗ ghostVar (mirN γd) (1 : Qp).half stFollower ∗
      ghostVar (pndN γd) (1 : Qp).half ((none, 0) : PendV) ∗ monoNatAuthOwn (synN γd) 1 0 ∗
      pvPart γ i follower stFollower none ⊢
      roleSI γ γg γr γo γd rc i := by
  iintro ⟨Hq, Ho, Hd, Hm, Hp, Hs, Hpv⟩
  unfold roleSI
  iexists follower, false, (0 : w32), none, 0, 0, (∅ : GMap Nat Nat), stFollower, none, 0, 0
  iframe Hq Ho Hd Hm Hp Hs Hpv
  isplitr
  · iapply BigSepM.bigSepM_empty.2; iempintro
  isplitr
  · ileft; ipureintro; rfl
  isplitr
  · ileft; ipureintro; intro x k h; cases h
  ipureintro
  refine ⟨fun j s h => by simp at h, ⟨fun a b c e => (nomatch e), fun h => absurd rfl h, fun h => by omega,
    fun _ _ h => by simp [pkB] at h⟩, fun _ _ h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩

/-- **A sync's read** (helper lcd; at the peek, the `state` cell's half of raft's role at `st` lent, and the
mirror's half at `st`): the sync record, from `roleMu`'s half, open at the role read if a deposit is open, and in the
sync's window (`pk = some (st, f, q)`; helper af: `q` the pending change's term); the synced flag set (raft's
registration given). A leader read, the flag already set (`synW`, from raft's crash state), with the role reported
not `leader`: `f` (the change to `Leader` awaits its observer) and the role reported `candidate`. -/
theorem roleSI_peek (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn0 : Bool)
    (pin0 : w32) (lt : Nat) (old : Str) (st : w32) (oe : Option (Nat × Nat × Nat × Nat)) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ roleQ γr i old ∗
      ghostVar γo (1 : Qp).half ((opn0, pin0, none, lt) : SyncRec) ∗
      ghostVar rc.dur.role (1 : Qp).half.half st ∗ ghostVar (mirN γd) (1 : Qp).half st ∗ obsRegW rc ∗
      (⌜st ≠ stLeader⌝ ∨ synW γd) ∗ pvRdO γ i oe ⊢
    |={⊤ \ ↑github_com.hashicorp.raft.stateN}=> roleQ γr i old ∗ ghostVar rc.dur.role (1 : Qp).half.half st ∗
      ghostVar (mirN γd) (1 : Qp).half st ∗ synW γd ∗ pkOut γ i oe st ∗
      ∃ (opn : Bool) (pin : w32) (f : Bool) (q : Nat),
        ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt) : SyncRec) ∗
        ⌜(opn = true → pin = st) ∧ (st = stLeader → old ≠ leader → f = true ∧ old = candidate)⌝ := by
  iintro ⟨#Hsi, Hq, Hx, Hc, Hm, #Hreg, Hsy, #Hoe⟩
  imod inv_acc_timeless roleRN_stateN $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  obtain ⟨hdep, hR, -, hF⟩ := hM
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn0 pin0 lt0
  subst h3
  icombine Hmi Hm gives %hm
  obtain ⟨-, hm⟩ := hm
  subst hm
  unfold roleQ
  icombine Hr Hq gives %hr
  obtain ⟨-, hr⟩ := hr
  subst hr
  -- (helper hu: S1) the epoch at the read, and the window opened at the mirror
  ihave ⟨Hpv, #Hpk⟩ := pvPart_peekOut γ i r m none oe $$ [Hpv Hoe]
  · iframe Hpv Hoe
  ihave Hpv := pvPart_mono γ i r r m m none (some (m, pendK1 m p, pt)) (fun _ _ _ _ h => pvRel_peek h) (fun _ h => xRel_peek h) $$ Hpv
  ihave ⟨Hsa, %hsyL⟩ := syn_or γd sy (m ≠ stLeader) $$ [Hsa Hsy]
  · iframe
  have hL : m = stLeader → 1 ≤ sy := fun h => hsyL (fun hn => hn h)
  obtain ⟨hR', hlead⟩ := rinv_peek r m p sy hR hL
  imod (mono_nat_own_update (γ := synN γd) (max sy 1) (by omega)) $$ Hsa with ⟨Hsa, #Hlb⟩
  ihave #Hsw : synW γd $$ []
  · unfold synW; iapply monoNatLbOwn_le 1 (by omega) $$ Hlb
  have hq : ∀ (s' : w32) (a : w32) (b : Nat), (some (s', pendK1 s' p, pt) : Option (w32 × Bool × Nat)) =
      some (a, true, b) → b = pt := fun _ _ _ e => ((Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2).2).symm
  -- the deposits: open ones are at the role read
  have hdec : (∃ j s, M.lookup j = some s) ∨ ¬ (∃ j s, M.lookup j = some s) := Classical.em _
  rcases hdec with ⟨j, s, hj⟩ | hne
  · obtain ⟨-, hop, hs, -, -⟩ := hdep j s hj
    ihave ⟨Hwj, Hwcl⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : Nat) (s : Nat) =>
      iprop(∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝)) ((gmap_get?_eq M j).trans hj)).1 $$ Hw
    icases Hwj with ⟨%st', Hwj, %hst⟩
    have hp : st' = pin := roleNameV_inj_w32 (hst.trans hs)
    subst hp
    ihave ⟨%hc, Hwj, Hc⟩ := roleW_agree_half rc st' m $$ [Hwj Hc]
    · iframe
    subst hc
    ihave Hw := Hwcl $$ [Hwj]
    · iexists st'; iframe Hwj; ipureintro; exact hst
    imod ghostVar_update_halves ((opn, st', some (st', pendK1 st' p, pt), lt) : SyncRec) γo _ _ $$ Ho Hx
      with ⟨Ho, Hx⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hpv] with -
    · unfold roleSI roleQ
      iexists r, opn, st', some (st', pendK1 st' p, pt), lt, kc, M, st', p, pt, max sy 1
      iframe Hr Ho HM Hw Hmi Hp Hsa Hpv
      isplitr
      · iright; iexact Hreg
      isplitr
      · iexact Hc1
      ipureintro
      refine ⟨fun j s h => ?_, hR', hq st', ldfresh_peek _ _ _ hF⟩
      obtain ⟨a, b, c, d, -⟩ := hdep j s h
      exact ⟨a, b, c, d, by omega⟩
    imodintro
    iframe Hq Hc Hm Hsw Hpk
    iexists opn, st', pendK1 st' p, pt
    iframe Hx
    ipureintro
    exact ⟨fun _ => rfl, hlead⟩
  · imod ghostVar_update_halves ((false, pin, some (m, pendK1 m p, pt), lt) : SyncRec) γo _ _ $$ Ho Hx
      with ⟨Ho, Hx⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hpv] with -
    · unfold roleSI roleQ
      iexists r, false, pin, some (m, pendK1 m p, pt), lt, kc, M, m, p, pt, max sy 1
      iframe Hr Ho HM Hw Hmi Hp Hsa Hpv
      isplitr
      · iright; iexact Hreg
      isplitr
      · iexact Hc1
      ipureintro
      exact ⟨fun j' s' hj' => absurd ⟨j', s', hj'⟩ hne, hR', hq m, ldfresh_peek _ _ _ hF⟩
    imodintro
    iframe Hq Hc Hm Hsw Hpk
    iexists false, pin, pendK1 m p, pt
    iframe Hx
    ipureintro
    exact ⟨fun h => (nomatch h), hlead⟩

/-- (helper lcd) **A sync's leader pin**: a sync in its window at a frozen read of `st` (`f`) knows the mirror is
still at `st`; (helper af) at `Leader`, the term reached is the pending change's (the read's `q`). -/
theorem roleSI_frozen (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st m' : w32) (q lt : Nat) (E : CoPset) (hE : ↑roleRN ⊆ E) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, some (st, true, q), lt) : SyncRec) ∗
      ghostVar (mirN γd) (1 : Qp).half m' ⊢
    |={E}=> ghostVar γo (1 : Qp).half ((opn, pin, some (st, true, q), lt) : SyncRec) ∗
      ghostVar (mirN γd) (1 : Qp).half m' ∗ ⌜m' = st⌝ ∗ (⌜st ≠ stLeader⌝ ∨ gprot.termLb γg i q) := by
  iintro ⟨#Hsi, Hx, Hm⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  icombine Hmi Hm gives %hm
  obtain ⟨-, hm⟩ := hm
  subst hm
  obtain ⟨hms, x, hx⟩ := (hM.2.1.2.2.2 st true rfl).1 rfl
  ihave #Hlb : (⌜st ≠ stLeader⌝ ∨ gprot.termLb γg i q : IProp GF) $$ []
  · icases Hc1 with (%hn | #Ht)
    · ileft; ipureintro; intro hl; subst hl; exact hn x 1 hx
    · iright; rw [hM.2.2.1 st q rfl]; iexact Ht
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI
    iexists r, opn, pin, some (st, true, q), lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1
    ipureintro; exact hM
  imodintro
  iframe Hx Hm Hlb
  ipureintro; exact hms

/-- (helper lcd) **A sync's report** (its window closed): the role reported moved to the role read `st`, the sync
record out of the window; (helper af) the last leader report's term `lt'`, at least a frozen leader read's `q`. -/
theorem roleSI_setSync (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID)
    (opn : Bool) (pin st : w32) (f : Bool) (q lt lt' : Nat) (a b : Str) (hp : opn = true → pin = st)
    (hl : f = true → st = stLeader → q ≤ lt') :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt) : SyncRec) ∗
      roleG γr i a ∗ roleQ γr i b ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗ roleG γr i (roleNameV (uint.nat st)) ∗
      roleQ γr i (roleNameV (uint.nat st)) := by
  iintro ⟨#Hsi, Hx, Hg, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  ihave Hpv := pvPart_mono γ i r _ m m _ none (fun _ _ _ _ h => pvRel_setSync h) (fun _ h => xRel_pkNone h) $$ Hpv
  obtain ⟨hR', -⟩ := rinv_setSync r m p sy st f hM.2.1
  have hF := ldfresh_close (lt' := lt') st f q hM.2.1 (fun hf => hM.2.2.1 st q (by rw [hf])) hl
  imod role3_update γr i a b r (roleNameV (uint.nat st)) _ $$ [Hg Hq Hr] with ⟨-, Hg, Hq, Hr⟩
  · iframe
  imod ghostVar_update_halves ((opn, pin, none, lt') : SyncRec) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI
    iexists roleNameV (uint.nat st), opn, pin, none, lt', kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1
    ipureintro
    exact ⟨depFacts_set M kc opn pin r _ sy hM.1 (fun h => by rw [hp h]), hR', fun _ _ h => (nomatch h), hF⟩
  imodintro
  iframe

/-- (helper lcd) **A sync that reports nothing** (the role reported already the role read): its window closed. -/
theorem roleSI_close (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st : w32) (f : Bool) (q lt : Nat) (old : Str) (h : old = roleNameV (uint.nat st)) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt) : SyncRec) ∗
      roleQ γr i old ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleQ γr i old := by
  iintro ⟨#Hsi, Hx, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  unfold roleQ
  icombine Hr Hq gives %hr
  obtain ⟨-, hr⟩ := hr
  subst hr
  subst h
  ihave Hpv := pvPart_mono γ i _ _ m m _ none (fun _ _ _ _ h => pvRel_pkNone h) (fun _ h => xRel_pkNone h) $$ Hpv
  obtain ⟨hR', -⟩ := rinv_setSync _ m p sy st f hM.2.1
  have hl : f = true → st = stLeader → q ≤ lt := by
    intro hf hs
    subst hf
    obtain ⟨-, x, hx⟩ := (hM.2.1.2.2.2 st true rfl).1 rfl
    rw [hM.2.2.1 st q rfl]
    rw [hs] at hx
    exact hM.2.2.2 ⟨x, hx⟩ (by rw [hs]; exact roleNameV_stLeader) (fun _ _ e => by simp at e)
  have hF := ldfresh_close (lt' := lt) st f q hM.2.1 (fun hf => hM.2.2.1 st q (by rw [hf])) hl
  imod ghostVar_update_halves ((opn, pin, none, lt) : SyncRec) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI roleQ
    iexists roleNameV (uint.nat st), opn, pin, none, lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1
    ipureintro; exact ⟨hM.1, hR', fun _ _ h => (nomatch h), hF⟩
  imodintro
  iframe

/-- (#68 H2b, helper hz: notes §12.8.f G2) **A sync window has closed** (persistent): the synced flag at `2` or more, from
which the role reported agrees with the mirror whenever nothing is pending (`RInv`'s third clause, windows included). -/
def synW2 (γd : RoleD) : IProp GF := monoNatLbOwn (synN γd) 2

instance synW2_persistent γd : Persistent (synW2 (GF := GF) γd) := by unfold synW2; infer_instance
instance synW2_timeless γd : Timeless (synW2 (GF := GF) γd) := by unfold synW2; infer_instance

/-- (helper hz: G2) **A closed sync window marks the flag `2`** (no sync in its window: `roleMu`'s half of the sync
record at `pk = none`, the flag set): `REq` holds then, so every later state keeps it. -/
theorem roleSI_syn2 (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID)
    (opn : Bool) (pin : w32) (lt : Nat) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ synW γd ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ synW2 γd := by
  iintro ⟨#Hsi, Hx, #Hsw⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  unfold synW
  ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ Hsa Hsw
  have hsy : 1 ≤ sy := hv.2
  imod (mono_nat_own_update (γ := synN γd) (max sy 2) (by omega)) $$ Hsa with ⟨Hsa, #Hlb⟩
  obtain ⟨hd, hR, hq, hF⟩ := hM
  have hR' : RInv r m p (max sy 2) (pkB none) := by
    obtain ⟨a1, a2, a3, a4⟩ := hR
    refine ⟨fun x y k e => ?_, fun _ => by omega, fun _ _ => a3 hsy (Or.inl rfl), a4⟩
    obtain ⟨b1, b2, -⟩ := a1 x y k e
    exact ⟨b1, b2, fun h => by omega⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI
    iexists r, opn, pin, none, lt, kc, M, m, p, pt, max sy 2
    iframe Hr Ho HM Hw Hmi Hp Hsa Hpv
    isplitl [Hsr]
    · icases Hsr with (%h0 | Hsr)
      · exfalso; omega
      · iright; iexact Hsr
    isplitr
    · iexact Hc1
    ipureintro
    exact ⟨fun j s e => by obtain ⟨b1, b2, b3, b4, -⟩ := hd j s e; exact ⟨b1, b2, b3, b4, by omega⟩, hR', hq, hF⟩
  imodintro
  iframe Hx
  unfold synW2
  iapply monoNatLbOwn_le 2 (by omega) $$ Hlb

/-- The report state's half and `roleMu`'s quarter of the role reported agree. -/
theorem roleGQ_agree (γr : SID → GName) (i : SID) (a b : Str) :
    roleG (GF := GF) γr i a ∗ roleQ γr i b ⊢ ⌜a = b⌝ ∗ roleG γr i a ∗ roleQ γr i b := by
  unfold roleG roleQ
  iintro ⟨Ha, Hb⟩
  icombine Ha Hb gives %h
  obtain ⟨-, h⟩ := h
  iframe
  ipureintro; exact h

/-- (helper lcd) **An observer's report**: with its quarter of raft's role at `st` and the observation of the change
(`due`), the role reported moved to `st`'s and the observation settled (`k := 2`); (helper af) the last leader
report's term `lt'`. -/
theorem roleSI_setObs (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st st0 : w32) (k T lt lt' : Nat) (a b : Str) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleW rc st ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗ roleG γr i a ∗ roleQ γr i b ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗ roleW rc st ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, 2), T) : PendV) ∗ roleG γr i (roleNameV (uint.nat st)) ∗
      roleQ γr i (roleNameV (uint.nat st)) := by
  iintro ⟨#Hsi, Hx, Hst, Hd, Hg, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  icombine Hp Hd gives %hp
  obtain ⟨-, hp⟩ := hp
  simp only [Prod.mk.injEq] at hp
  obtain ⟨hp, hpt⟩ := hp
  subst hp; subst pt
  ihave Hpv := pvPart_mono γ i r _ m m _ _ (fun _ _ _ _ h => pvRel_setR st (hM.2.1.1 st0 st k rfl).1 h) (fun _ h => h) $$ Hpv
  have hR' := rinv_obs r m _ sy st0 st k hM.2.1 rfl
  -- an open deposit is at `st` (its quarter agrees with the observer's)
  ihave ⟨Hw, Hst, %ho⟩ : ([∗map] _j ↦ s ∈ M, ∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝) ∗ roleW rc st ∗
      ⌜opn = true → (∃ j s, M.lookup j = some s) → pin = st⌝ $$ [Hw Hst]
  · have hdec : (∃ j s, M.lookup j = some s) ∨ ¬ (∃ j s, M.lookup j = some s) := Classical.em _
    rcases hdec with ⟨j, s, hj⟩ | hne
    · obtain ⟨-, -, hs, -, -⟩ := hM.1 j s hj
      ihave ⟨Hwj, Hwcl⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : Nat) (s : Nat) =>
        iprop(∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝)) ((gmap_get?_eq M j).trans hj)).1 $$ Hw
      icases Hwj with ⟨%st', Hwj, %hst⟩
      have he : st' = pin := roleNameV_inj_w32 (hst.trans hs)
      subst he
      ihave ⟨%hc, Hwj, Hst⟩ := roleW_agree rc st' st $$ [Hwj Hst]
      · iframe
      ihave Hw := Hwcl $$ [Hwj]
      · iexists st'; iframe Hwj; ipureintro; exact hst
      iframe Hw Hst
      ipureintro; intro _ _; exact hc
    · iframe Hw Hst
      ipureintro; intro _ h; exact absurd h hne
  imod role3_update γr i a b r (roleNameV (uint.nat st)) _ $$ [Hg Hq Hr] with ⟨-, Hg, Hq, Hr⟩
  · iframe
  imod ghostVar_update_halves ((opn, pin, none, lt') : SyncRec) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
  imod ghostVar_update_halves ((some (st0, st, 2), T) : PendV) (pndN γd) _ _ $$ Hp Hd with ⟨Hp, Hd⟩
  ihave #Hc1' := c1_keep γg i st0 st k 2 T $$ Hc1
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI
    iexists roleNameV (uint.nat st), opn, pin, none, lt', kc, M, m, some (st0, st, 2), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1'
    ipureintro
    refine ⟨fun j s h => ?_, hR', fun _ _ h => (nomatch h),
      fun ⟨_, hx⟩ => absurd (Prod.mk.inj (Prod.mk.inj (Option.some.inj hx)).2).2 (by decide)⟩
    obtain ⟨a1, a2, a3, -, a5⟩ := hM.1 j s h
    exact ⟨a1, a2, a3, by rw [ho a2 ⟨j, s, h⟩], a5⟩
  imodintro
  iframe

/-- (helper lcd) **An observer that reports nothing** (the role reported already `st`'s): the observation settled;
(helper af) a change to `Leader` awaiting it, the last leader report at its term or later (`LdFresh`). -/
theorem roleSI_obsDone (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st st0 : w32) (k T lt : Nat) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗ roleQ γr i (roleNameV (uint.nat st)) ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, 2), T) : PendV) ∗ roleQ γr i (roleNameV (uint.nat st)) ∗
      ⌜st = stLeader → k = 1 → T ≤ lt⌝ := by
  iintro ⟨#Hsi, Hx, Hd, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  icombine Hp Hd gives %hp
  obtain ⟨-, hp⟩ := hp
  simp only [Prod.mk.injEq] at hp
  obtain ⟨hp, hpt⟩ := hp
  subst hp; subst pt
  unfold roleQ
  icombine Hr Hq gives %hr
  obtain ⟨-, hr⟩ := hr
  subst hr
  have hfr : st = stLeader → k = 1 → T ≤ lt := by
    intro hs hk
    subst hk
    rw [hs] at hM
    exact hM.2.2.2 ⟨st0, rfl⟩ roleNameV_stLeader (fun _ _ e => (nomatch e))
  have hR' := rinv_obs _ m _ sy st0 st k hM.2.1 rfl
  imod ghostVar_update_halves ((some (st0, st, 2), T) : PendV) (pndN γd) _ _ $$ Hp Hd with ⟨Hp, Hd⟩
  ihave #Hc1' := c1_keep γg i st0 st k 2 T $$ Hc1
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI roleQ
    iexists roleNameV (uint.nat st), opn, pin, none, lt, kc, M, m, some (st0, st, 2), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1'
    ipureintro
    exact ⟨hM.1, hR', fun _ _ h => (nomatch h),
      fun ⟨_, hx⟩ => absurd (Prod.mk.inj (Prod.mk.inj (Option.some.inj hx)).2).2 (by decide)⟩
  imodintro
  iframe
  ipureintro; exact hfr

/-- (helper lcd) **An observer's leader facts**: synced, with the observation of a change to `Leader`, and the role
reported `old` not `leader`: `old` is `candidate`; (helper af) the term reached is the change's. -/
theorem roleSI_obsLead (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st0 : w32) (k T lt : Nat) (old : Str) (hold : old ≠ leader) (E : CoPset) (hE : ↑roleRN ⊆ E) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, stLeader, k), T) : PendV) ∗ roleQ γr i old ∗ synW γd ⊢
    |={E}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, stLeader, k), T) : PendV) ∗ roleQ γr i old ∗
      ⌜old = candidate⌝ ∗ gprot.termLb γg i T := by
  iintro ⟨#Hsi, Hx, Hd, Hq, #Hsw⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  icombine Hp Hd gives %hp
  obtain ⟨-, hp⟩ := hp
  simp only [Prod.mk.injEq] at hp
  obtain ⟨hp, hpt⟩ := hp
  subst hp; subst pt
  unfold roleQ
  icombine Hr Hq gives %hr
  obtain ⟨-, hr⟩ := hr
  subst hr
  unfold synW
  ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ Hsa Hsw
  have hc := rinv_obsLead r m _ sy st0 k hM.2.1 hv.2 rfl hold
  ihave #Hlb : gprot.termLb γg i T $$ []
  · icases Hc1 with (%hn | #Ht)
    · exfalso; exact hn st0 k rfl
    · iexact Ht
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI roleQ
    iexists r, opn, pin, none, lt, kc, M, m, some (st0, stLeader, k), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1
    ipureintro; exact hM
  imodintro
  iframe Hx Hd Hq Hlb
  ipureintro; exact hc

/-- **A deposit** (a writer's sync, its role reported `st`'s, synced): raft's role quarter `roleW rc st` into the
invariant, the sync record open at `st`; the depositor's token back. -/
theorem roleSI_deposit (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (old : Str) (opn : Bool)
    (pin st : w32) (lt : Nat) (hp : opn = true → pin = st) (h : old = roleNameV (uint.nat st)) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ roleQ γr i old ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      roleW rc st ∗ synW γd ⊢
      |={⊤}=> roleQ γr i old ∗ ghostVar γo (1 : Qp).half ((true, st, none, lt) : SyncRec) ∗ depTok γd st := by
  iintro ⟨#Hsi, Hq, Hx, Hst, #Hsw⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr,
    #Hc1, Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  unfold roleQ
  icombine Hr Hq gives %hr
  obtain ⟨-, hr⟩ := hr
  subst hr
  unfold synW
  ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ Hsa Hsw
  imod ghostVar_update_halves ((true, st, none, lt) : SyncRec) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
  have hfresh : M.lookup kc = none := by
    cases hk : M.lookup kc with
    | none => rfl
    | some s => exact absurd (hM.1 kc s hk).1 (Nat.lt_irrefl _)
  imod ghost_map_insert kc (uint.nat st) hfresh $$ HM with ⟨HM, Htok⟩
  imod Hclose $$ [Hr Ho HM Hw Hst Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI roleQ
    iexists r, true, st, none, lt, kc + 1, M.insert kc (uint.nat st), m, p, pt, sy
    iframe Hr Ho HM Hmi Hp Hsa Hsr Hpv
    isplitl [Hw Hst]
    · iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (s : Nat) =>
        iprop(∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝)) ((gmap_get?_eq M kc).trans hfresh)).2
      iframe Hw
      iexists st; iframe Hst; ipureintro; rfl
    isplitr
    · iexact Hc1
    ipureintro
    refine ⟨fun j s hj => ?_, hM.2⟩
    by_cases hkj : kc = j
    · subst hkj
      rw [GMap.lookup_insert] at hj
      cases hj
      exact ⟨by omega, rfl, rfl, h, hv.2⟩
    · rw [GMap.lookup_insert_ne M (uint.nat st) hkj] at hj
      obtain ⟨h1, h2, h3, -, h5⟩ := hM.1 j s hj
      have : pin = st := hp h2
      subst this
      exact ⟨by omega, rfl, h3, h, h5⟩
  imodintro
  iframe Hq Hx
  unfold depTok
  iexists kc
  iexact Htok

/-- **A withdrawal** (a writer's report): with the deposit's token and the report state's half of the role
reported `a`, the quarter back, `a` is the deposit's role, and (helper lcd) the flag is synced. -/
theorem roleSI_withdraw (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (a : Str) (st : w32) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ depTok γd st ∗ roleG γr i a ⊢
      |={⊤}=> roleW rc st ∗ roleG γr i a ∗ ⌜a = roleNameV (uint.nat st)⌝ ∗ synW γd := by
  iintro ⟨#Hsi, Htok, Hg⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr,
    #Hc1, Hpv, %hM⟩
  unfold depTok
  icases Htok with ⟨%j, Htok⟩
  icombine HM Htok gives %hj'
  have hj := (gmap_get?_eq M j).trans hj'
  obtain ⟨-, -, hs, hrp, hsy⟩ := hM.1 j _ hj'
  have hp : st = pin := roleNameV_inj_w32 hs
  subst hp
  ihave ⟨Hwj, Hw⟩ := (BigSepM.bigSepM_delete (Φ := fun (_ : Nat) (s : Nat) =>
      iprop(∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝)) hj).1 $$ Hw
  icases Hwj with ⟨%st', Hwj, %hst⟩
  have hp : st' = st := roleNameV_inj_w32 hst
  subst hp
  unfold roleG roleQ
  icombine Hg Hr gives %hg
  obtain ⟨-, hg⟩ := hg
  subst hg
  imod ghost_map_delete $$ HM Htok with HM
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hsa
  ihave #Hsw : synW γd $$ []
  · unfold synW; iapply monoNatLbOwn_le 1 hsy $$ Hlb
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI roleQ
    iexists a, opn, st', pk, lt0, kc, M.delete j, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1
    ipureintro
    refine ⟨fun j' s' hj'' => ?_, hM.2⟩
    by_cases hjj : j = j'
    · subst hjj
      rw [GMap.lookup_delete] at hj''
      cases hj''
    · rw [GMap.lookup_delete_ne M hjj] at hj''
      exact hM.1 j' s' hj''
  imodintro
  iframe Hwj Hg Hsw
  ipureintro; exact hrp

theorem termDurOk_none' {D : StableAbs} {s : SState} (h : termDurOk D s none) : curTermD D = s.term := by
  unfold termDurOk at h; unfold curTermD
  rcases h with ⟨_, h⟩ | ⟨t, h, _⟩ | ⟨h, _⟩
  · exact h
  · cases h
  · cases h

/-! ## The pre-election epochs (#68 H2b, helper hu: notes §12.6.2)

Node `i`'s live epoch `c` is a ghost variable in three pieces: raft's half (`pvStA`, raft's `pvSt`), the role
invariant's quarter (`pvPart`) and the node part's (`nodeInv`'s `epN`). An open (`pvOpen`) closes the previous epoch,
if any, and opens the next one (`cl`) with its record; every close (the role law, the election) moves the closed
counter past the live epoch. -/

/-- A half and two quarters of the epoch agree, and move together. -/
theorem pv3_update (γ : AntNames) (i : SID) (a b c n : Option (Nat × Nat × Nat × Nat)) :
    ghostVar (GF := GF) (γ.pv i) (1 : Qp).half a ∗ ghostVar (γ.pv i) (1 : Qp).half.half b ∗
      ghostVar (γ.pv i) (1 : Qp).half.half c ⊢
    |==> (⌜b = a ∧ c = a⌝ ∗ ghostVar (γ.pv i) (1 : Qp).half n ∗ ghostVar (γ.pv i) (1 : Qp).half.half n ∗
      ghostVar (γ.pv i) (1 : Qp).half.half n) := by
  have key : ∀ x y z : Option (Nat × Nat × Nat × Nat), x = z → y = z →
      ghostVar (GF := GF) (γ.pv i) (1 : Qp).half.half x ∗ ghostVar (γ.pv i) (1 : Qp).half.half y ⊢
        ghostVar (γ.pv i) (1 : Qp).half z := by
    intro x y z hx hy; subst hx hy; exact (ghostVar_split_half (γ.pv i) (1 : Qp).half _).2
  iintro ⟨Ha, Hb, Hc⟩
  ihave %hba := ghostVar_agree _ _ _ _ _ $$ Hb Ha
  ihave %hca := ghostVar_agree _ _ _ _ _ $$ Hc Ha
  ihave Hbc := key b c a hba hca $$ [Hb Hc]
  · isplitl [Hb]; · iexact Hb
    iexact Hc
  imod ghostVar_update_halves n (γ.pv i) a a $$ Ha Hbc with ⟨Ha, Hbc⟩
  ihave ⟨Hb, Hc⟩ := (ghostVar_split_half (γ.pv i) (1 : Qp).half n).1 $$ Hbc
  imodintro
  isplitr; · ipureintro; exact ⟨hba, hca⟩
  isplitl [Ha]; · iexact Ha
  isplitl [Hb]; · iexact Hb
  iexact Hc

/-- **A close** (the role law's, the election's): raft's half at `o`, the role invariant's and the node's quarters; the
live epoch, if any, closed (`closeCl`), raft's half at `none`; the mirror may move (`m'`). -/
theorem pv_close3 (γ : AntNames) (i : SID) (r : Str) (m m' : w32) (pk : Option (w32 × Bool × Nat))
    (o : Option (Nat × Nat × Nat × Nat)) (d : Dur) (Q : IProp GF)
    (hQ : ∀ x, XRel x m pk → Q ∗ ghostVar (γ.xf i) (1 : Qp).half x ⊢
      Q ∗ ghostVar (γ.xf i) (1 : Qp).half x ∗ ⌜XRel x m' pk⌝) :
    pvStA (GF := GF) γ i o ∗ pvPart γ i r m pk ∗ epN γ i d ∗ Q ⊢
      |==> (pvStA γ i none ∗ pvPart γ i r m' pk ∗ epN γ i d ∗ Q) := by
  unfold pvStA pvPart epN
  iintro ⟨Ho, ⟨%c, %cl, %R, %sn, %x, Hc, Hcl, HR, Hsn, Hx, %hr⟩, ⟨%o', Ho', %hok⟩, HQ⟩
  obtain ⟨hr, hxr⟩ := hr
  -- (#68 H2b, helper hx: §12.8.d XR) the mirror may move only as `Q` allows (to `Candidate`, or the token `false`)
  ihave ⟨HQ, Hx, %hxm⟩ := hQ x hxr $$ [HQ Hx]
  · iframe
  imod pv3_update γ i o c o' none $$ [Ho Hc Ho'] with ⟨-, Ho, Hc, Ho'⟩
  · isplitl [Ho]; · iexact Ho
    isplitl [Hc]; · iexact Hc
    iexact Ho'
  imod mono_nat_own_update (closeCl c cl) (closeCl_le c cl) $$ Hcl with ⟨Hcl, -⟩
  imodintro
  iframe Ho HQ
  isplitl [Hc Hcl HR Hsn Hx]
  · iexists none, closeCl c cl, R, sn, x; iframe; ipureintro; exact ⟨pvRel_close m' hr, hxm⟩
  iexists none; iframe; ipureintro; exact epOk_none d

/-- (helper hx) `pv_close3`'s side condition when the relation is kept whatever the token (`True`). -/
theorem xfQ_pure (γ : AntNames) (i : SID) (m m' : w32) (pk : Option (w32 × Bool × Nat))
    (h : ∀ x, XRel x m pk → XRel x m' pk) :
    ∀ x, XRel x m pk → iprop(True) ∗ ghostVar (GF := GF) (γ.xf i) (1 : Qp).half x ⊢
      iprop(True) ∗ ghostVar (γ.xf i) (1 : Qp).half x ∗ ⌜XRel x m' pk⌝ := by
  intro x hx
  iintro ⟨-, Hx⟩
  iframe Hx
  ipureintro; exact h x hx

/-- (helper hx) `pv_close3`'s side condition with the token taken back (`false`): any move. -/
theorem xfQ_false (γ : AntNames) (i : SID) (m m' : w32) (pk : Option (w32 × Bool × Nat)) :
    ∀ x, XRel x m pk → xfStA (GF := GF) γ i false ∗ ghostVar (γ.xf i) (1 : Qp).half x ⊢
      xfStA γ i false ∗ ghostVar (γ.xf i) (1 : Qp).half x ∗ ⌜XRel x m' pk⌝ := by
  intro x _
  unfold xfStA
  iintro ⟨Hf, Hx⟩
  ihave %hx := ghostVar_agree _ _ _ _ _ $$ Hx Hf
  subst hx
  iframe Hf Hx
  ipureintro; exact xRel_false _ _

/-- **An open** (`pvOpen`, the mirror at `Candidate`, the node's stores at the state `s`): the previous epoch closed,
the next one opened at the closed counter with its record. -/
theorem pv_open3 (γ : AntNames) (i : SID) (r : Str) (pk : Option (w32 × Bool × Nat))
    (o : Option (Nat × Nat × Nat × Nat)) (d : Dur) (s : SState) (hd : d.term = s.term ∧ d.log = s.log) :
    pvStA (GF := GF) γ i o ∗ pvPart γ i r stCandidate pk ∗ epN γ i d ⊢
      |==> (∃ e : Nat, pvStA γ i (some (e, s.term + 1, s.log.length, lastTerm s.log)) ∗
        pvPart γ i r stCandidate pk ∗ epN γ i d ∗ pvRdA γ i e (s.term + 1) s.log.length (lastTerm s.log)) := by
  iintro ⟨H1, H2, H3⟩
  imod pv_close3 γ i r stCandidate stCandidate pk o d iprop(True) (xfQ_pure γ i _ _ pk (fun _ h => h))
    $$ [H1 H2 H3] with ⟨Ho, Hp, He, -⟩
  · iframe
  unfold pvStA pvPart epN pvRdA
  icases Hp with ⟨%c, %cl, %R, %sn, %x, Hc, Hcl, HR, Hsn, Hx, %hr⟩
  obtain ⟨hr, hxr⟩ := hr
  icases He with ⟨%o', Ho', -⟩
  ihave %hc := ghostVar_agree _ _ _ _ _ $$ Hc Ho
  subst hc
  obtain ⟨hr', hfr⟩ := pvRel_open (s.term + 1) s.log.length (lastTerm s.log) hr
  imod ghost_map_insert_persist cl ((s.term + 1, s.log.length, lastTerm s.log) : Nat × Nat × Nat) hfr $$ HR
    with ⟨HR, #Hrd⟩
  imod pv3_update γ i none none o' (some (cl, s.term + 1, s.log.length, lastTerm s.log)) $$ [Ho Hc Ho']
    with ⟨-, Ho, Hc, Ho'⟩
  · isplitl [Ho]; · iexact Ho
    isplitl [Hc]; · iexact Hc
    iexact Ho'
  imodintro
  iexists cl
  iframe Ho Hrd
  isplitl [Hc Hcl HR Hsn Hx]
  · iexists _, cl, _, sn, x; iframe; ipureintro; exact ⟨hr', hxr⟩
  iexists _; iframe; ipureintro
  intro e T li lt h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl, rfl⟩ := h
  right; exact ⟨by rw [hd.1], by rw [hd.2], by rw [hd.2]⟩

/-- **Node `i`'s epoch quarter, opened** (an accessor of the invariant). -/
theorem ant_epAcc (ac : AntCtx GF) (γn : AntNames) (hγ : ac.γ = γn) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (E : CoPset) (hE : ↑antN ⊆ E) :
    antInv ac ⊢ |={E, E \ ↑antN}=> ∃ d : Dur, epN γn i d ∗ (epN γn i d ={E \ ↑antN, E}=∗ True) := by
  subst hγ
  iintro #Hinv
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, Hep, %hn, Hcs⟩
  imodintro
  iexists (X.V i).dur
  iframe Hep
  iintro Hep
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hep Hcs]
  · unfold nodeAt nodeInv
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hep Hcs
    ipureintro; exact hn
  ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hp.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) rfl
  ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
  iapply Hclose
  iexists X
  iapply antAt_intro ac X hp
  iframe Hcoll Htok Hcp Hall Hlk Hnodes

/-- **Node `i`'s epoch quarter against raft's state** `s` (`pvOpen`'s view of it, `srvVq`): opened, its stores are
`s`'s term and log (raft's crash state, `ant_durPeek`, through the image's quarter, `ImgD`). -/
theorem ant_epAccS [sem : go.Semantics] (ac : AntCtx GF) (γn : AntNames) (γg : GNames) (hγ : ac.γ = γn)
    (hg : ac.γg = γg) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (rc : RCtx GF) (s : SState) (E : CoPset) (hE : ↑antN ⊆ E)
    (hE1 : ↑antCrN ⊆ E \ ↑antN) (hE2 : ↑durN ⊆ (E \ ↑antN) \ ↑antCrN)
    (hE3 : ↑gprotN ⊆ ((E \ ↑antN) \ ↑antCrN) \ ↑durN) :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γg rc i ∗ gprot.Inv γg ∗ srvVq rc s ⊢
    |={E, E \ ↑antN}=> srvVq rc s ∗ ∃ d : Dur, ⌜d.term = s.term ∧ d.log = s.log⌝ ∗ epN γn i d ∗
      (epN γn i d ={E \ ↑antN, E}=∗ True) := by
  subst hγ hg
  iintro ⟨#Hinv, #Hc, #Hd, #Hg, Hs⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, HM, %hM, Harm⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  ihave ⟨Hq, Hqcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ HM
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs0, Ht, Hr, Hvi, Hep, %hn, Hcs⟩
  imod ant_durPeek ac.γg rc i (E \ ↑antN) hE1 hE2 hE3 (srvVq rc s) (fun X => X.s = s ∧ X.tp = none)
    (fun X => by
      iintro ⟨Hq, Hsv, Hst⟩
      unfold srvVq
      ihave %he := ghostVar_agree _ _ _ _ _ $$ Hq Hsv
      simp only [Prod.mk.injEq] at he
      iframe Hq Hsv Hst
      ipureintro; exact ⟨he.1.symm, he.2.1.symm⟩) (M i) $$ [Hc Hd Hg Hs Hq]
    with ⟨Hs, Hq, %Y, %hpk⟩
  · iframe Hc Hd Hg Hs Hq
  ihave HM := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M j)) %(fun _ _ => rfl) Hq
  obtain ⟨⟨hY1, hY2⟩, p1, -, p3, -, p5, -⟩ := hpk
  have hd := (hM i hi).2
  unfold ImgD durs at hd
  obtain ⟨d1, d2, -, -⟩ := hd
  rw [hY2] at p5
  have hct := termDurOk_none' p5
  imodintro
  iframe Hs
  iexists (X.V i).dur
  isplitr
  · ipureintro; rw [hY1] at hct p1; exact ⟨by rw [← d2, p3, hct], by rw [← d1, p1]⟩
  iframe Hep
  iintro Hep
  ihave Hk : nodeAt ac X k i $$ [Hs0 Ht Hr Hvi Hep Hcs]
  · unfold nodeAt nodeInv
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs0 Ht Hr Hvi Hep Hcs
    ipureintro; exact hn
  ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hp.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) rfl
  ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
  iapply Hclose
  iexists X
  iapply (antAt_lk ac γa hlk X).2
  iframe Hcoll Htok Hcp Hall Hlb Hnodes
  isplitr; · ipureintro; exact hp
  unfold lkC
  iexists M
  iframe HM Harm
  ipureintro; exact hM

/-- (helper hu: §12.6.2 S1) **A sync's finish at `candidate`** (no sync in its window): within the live epoch `e`, the
seen counter moved past it; else `e` is closed. -/
theorem pvPart_seen (γ : AntNames) (i : SID) (m : w32) (e T li lt : Nat) :
    pvPart (GF := GF) γ i candidate m none ∗ pvRdA γ i e T li lt ⊢
      |==> (pvPart γ i candidate m none ∗ (seenA γ i e ∨ deadA γ i e)) := by
  unfold pvPart pvRdA seenA deadA
  iintro ⟨⟨%c, %cl, %R, %sn, %x, Hc, Hcl, HR, Hsn, Hx, %hr⟩, #Hrd⟩
  obtain ⟨hr, hxr⟩ := hr
  ihave %hl := ghost_map_lookup $$ HR Hrd
  have hle := hr.1 e _ hl
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hcl
  rcases c with _ | ⟨e', T', li', lt'⟩
  · have := (hr.2.1 rfl).1 e _ hl
    imodintro
    isplitl [Hc Hcl HR Hsn Hx]
    · iexists none, cl, R, sn, x; iframe; ipureintro; exact ⟨hr, hxr⟩
    iright; iapply monoNatLbOwn_le (e + 1) (by omega) $$ Hlb
  · obtain ⟨he', -, -, -, -⟩ := hr.2.2 e' T' li' lt' rfl
    by_cases hee : e = e'
    · subst hee
      obtain ⟨hr', hsn⟩ := pvRel_seen hr rfl
      imod mono_nat_own_update (e + 1) hsn $$ Hsn with ⟨Hsn, #Hsl⟩
      imodintro
      isplitl [Hc Hcl HR Hsn Hx]
      · iexists _, cl, R, (e + 1), x; iframe; ipureintro; exact ⟨hr', hxr⟩
      ileft; iexact Hsl
    · imodintro
      isplitl [Hc Hcl HR Hsn Hx]
      · iexists _, cl, R, sn, x; iframe; ipureintro; exact ⟨hr, hxr⟩
      iright; iapply monoNatLbOwn_le (e + 1) (by omega) $$ Hlb

/-- (helper hu: S1) **A pre-vote sync's finish** (`roleSI`): the role reported `candidate`, the sync record out of its
window; the epoch `e` seen, or closed. -/
theorem roleSI_seen (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID)
    (opn : Bool) (pin : w32) (lt : Nat) (e T li lt' : Nat) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      roleQ γr i candidate ∗ pvRdA γ i e T li lt' ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleQ γr i candidate ∗
      (seenA γ i e ∨ deadA γ i e) := by
  iintro ⟨#Hsi, Hx, Hq, #Hrd⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  unfold roleQ
  icombine Hr Hq gives %hr
  obtain ⟨-, hr⟩ := hr
  subst hr
  imod pvPart_seen γ i m e T li lt' $$ [Hpv Hrd] with ⟨Hpv, #HQ⟩
  · iframe Hpv Hrd
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI roleQ
    iexists candidate, opn, pin, none, lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1
    ipureintro; exact hM
  imodintro
  iframe Hx Hq HQ

/-- (helper hu: §12.6.2 S3) **The node's epoch quarter read against the tracer's view** `v` (its half): the live epoch
`c` (a quarter held) is `EpOk` against `v`'s stores. -/
theorem ant_epRead (ac : AntCtx GF) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (E : CoPset) (hE : ↑antN ⊆ E)
    (v : NodeV) (c : Option (Nat × Nat × Nat × Nat)) :
    antInv ac ∗ viewH ac.γ i v ∗ ghostVar (ac.γ.pv i) (1 : Qp).half.half c ⊢
      |={E}=> viewH ac.γ i v ∗ ghostVar (ac.γ.pv i) (1 : Qp).half.half c ∗ ⌜EpOk c v.dur⌝ := by
  iintro ⟨#Hinv, Hv, Hc⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, Hep, %hn, Hcs⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  unfold epN
  icases Hep with ⟨%o, Ho, %hok⟩
  ihave %hoc := ghostVar_agree _ _ _ _ _ $$ Ho Hc
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Ho Hcs]
  · unfold nodeAt nodeInv viewH epN
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hcs
    isplitl [Ho]
    · iexists o; iframe Ho; ipureintro; exact hok
    ipureintro; exact hn
  ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hp.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) rfl
  ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlk Hnodes] with -
  · iexists X
    iapply antAt_intro ac X hp
    iframe Hcoll Htok Hcp Hall Hlk Hnodes
  imodintro
  iframe Hv Hc
  ipureintro; rw [← hvv, ← hoc]; exact hok

/-- (helper hu: §12.6.2 T2) **The election's close**: raft's half lent by the election's window, the live epoch closed
(the role invariant's and the node's quarters), raft's half back at `none`. -/
theorem roleSI_pvClose (ac : AntCtx GF) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (γr : SID → GName)
    (γo : GName) (γd : RoleD) (rc : RCtx GF) (o : Option (Nat × Nat × Nat × Nat)) (b : Bool) :
    inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ∗ antInv ac ∗ pvStA ac.γ i o ∗ xfStA ac.γ i b ⊢
      |={⊤}=> (pvStA ac.γ i none ∗ xfStA ac.γ i false) := by
  iintro ⟨#Hsi, #Hinv, Hpo, Hxb⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, %hM⟩
  imod ant_epAcc ac ac.γ rfl k i hik (⊤ \ ↑roleRN) (by unfold antN roleRN; solve_ndisj) $$ Hinv
    with ⟨%d, Hep, Hecl⟩
  -- (#68 H2b, helper hx: §12.8.d K10) the election's report takes the TimeoutNow token back (`false`)
  imod pvPart_xfOff ac.γ i r m pk b $$ [Hxb Hpv] with ⟨Hxb, Hpv⟩
  · iframe
  imod pv_close3 ac.γ i r m m pk o d (xfStA ac.γ i false) (xfQ_false ac.γ i m m pk) $$ [Hpo Hpv Hep Hxb]
    with ⟨Hpo, Hpv, Hep, Hxb⟩
  · iframe
  imod Hecl $$ Hep with -
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
    isplitr
    · iexact Hc1
    ipureintro; exact hM
  imodintro
  iframe Hpo Hxb

/-! ## The role law -/

/-- (#68 H2b, helper tn) **A `Leader` observation's election write was seen** (`ran`, the client's). -/
theorem obsArg_ran {hk : RaftHooks GF} (γ : gprot.GNames) (i : SID) (s : SState) (st : w32) :
    obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #st) ⊢ ⌜st ≠ stLeader⌝ ∨ hk.elect.ran i s.term := by
  by_cases hl : st = stLeader
  · subst hl
    unfold obsArg
    rw [if_pos (show interface.mkOk RaftState.ty #stLeader = leaderObs from rfl)]
    iintro ⟨-, -, -, H⟩
    iright; iexact H
  · iintro -; ileft; ipureintro; exact hl

/-- (#68 H2b, helper af) **A `Leader` observation's term is led** (`leaderIs`). -/
theorem obsArg_leaderIs {hk : RaftHooks GF} (γ : gprot.GNames) (i : SID) (s : SState) (st : w32) :
    obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #st) ⊢
      ⌜st ≠ stLeader⌝ ∨ gprot.leaderIs γ s.term i := by
  by_cases hl : st = stLeader
  · subst hl
    unfold obsArg
    rw [if_pos (show interface.mkOk RaftState.ty #stLeader = leaderObs from rfl)]
    iintro ⟨H, -⟩
    iright; iexact H
  · iintro -; ileft; ipureintro; exact hl

theorem srvV_masks : (↑antCrN : CoPset) ⊆ ⊤ ∧ (↑durN : CoPset) ⊆ ⊤ \ ↑antCrN ∧
    (↑gprotN : CoPset) ⊆ (⊤ \ ↑antCrN) \ ↑durN := by
  unfold antCrN durN raftN gprotN
  refine ⟨CoPset.subseteq_top, ?_, ?_⟩ <;> solve_ndisj

theorem gprotN_law : (↑gprot.gprotN : CoPset) ⊆ (⊤ \ ↑github_com.hashicorp.raft.stateN) \ ↑github_com.hashicorp.raft.durN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  refine ⟨⟨CoPset.mem_full, fun h' => ?_⟩, fun h' => ?_⟩
  · exact ndot_ne_disjoint nroot (show ("gprot" : String) ≠ "raft" by decide) p
      ⟨hp, nclose_subseteq github_com.hashicorp.raft.raftN "state" p h'⟩
  · exact ndot_ne_disjoint nroot (show ("gprot" : String) ≠ "raft" by decide) p
      ⟨hp, nclose_subseteq github_com.hashicorp.raft.raftN "dur" p h'⟩

/-- (#68 H2b, helper af) **A server's term reached is at most its term now** (its protocol state, `srvOwn`). -/
theorem srvOwn_termLb_le (γ : gprot.GNames) (E : CoPset) (hE : ↑gprotN ⊆ E) (i : SID) (s : SState) (t : Nat) :
    gprot.Inv (GF := GF) γ ∗ (srvOwn γ i s ∗ gprot.termLb γ i t) ⊢ |={E}=> srvOwn γ i s ∗ ⌜t ≤ s.term⌝ := by
  apply gprot.Inv_read γ E hE
  intro σ
  unfold gprot.InvBody
  iintro ⟨⟨%hg, Hh, Hs, Hr⟩, Ho, #Ht⟩
  ihave ⟨Hh, Hi, Hcl, Ho, %hh⟩ := gprot.srvOwn_peek γ σ hg i s $$ [Hh Hs Ho]
  · iframe
  ihave %hv : ⌜t ≤ s.term⌝ $$ [Hi]
  · unfold gprot.srvG gprot.termLb
    icases Hi with ⟨Ha, -⟩
    ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ Ha Ht
    ipureintro; exact hv.2
  ihave Hs := Hcl $$ Hi
  iframe Ho
  isplitl [Hh Hs Hr]
  · iframe; ipureintro; exact hg
  ipureintro; exact hv

/-- (#68 H2b, helper af) **The term reached is at most raft's view of its state's** (with raft's crash token in the
deployment's invariant: the crash state's is `s`). -/
theorem ant_srvVLe [sem : go.Semantics] (γ : gprot.GNames) (rc : RCtx GF) (i : SID) (s : SState) (t : Nat)
    (E : CoPset) (hE1 : ↑antCrN ⊆ E) (hE2 : ↑durN ⊆ E \ ↑antCrN) (hE3 : ↑gprotN ⊆ (E \ ↑antCrN) \ ↑durN) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ gprot.Inv γ ∗ srvV rc s ∗ gprot.termLb γ i t ⊢
    |={E}=> srvV rc s ∗ ⌜t ≤ s.term⌝ := by
  iintro ⟨#Hc, #Hd, #Hg, Hv, #Ht⟩
  imod inv_acc_timeless hE1 $$ Hc with ⟨Htok, Hccl⟩
  unfold srvDurInvRaw
  imod inv_acc hE2 $$ Hd with ⟨HB, Hdcl⟩
  icases later_or.1 $$ HB with (HX | HC)
  rotate_left
  · icases HC with ⟨-, >Htok2⟩
    unfold srvCrashTok
    icombine Htok Htok2 gives %h
    exact absurd h.1 (Qp_one_add_not_le _)
  imod later_exists_except0 $$ HX with ⟨%X, HX⟩
  iunfold durBody at HX
  icases HX with ⟨>H1, H2, H3, H4, H5, >H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19,
    H20, H21, H22, H23, H24⟩
  ihave %hx : ⌜X.s = s⌝ $$ [H6 Hv]
  · unfold srvV
    icombine H6 Hv gives %h
    have h := h.2
    simp only [Prod.mk.injEq] at h
    ipureintro; exact h.1
  imod srvOwn_termLb_le γ _ hE3 i X.s t $$ [Hg H1 Ht] with ⟨H1, %hle⟩
  · iframe Hg H1 Ht
  imod Hdcl $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24] with -
  · inext
    ileft
    iexists X
    iunfold durBody
    iframe
  imod Hccl $$ Htok with -
  imodintro
  iframe Hv
  ipureintro; rw [← hx]; exact hle

/-- **The deployment's role law** (`NewRaft`'s premise `roleLaw`, helper lcd): at a store of raft's `state` cell
from `st0` to `st`, the mirror moved and the change's observation pending at the change's term (helper af: at
`Leader`, the term led reached), awaiting an observer (`k = 1`) once synced (raft's registration from the
invariant); a settled observation (`k ≠ 1`) closed; (helper af) at `Leader`, the leader report's token is of the term
led exactly (`ldRec`'s term at least the change's, and at most the crash state's, raft's `srvV` lent). -/
theorem antN_law : (↑antN : CoPset) ⊆ ((⊤ \ ↑github_com.hashicorp.raft.stateN) \ ↑github_com.hashicorp.raft.durN) \ ↑roleRN := by
  unfold antN roleRN github_com.hashicorp.raft.stateN github_com.hashicorp.raft.durN github_com.hashicorp.raft.raftN
  solve_ndisj

theorem epS_masks : (↑antN : CoPset) ⊆ (⊤ \ ↑github_com.hashicorp.raft.stateN) \ ↑roleRN ∧
    (↑antCrN : CoPset) ⊆ ((⊤ \ ↑github_com.hashicorp.raft.stateN) \ ↑roleRN) \ ↑antN ∧
    (↑durN : CoPset) ⊆ (((⊤ \ ↑github_com.hashicorp.raft.stateN) \ ↑roleRN) \ ↑antN) \ ↑antCrN ∧
    (↑gprotN : CoPset) ⊆ ((((⊤ \ ↑github_com.hashicorp.raft.stateN) \ ↑roleRN) \ ↑antN) \ ↑antCrN) \ ↑durN := by
  unfold antN roleRN antCrN github_com.hashicorp.raft.stateN durN github_com.hashicorp.raft.raftN gprotN
  refine ⟨?_, ?_, ?_, ?_⟩ <;> solve_ndisj

theorem ant_roleLaw [sem : go.Semantics] (γ : gprot.GNames) (γn : AntNames) (γr : SID → GName) (γo : GName)
    (γd : RoleD) (rc : RCtx GF) (i : SID) (hel : ElAt rc i γn γ γd) (ac : AntCtx GF) (γa : SID → GName)
    (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (k : Nat) (hik : ac.ids[k]? = some i) (h1 : ac.γ = γn)
    (h2 : ac.γg = γ) :
    inv roleRN (roleSI γn γ γr γo γd rc i) ∗ gprot.Inv γ ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗
      antInv ac ⊢
      roleLaw γ rc i := by
  iintro #⟨Hsi, Hg, Hcr, Hdi, Hinv⟩
  unfold roleLaw
  simp only [hel.role, hel.ready, hel.due]
  isplitl
  · iintro !> %st0 %st %s %hst %hlc ⟨#Harg, Hro, Hrd, Htn⟩
    unfold antRoleS antReadyS antDueS
    icases Hro with ⟨-, Hm⟩
    icases Hrd with ⟨%T0, Hrd⟩
    -- (helper tn) a change to `Leader` is made once synced (its election write seen, `ran`)
    ihave #Hran := obsArg_ran γ i s st $$ Harg
    -- (helper af) and its term is reached
    ihave #Hl := obsArg_leaderIs γ i s st $$ Harg
    ihave Hlb : (|={(⊤ \ ↑stateN) \ ↑durN}=> (⌜st ≠ stLeader⌝ ∨ gprot.termLb γ i s.term : IProp GF)) $$ []
    · icases Hl with (%h | #Hl)
      · imodintro; ileft; ipureintro; exact h
      · imod gprot.leaderIs_termLb γ _ gprotN_law s.term i $$ [Hg Hl] with #Ht
        · iframe Hg Hl
        imodintro; iright; iexact Ht
    imod Hlb with #Hlb
    imod inv_acc_timeless roleRN_law $$ Hsi with ⟨HS, Hclose⟩
    iunfold roleSI at HS
    icases HS with ⟨%r, %opn, %pin, %pk, %lt, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, #Hsr, -,
      Hpv, %hM⟩
    ihave ⟨Hsa, %hsy⟩ := syn_or γd sy (st ≠ stLeader) $$ [Hsa Hran]
    · iframe Hsa
      icases Hran with (%h | #H)
      · ileft; ipureintro; exact h
      · iright; rw [← hel.ran s.term]; iexact H
    icombine Hmi Hm gives %hm
    obtain ⟨-, hm⟩ := hm
    subst hm
    icombine Hp Hrd gives %hp
    obtain ⟨-, hp⟩ := hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hp, -⟩ := hp
    subst hp
    have hR' := rinv_law r m st sy (pkB pk) hM.2.1 hlc
    have hsy' : st = stLeader → 1 ≤ sy := fun h => hsy (fun hn => hn h)
    have hF := ldfresh_law (lt := lt) (if m = st then 2 else if 1 ≤ sy then 1 else 0) s.term hM.2.1 hlc hsy'
    have hfz : ∀ st' q, pk = some (st', true, q) → q = s.term := by
      intro st' q hpk
      subst hpk
      obtain ⟨-, x, hx⟩ := (hM.2.1.2.2.2 st' true rfl).1 rfl
      cases hx
    imod ghostVar_update_halves st (mirN γd) _ _ $$ Hmi Hm with ⟨Hmi, Hm⟩
    imod ghostVar_update_halves ((some (m, st, if m = st then 2 else if 1 ≤ sy then 1 else 0), s.term) : PendV)
      (pndN γd) _ _ $$ Hp Hrd with ⟨Hp, Hrd⟩
    -- (#68 H2b, helper hu: §12.6.2 I1, I2) every store of the role closes the live epoch (raft's half lent, `tnIn`)
    unfold tnIn tnOut
    icases Htn with ⟨Htb, %o, Hpo⟩
    rw [hel.pv o]
    -- (#68 H2b, helper hx: §12.8.d K3) a store of a role but `Candidate` takes the TimeoutNow token back (`false`)
    ihave Htb : (|==> ((⌜st = stCandidate⌝ ∨ xfStA γn i false) ∗ pvPart γn i r m pk)) $$ [Htb Hpv]
    · icases Htb with (%h | ⟨%b, Hb⟩)
      · imodintro; iframe Hpv; ileft; ipureintro; exact h
      · rw [hel.tn b]
        imod pvPart_xfOff γn i r m pk b $$ [Hb Hpv] with ⟨Hb, Hpv⟩
        · iframe
        imodintro; iframe Hpv; iright; iexact Hb
    imod Htb with ⟨Htb, Hpv⟩
    imod ant_epAcc ac γn h1 k i hik _ antN_law $$ Hinv with ⟨%d, Hep, Hecl⟩
    ihave Hc3 : (|==> (pvStA γn i none ∗ pvPart γn i r st pk ∗ epN γn i d ∗ (⌜st = stCandidate⌝ ∨ xfStA γn i false)))
      $$ [Hpo Hpv Hep Htb]
    · icases Htb with (%h | Hb)
      · imod pv_close3 γn i r m st pk o d iprop(True) (xfQ_pure γn i m st pk (fun _ hx => by subst h; exact xRel_cand hx))
          $$ [Hpo Hpv Hep] with ⟨Hpo, Hpv, Hep, -⟩
        · iframe
        imodintro; iframe; ileft; ipureintro; exact h
      · imod pv_close3 γn i r m st pk o d (xfStA γn i false) (xfQ_false γn i m st pk) $$ [Hpo Hpv Hep Hb]
          with ⟨Hpo, Hpv, Hep, Hb⟩
        · iframe
        imodintro; iframe
    imod Hc3 with ⟨Hpo, Hpv, Hep, Htb⟩
    imod Hecl $$ Hep with -
    ihave #Hk : obsDueOk rc false (if m = st then 2 else if 1 ≤ sy then 1 else 0) $$ []
    · unfold obsDueOk
      iintro %hk1
      icases Hsr with (%h0 | #Hreg)
      · exfalso
        split at hk1
        · omega
        · rw [if_neg (by omega)] at hk1; omega
      · iexact Hreg
    ihave #Hc1 : (⌜∀ x k'', (some (m, st, if m = st then 2 else if 1 ≤ sy then 1 else 0) : PendObs) ≠
        some (x, stLeader, k'')⌝ ∨ gprot.termLb γ i s.term : IProp GF) $$ []
    · icases Hlb with (%h | #Ht)
      · ileft; ipureintro; intro x k'' e
        exact h (Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2).1
      · iright; iexact Ht
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hpv] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, st, some (m, st, if m = st then 2 else if 1 ≤ sy then 1 else 0),
        s.term, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
      isplitr
      · iexact Hc1
      ipureintro; exact ⟨hM.1, hR', hfz, hF⟩
    imodintro
    isplitl [Hm]
    · iframe Hm
      ipureintro
      rcases hst with h | h | h <;> subst h
      all_goals first | (unfold stFollower; word) | (unfold stCandidate; word) | (unfold stLeader; word)
    -- (#68 H2b, helper hk: X1) the TimeoutNow token, unused yet (`True`); (helper hu) the epoch closed
    isplitl [Htb Hpo]
    · rw [hel.pv none]
      iframe Hpo
      icases Htb with (%h | Hb)
      · ileft; ipureintro; exact h
      · iright; rw [hel.tn false]; iexact Hb
    iexists (if m = st then 2 else if 1 ≤ sy then 1 else 0)
    isplitl [Hrd]
    · iexists m; iframe Hrd
      ileft; ipureintro
      by_cases hl : st = stLeader
      · right
        have hc := hlc hl
        have hne : m ≠ st := by rw [hc, hl]; unfold stCandidate stLeader; decide
        rw [if_neg hne, if_pos (hsy (fun h => h hl))]
      · exact Or.inl hl
    iframe Hk
    ipureintro
    intro he; rw [if_pos he]; decide
  isplitl
  · iintro !> %st %k %s %hk Hdue Hv
    unfold antDueS antReadyS
    icases Hdue with ⟨%st0, Hd, #Hld⟩
    imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
    iunfold roleSI at HS
    icases HS with ⟨%r, %opn, %pin, %pk, %lt, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, -,
      Hpv, %hM⟩
    icombine Hp Hd gives %hp
    obtain ⟨-, hp⟩ := hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hp, hpt⟩ := hp
    subst hp; subst pt
    have hR' := rinv_back r m sy (pkB pk) st0 st k hk hM.2.1
    imod ghostVar_update_halves ((none, s.term) : PendV) (pndN γd) _ _ $$ Hp Hd with ⟨Hp, Hd⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, m, none, s.term, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
      isplitr
      · ileft; ipureintro; intro x k' e; cases e
      ipureintro; exact ⟨hM.1, hR', hM.2.2.1, fun ⟨_, h⟩ => (nomatch h)⟩
    -- (helper tn) settled at `Leader`: the leader report's token; (helper af) of the term led exactly
    unfold ledIf srvVIf ldRec ldAt
    icases Hld with (%h | ⟨%T', ⟨#Htk, #Ht⟩, %hle⟩)
    · imodintro
      isplitl [Hd]
      · iexists s.term; iexact Hd
      iframe Hv
      ileft; ipureintro; rcases h with h | h
      · exact h
      · exact absurd h hk
    · icases Hv with (%hn | Hv)
      · imodintro
        isplitl [Hd]
        · iexists s.term; iexact Hd
        isplitr
        · ileft; ipureintro; exact hn
        ileft; ipureintro; exact hn
      · imod ant_srvVLe γ rc i s T' ⊤ srvV_masks.1 srvV_masks.2.1 srvV_masks.2.2
          $$ [Hcr Hdi Hg Hv Ht] with ⟨Hv, %hle'⟩
        · iframe Hcr Hdi Hg Hv Ht
        have he : T' = s.term := by omega
        subst he
        imodintro
        isplitl [Hd]
        · iexists s.term; iexact Hd
        isplitl [Hv]
        · iright; iexact Hv
        iright; rw [hel.led s.term]; iexact Htk
  -- (#68 H2b, helper hu: §12.6.2 O1-O3) the pre-election open law: the previous epoch closed, the next opened against
  -- the node's stores (raft's state `s`, through the crash state)
  · unfold pvOpen
    simp only [hel.role, hel.pv, hel.rd]
    iintro !> %s %o Hsv Hrw Hro Hpo
    unfold antRoleS
    icases Hro with ⟨>%hst, >Hm⟩
    imod inv_acc_timeless roleRN_stateN $$ Hsi with ⟨HS, Hclose⟩
    iunfold roleSI at HS
    icases HS with ⟨%r, %opn, %pin, %pk, %lt, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
      Hpv, %hM⟩
    icombine Hmi Hm gives %hm
    obtain ⟨-, hm⟩ := hm
    subst hm
    imod ant_epAccS ac γn γ h1 h2 γa hlk k i hik rc s _ epS_masks.1 epS_masks.2.1 epS_masks.2.2.1 epS_masks.2.2.2
      $$ [Hinv Hcr Hdi Hg Hsv] with ⟨Hsv, %d, %hd, Hep, Hecl⟩
    · iframe Hinv Hcr Hdi Hg Hsv
    imod pv_open3 γn i r pk o d s hd $$ [Hpo Hpv Hep] with ⟨%e, Hpo, Hpv, Hep, #Hrd⟩
    · iframe
    imod Hecl $$ Hep with -
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, stCandidate, p, pt, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv
      isplitr
      · iexact Hc1
      ipureintro; exact hM
    imodintro
    iexists e
    iframe Hsv Hrw Hpo Hrd
    inext
    iframe Hm
    ipureintro; exact hst


theorem roleNameV_0 : roleNameV 0 = follower := rfl
theorem roleNameV_1 : roleNameV 1 = candidate := rfl
theorem roleNameV_2 : roleNameV 2 = leader := rfl

/-- **A follower or candidate role report** (`roleStep1`'s report branch, `old ≠ role`): from any view, the
role reported `old` (`roleMu`'s quarter), the reporter's `K` and its update of the role reported (`hset`: a sync's
`roleSI_setSync`, an observer's `roleSI_setObs`), the node's readiness (`Tok.ready`) and raft's invariant, the
report (`sim_roleOther`). -/
theorem antV_roleOther (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64) (old role : Str) (hrole : role = follower ∨ role = candidate)
    (K K' : IProp GF)
    (hset : ∀ a : Str, K ∗ roleG γr i a ∗ roleQ γr i old ⊢ |={⊤}=> K' ∗ roleG γr i role ∗ roleQ γr i role)
    (Q : Nat → IProp GF) (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗
      roleQ γr i old ∗ K ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ roleQ γr i role -∗ K' ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) (evRoleV role) r Q := by
  have hnl : role ≠ leader := by
    rcases hrole with h | h <;> subst h <;> decide
  have hC : RepAcc ac γr i (evRoleV role) (fun v => roleV v role)
      iprop(roleQ γr i old ∗ K ∗ tokF ac.γ (.ready (nameOf i)) ∗ gprot.Inv ac.γg)
      (fun v => iprop(⌜(roleV v role).ann = none⌝ ∗ roleG γr i (roleV v role).role ∗
        tokSet ac.γ (viewToks i (roleV v role)) ∗ (roleQ γr i role ∗ K'))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hold, HK, #Hrd, #Hg⟩
    imod hset v.role $$ [HK Hrole Hold] with ⟨HK, Hrole, Hold⟩
    · iframe HK Hrole Hold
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
    iframe Hrole Hold HK
    isplitr
    · ipureintro; exact hann
    iapply tokSet_sub ac.γ _ _ (viewToks_sub i v (roleV v role) hnl rfl)
    iexact Hvt
  iintro ⟨#Hinv, #Hg, #Hrd, Hold, HK, Hk⟩
  iapply antV_reportKeep ac hs hL hE' γa γr k i hik hk (evRoleV role) (fun v => roleV v role)
    (by show go!"role" ≠ go!"boot"; decide) _ iprop(roleQ γr i role ∗ K') hC r hfit Q
  iframe Hinv Hg Hold HK Hrd
  iintro %r' HR ⟨Hro, HK⟩
  iapply Hk $$ HR Hro HK

/-! ## A write's role (helper rl)

Raft's window of a write of the step `p` at the state `s` holds a quarter of its role at `st`, the role the write is
made in (`winRoleOk`, per kind: an adoption as a follower, an election as a candidate, a leader's append as the
leader, a follower's append or truncation not as the leader). The writer's sync deposits the quarter
(`ant_syncDep`), its report withdraws it (`roleSI_withdraw`): the role reported at the report is the window's, so
it satisfies the Sim laws' role premises (`roleOkV`). -/

/-- **The role reported a write of `p` at `s` is made in**, as the Sim laws' role premises need it
(`sim_stableSetAdopt`: follower; `sim_stableSetElect`: candidate; `sim_logStoreLeader`: leader; the follower's
append and truncation: not leader). -/
def roleOkV (s : SState) : Pend → Str → Prop
  | .term (.set t), r => s.term < t → r = follower
  | .term .elect, r => r = candidate
  | .app _, r => r = leader
  | .cfg _ _ _, r => r = leader
  | .fstore _ _ _ _ _ _ _, r => r ≠ leader
  | .trunc _ _ _ _ _ _, r => r ≠ leader
  | _, _ => True

theorem roleNameV_leader {n : Nat} (h : roleNameV n = leader) : n = 2 := by
  unfold roleNameV at h
  split at h
  · exact absurd h (by decide)
  split at h
  · exact absurd h (by decide)
  split at h
  · assumption
  split at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The role a write is made in, as reported. -/
theorem roleOkV_of (s : SState) (p : Pend) (st : w32) (h : winRoleOk s p st) :
    roleOkV s p (roleNameV (uint.nat st)) := by
  rcases p with es | ⟨e, k, p⟩ | ⟨prev, pt, ents, lci, j, snd⟩ | ⟨prev, pt, ents, lci, j, lc, snd⟩ | d |
    ⟨c, li, lt⟩ | (t | _)
  all_goals simp only [winRoleOk] at h
  all_goals simp only [roleOkV]
  · subst h; rfl
  · subst h; rfl
  · intro hl; apply h; have := roleNameV_leader hl; unfold stLeader; word
  · intro hl; apply h; have := roleNameV_leader hl; unfold stLeader; word
  · intro hlt; rw [h hlt]; rfl
  · subst h; rfl

/-- (#68 H2b, helper ha) **A write's window, its pending-write half replaced by `X`** (`winRes` is `X := pwWin`): a writer
that deposited its window's second quarter carries the window as `X :=` the first quarter until its arm, which reads
the deposit's receipt (design (b), row K2). -/
def winResXE (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (X E : IProp GF) : IProp GF :=
  iprop(X ∗ srvVPq rc s none (pendDp p) ∗ (∃ (D : StableAbs) (g : w64), stVq rc D g ∗ ⌜winPure s D g p⌝) ∗
    pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p⌝ ∗ winRole rc s p ∗ E ∗
    winFlight rc.hk i s p)

/-- (helper hu: §12.6.2.A T2) `winResXE` with the election's justification (`winElect`) in its place: the window as
raft lends it; an election's report takes `winElect` apart (its epoch token kept by the reporter, `ant_stBody`). -/
abbrev winResX (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (X : IProp GF) : IProp GF :=
  winResXE γ rc i s p X (winElect γ rc i s p)

theorem winRes_X (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) :
    winRes γ rc i s p = winResX γ rc i s p (pwWin rc i p) := rfl

/-- **A write's window, its role quarter apart** (any write but a discard): the quarter of raft's role at the role
the write is made in, and the rest of the window. -/
theorem winRes_roleX (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (X : IProp GF) {E : IProp GF}
    (hp : ∀ d, p ≠ .discard d) :
    winResXE γ rc i s p X E ⊢ ∃ st : w32, roleW rc st ∗ ⌜winRoleOk s p st⌝ ∗ (roleW rc st -∗ winResXE γ rc i s p X E) := by
  unfold winResXE winRole
  iintro ⟨H1, H2, H3, H4, H5, H6, (⟨%st, Hw, %hst⟩ | %hd), H8, H9⟩
  · iexists st
    iframe Hw
    isplitr
    · ipureintro; exact hst
    iintro Hw
    iframe
    ileft; iexists st; iframe Hw; ipureintro; exact hst
  · obtain ⟨d, hd⟩ := hd
    exact absurd hd (hp d)

theorem winRes_role (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (hp : ∀ d, p ≠ .discard d) :
    winRes γ rc i s p ⊢ ∃ st : w32, roleW rc st ∗ ⌜winRoleOk s p st⌝ ∗ (roleW rc st -∗ winRes γ rc i s p) := by
  rw [winRes_X]; exact winRes_roleX γ rc i s p _ hp

/-- **A write's report withdraws its deposit** (`roleSI_withdraw`): the window whole again, and the role reported
`a` (the report state's half) is the one the write is made in (`roleOkV`: the Sim law's role premise). -/
theorem ant_winWithdrawX (γr : SID → GName) (γo : GName) (γd : RoleD) (γn : AntNames) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (p : Pend) (X : IProp GF) {E : IProp GF} (st : w32) (hst : winRoleOk s p st) (a : Str) :
    inv roleRN (roleSI γn γ γr γo γd rc i) ∗ depTok γd st ∗ (roleW rc st -∗ winResXE γ rc i s p X E) ∗ roleG γr i a ⊢
      |={⊤}=> winResXE γ rc i s p X E ∗ roleG γr i a ∗ ⌜roleOkV s p a⌝ ∗ synW γd := by
  iintro ⟨#Hsi, Hd, Hcl, Hg⟩
  imod roleSI_withdraw γn γ γr γo γd rc i a st $$ [Hd Hg] with ⟨Hw, Hg, %ha, #Hsw⟩
  · iframe Hsi Hd Hg
  imodintro
  iframe Hg Hsw
  isplitl [Hcl Hw]
  · iapply Hcl $$ Hw
  ipureintro; rw [ha]; exact roleOkV_of s p st hst

theorem ant_winWithdraw (γr : SID → GName) (γo : GName) (γd : RoleD) (γn : AntNames) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (p : Pend) (st : w32) (hst : winRoleOk s p st) (a : Str) :
    inv roleRN (roleSI γn γ γr γo γd rc i) ∗ depTok γd st ∗ (roleW rc st -∗ winRes γ rc i s p) ∗ roleG γr i a ⊢
      |={⊤}=> winRes γ rc i s p ∗ roleG γr i a ∗ ⌜roleOkV s p a⌝ ∗ synW γd := by
  rw [winRes_X]; exact ant_winWithdrawX γr γo γd γn γ rc i s p _ st hst a

end defs


end HraftAnt
end EtcdGrove
end Perennial
