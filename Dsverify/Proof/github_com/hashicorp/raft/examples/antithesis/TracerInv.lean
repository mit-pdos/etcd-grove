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
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, %hn, Hcs⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  imod ant_durPeek ac.γg rc i (E \ ↑antN) hE1 hE2 hE3 R Φ hR (M i) $$ [Hc Hd Hg HR Hq]
    with ⟨HR, Hq, %Y, %hpk⟩
  · iframe Hc Hd Hg HR Hq
  ihave HM := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M j)) %(fun _ _ => rfl) Hq
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hcs]
  · unfold nodeAt nodeInv viewH
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hcs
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
  (pk ≠ none → 1 ≤ sy) ∧ (1 ≤ sy → pk = none → REq r m p) ∧ (∀ st f, pk = some (st, f) → PWin st f m p)

/-- (helper af) **The leader report's freshness**: a change to `Leader` awaiting its observer, the role reported
`leader` and no unfrozen sync in its window: the last leader report was made at a term at least the change's. -/
def LdFresh (r : Str) (p : PendObs) (pk : Option (w32 × Bool × Nat)) (pt lt : Nat) : Prop :=
  (∃ x, p = some (x, stLeader, 1)) → r = leader → (∀ st q, pk ≠ some (st, false, q)) → pt ≤ lt

/-- **The role invariant of node `i`** (helper rp; helper lcd): its quarter of the role reported `r`; its half of
the sync record `(opn, pin, pk, lt)` (the other is `roleMu`'s); the deposits `M` (deposit `j` of raft's role quarter at
a role `s`, as a number), all at `pin`, open, below the next key `kc`, with the role reported `pin`'s, made once
synced; its halves of the mirror `m` and the pending observation `p` (helper af: with its term `pt`); the synced flag
`sy`, with raft's observer registration once set; `RInv`. (Helper af) A pending change to `Leader` has its term
reached (`termLb`); a frozen sync's read recorded that term; `LdFresh`. -/
def roleSI (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ (r : Str) (opn : Bool) (pin : w32) (pk : Option (w32 × Bool × Nat)) (lt kc : Nat) (M : GMap Nat Nat)
      (m : w32) (p : PendObs) (pt sy : Nat),
    roleQ γr i r ∗ ghostVar γo (1 : Qp).half ((opn, pin, pk, lt) : SyncRec) ∗ ghostMapAuth (depN γd) 1 M ∗
    ([∗map] _j ↦ s ∈ M, ∃ st : w32, roleW rc st ∗ ⌜uint.nat st = s⌝) ∗
    ghostVar (mirN γd) (1 : Qp).half m ∗ ghostVar (pndN γd) (1 : Qp).half ((p, pt) : PendV) ∗
    monoNatAuthOwn (synN γd) 1 sy ∗ (⌜sy = 0⌝ ∨ obsRegW rc) ∗
    (⌜∀ x k, p ≠ some (x, stLeader, k)⌝ ∨ gprot.termLb γg i pt) ∗
    ⌜(∀ j s, M.lookup j = some s → j < kc ∧ opn = true ∧ s = uint.nat pin ∧ r = roleNameV (uint.nat pin) ∧ 1 ≤ sy) ∧
      RInv r m p sy (pkB pk) ∧ (∀ st q, pk = some (st, true, q) → q = pt) ∧ LdFresh r p pk pt lt⌝)

instance roleSI_timeless γg γr γo γd rc i : Timeless (roleSI (GF := GF) γg γr γo γd rc i) := by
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

/-- (helper lcd) The election hooks of raft's context `rc` at server `i` are the deployment's, at `i`'s names. -/
structure ElAt (rc : RCtx GF) (i : SID) (γ : AntNames) (γg : GNames) (γd : RoleD) : Prop where
  role : ∀ st, rc.hk.elect.role i st = antRoleS γd st
  ready : rc.hk.elect.ready i = antReadyS γd
  due : ∀ st k T, rc.hk.elect.due i st k T = antDueS γ γg i γd st k T
  ran : ∀ T, rc.hk.elect.ran i T = synW γd
  led : ∀ T : Nat, rc.hk.elect.led i T = tokF γ (.leader (nameOf i) (T : Int))
  /-- (#68 H2b, helper hk: X1) the TimeoutNow token is not used yet (`True`, the default): the client's grant comes
  with the tracer fixes (notes §12.3, §12.5). -/
  tn : ∀ b : Bool, rc.hk.elect.tnSt i b = iprop(True)
  /-- (#68 H2b, helper hr: P5) the pre-election epochs are not used yet (`True`, the defaults): the client's real epochs
  are the next part (notes §12.6.1, P5d-e, G2). -/
  pv : ∀ o : Option (Nat × Nat × Nat × Nat), rc.hk.elect.pvSt i o = iprop(True)
  rd : ∀ e T li lt : Nat, rc.hk.elect.pvRd i e T li lt = iprop(True)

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
  refine ⟨⟨fun st0 st' k hp => ?_, fun _ => by omega, fun _ h => (nomatch h), fun s f hpk => ?_⟩, ?_⟩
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
    obtain ⟨hn, hs⟩ := h3 (hL rfl) rfl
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
  rcases (h3 hsy rfl).2 st0 stLeader k hp with h | ⟨-, h⟩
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
  · have := (h3 (hsy e) rfl).1 rfl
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
theorem roleSI_intro (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) :
    roleQ γr i follower ∗ ghostVar γo (1 : Qp).half ((false, (0 : w32), none, 0) : SyncRec) ∗
      ghostMapAuth (depN γd) 1 (∅ : GMap Nat Nat) ∗ ghostVar (mirN γd) (1 : Qp).half stFollower ∗
      ghostVar (pndN γd) (1 : Qp).half ((none, 0) : PendV) ∗ monoNatAuthOwn (synN γd) 1 0 ⊢
      roleSI γg γr γo γd rc i := by
  iintro ⟨Hq, Ho, Hd, Hm, Hp, Hs⟩
  unfold roleSI
  iexists follower, false, (0 : w32), none, 0, 0, (∅ : GMap Nat Nat), stFollower, none, 0, 0
  iframe Hq Ho Hd Hm Hp Hs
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
theorem roleSI_peek (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn0 : Bool)
    (pin0 : w32) (lt : Nat) (old : Str) (st : w32) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ roleQ γr i old ∗
      ghostVar γo (1 : Qp).half ((opn0, pin0, none, lt) : SyncRec) ∗
      ghostVar rc.dur.role (1 : Qp).half.half st ∗ ghostVar (mirN γd) (1 : Qp).half st ∗ obsRegW rc ∗
      (⌜st ≠ stLeader⌝ ∨ synW γd) ⊢
    |={⊤ \ ↑github_com.hashicorp.raft.stateN}=> roleQ γr i old ∗ ghostVar rc.dur.role (1 : Qp).half.half st ∗
      ghostVar (mirN γd) (1 : Qp).half st ∗ synW γd ∗
      ∃ (opn : Bool) (pin : w32) (f : Bool) (q : Nat),
        ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt) : SyncRec) ∗
        ⌜(opn = true → pin = st) ∧ (st = stLeader → old ≠ leader → f = true ∧ old = candidate)⌝ := by
  iintro ⟨#Hsi, Hq, Hx, Hc, Hm, #Hreg, Hsy⟩
  imod inv_acc_timeless roleRN_stateN $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    %hM⟩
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
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa] with -
    · unfold roleSI roleQ
      iexists r, opn, st', some (st', pendK1 st' p, pt), lt, kc, M, st', p, pt, max sy 1
      iframe Hr Ho HM Hw Hmi Hp Hsa
      isplitr
      · iright; iexact Hreg
      isplitr
      · iexact Hc1
      ipureintro
      refine ⟨fun j s h => ?_, hR', hq st', ldfresh_peek _ _ _ hF⟩
      obtain ⟨a, b, c, d, -⟩ := hdep j s h
      exact ⟨a, b, c, d, by omega⟩
    imodintro
    iframe Hq Hc Hm Hsw
    iexists opn, st', pendK1 st' p, pt
    iframe Hx
    ipureintro
    exact ⟨fun _ => rfl, hlead⟩
  · imod ghostVar_update_halves ((false, pin, some (m, pendK1 m p, pt), lt) : SyncRec) γo _ _ $$ Ho Hx
      with ⟨Ho, Hx⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa] with -
    · unfold roleSI roleQ
      iexists r, false, pin, some (m, pendK1 m p, pt), lt, kc, M, m, p, pt, max sy 1
      iframe Hr Ho HM Hw Hmi Hp Hsa
      isplitr
      · iright; iexact Hreg
      isplitr
      · iexact Hc1
      ipureintro
      exact ⟨fun j' s' hj' => absurd ⟨j', s', hj'⟩ hne, hR', hq m, ldfresh_peek _ _ _ hF⟩
    imodintro
    iframe Hq Hc Hm Hsw
    iexists false, pin, pendK1 m p, pt
    iframe Hx
    ipureintro
    exact ⟨fun h => (nomatch h), hlead⟩

/-- (helper lcd) **A sync's leader pin**: a sync in its window at a frozen read of `st` (`f`) knows the mirror is
still at `st`; (helper af) at `Leader`, the term reached is the pending change's (the read's `q`). -/
theorem roleSI_frozen (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st m' : w32) (q lt : Nat) (E : CoPset) (hE : ↑roleRN ⊆ E) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, some (st, true, q), lt) : SyncRec) ∗
      ghostVar (mirN γd) (1 : Qp).half m' ⊢
    |={E}=> ghostVar γo (1 : Qp).half ((opn, pin, some (st, true, q), lt) : SyncRec) ∗
      ghostVar (mirN γd) (1 : Qp).half m' ∗ ⌜m' = st⌝ ∗ (⌜st ≠ stLeader⌝ ∨ gprot.termLb γg i q) := by
  iintro ⟨#Hsi, Hx, Hm⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
  · unfold roleSI
    iexists r, opn, pin, some (st, true, q), lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
    isplitr
    · iexact Hc1
    ipureintro; exact hM
  imodintro
  iframe Hx Hm Hlb
  ipureintro; exact hms

/-- (helper lcd) **A sync's report** (its window closed): the role reported moved to the role read `st`, the sync
record out of the window; (helper af) the last leader report's term `lt'`, at least a frozen leader read's `q`. -/
theorem roleSI_setSync (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID)
    (opn : Bool) (pin st : w32) (f : Bool) (q lt lt' : Nat) (a b : Str) (hp : opn = true → pin = st)
    (hl : f = true → st = stLeader → q ≤ lt') :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt) : SyncRec) ∗
      roleG γr i a ∗ roleQ γr i b ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗ roleG γr i (roleNameV (uint.nat st)) ∗
      roleQ γr i (roleNameV (uint.nat st)) := by
  iintro ⟨#Hsi, Hx, Hg, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  obtain ⟨hR', -⟩ := rinv_setSync r m p sy st f hM.2.1
  have hF := ldfresh_close (lt' := lt') st f q hM.2.1 (fun hf => hM.2.2.1 st q (by rw [hf])) hl
  imod role3_update γr i a b r (roleNameV (uint.nat st)) _ $$ [Hg Hq Hr] with ⟨-, Hg, Hq, Hr⟩
  · iframe
  imod ghostVar_update_halves ((opn, pin, none, lt') : SyncRec) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
  · unfold roleSI
    iexists roleNameV (uint.nat st), opn, pin, none, lt', kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
    isplitr
    · iexact Hc1
    ipureintro
    exact ⟨depFacts_set M kc opn pin r _ sy hM.1 (fun h => by rw [hp h]), hR', fun _ _ h => (nomatch h), hF⟩
  imodintro
  iframe

/-- (helper lcd) **A sync that reports nothing** (the role reported already the role read): its window closed. -/
theorem roleSI_close (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st : w32) (f : Bool) (q lt : Nat) (old : Str) (h : old = roleNameV (uint.nat st)) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt) : SyncRec) ∗
      roleQ γr i old ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleQ γr i old := by
  iintro ⟨#Hsi, Hx, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
  · unfold roleSI roleQ
    iexists roleNameV (uint.nat st), opn, pin, none, lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
    isplitr
    · iexact Hc1
    ipureintro; exact ⟨hM.1, hR', fun _ _ h => (nomatch h), hF⟩
  imodintro
  iframe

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
theorem roleSI_setObs (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st st0 : w32) (k T lt lt' : Nat) (a b : Str) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleW rc st ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗ roleG γr i a ∗ roleQ γr i b ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗ roleW rc st ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, 2), T) : PendV) ∗ roleG γr i (roleNameV (uint.nat st)) ∗
      roleQ γr i (roleNameV (uint.nat st)) := by
  iintro ⟨#Hsi, Hx, Hst, Hd, Hg, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
  · unfold roleSI
    iexists roleNameV (uint.nat st), opn, pin, none, lt', kc, M, m, some (st0, st, 2), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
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
theorem roleSI_obsDone (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st st0 : w32) (k T lt : Nat) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗ roleQ γr i (roleNameV (uint.nat st)) ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, 2), T) : PendV) ∗ roleQ γr i (roleNameV (uint.nat st)) ∗
      ⌜st = stLeader → k = 1 → T ≤ lt⌝ := by
  iintro ⟨#Hsi, Hx, Hd, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
  · unfold roleSI roleQ
    iexists roleNameV (uint.nat st), opn, pin, none, lt, kc, M, m, some (st0, st, 2), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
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
theorem roleSI_obsLead (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st0 : w32) (k T lt : Nat) (old : Str) (hold : old ≠ leader) (E : CoPset) (hE : ↑roleRN ⊆ E) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, stLeader, k), T) : PendV) ∗ roleQ γr i old ∗ synW γd ⊢
    |={E}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, stLeader, k), T) : PendV) ∗ roleQ γr i old ∗
      ⌜old = candidate⌝ ∗ gprot.termLb γg i T := by
  iintro ⟨#Hsi, Hx, Hd, Hq, #Hsw⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
  · unfold roleSI roleQ
    iexists r, opn, pin, none, lt, kc, M, m, some (st0, stLeader, k), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
    isplitr
    · iexact Hc1
    ipureintro; exact hM
  imodintro
  iframe Hx Hd Hq Hlb
  ipureintro; exact hc

/-- **A deposit** (a writer's sync, its role reported `st`'s, synced): raft's role quarter `roleW rc st` into the
invariant, the sync record open at `st`; the depositor's token back. -/
theorem roleSI_deposit (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (old : Str) (opn : Bool)
    (pin st : w32) (lt : Nat) (hp : opn = true → pin = st) (h : old = roleNameV (uint.nat st)) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ roleQ γr i old ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      roleW rc st ∗ synW γd ⊢
      |={⊤}=> roleQ γr i old ∗ ghostVar γo (1 : Qp).half ((true, st, none, lt) : SyncRec) ∗ depTok γd st := by
  iintro ⟨#Hsi, Hq, Hx, Hst, #Hsw⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr,
    #Hc1, %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hst Hmi Hp Hsa Hsr] with -
  · unfold roleSI roleQ
    iexists r, true, st, none, lt, kc + 1, M.insert kc (uint.nat st), m, p, pt, sy
    iframe Hr Ho HM Hmi Hp Hsa Hsr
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
theorem roleSI_withdraw (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (a : Str) (st : w32) :
    inv roleRN (roleSI γg γr γo γd rc i) ∗ depTok γd st ∗ roleG γr i a ⊢
      |={⊤}=> roleW rc st ∗ roleG γr i a ∗ ⌜a = roleNameV (uint.nat st)⌝ ∗ synW γd := by
  iintro ⟨#Hsi, Htok, Hg⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr,
    #Hc1, %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
  · unfold roleSI roleQ
    iexists a, opn, st', pk, lt0, kc, M.delete j, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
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
theorem ant_roleLaw [sem : go.Semantics] (γ : gprot.GNames) (γn : AntNames) (γr : SID → GName) (γo : GName)
    (γd : RoleD) (rc : RCtx GF) (i : SID) (hel : ElAt rc i γn γ γd) :
    inv roleRN (roleSI γ γr γo γd rc i) ∗ gprot.Inv γ ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ⊢
      roleLaw γ rc i := by
  iintro #⟨Hsi, Hg, Hcr, Hdi⟩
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
      %hM⟩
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
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, st, some (m, st, if m = st then 2 else if 1 ≤ sy then 1 else 0),
        s.term, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
      isplitr
      · iexact Hc1
      ipureintro; exact ⟨hM.1, hR', hfz, hF⟩
    imodintro
    isplitl [Hm]
    · iframe Hm
      ipureintro
      rcases hst with h | h | h <;> subst h
      all_goals first | (unfold stFollower; word) | (unfold stCandidate; word) | (unfold stLeader; word)
    -- (#68 H2b, helper hk: X1) the TimeoutNow token, unused yet (`True`)
    isplitl [Htn]
    · unfold tnIn tnOut
      icases Htn with ⟨(%h | -), -⟩
      · isplitr; · ileft; ipureintro; exact h
        rw [hel.pv none]; itrivial
      · isplitr; · iright; rw [hel.tn false]; itrivial
        rw [hel.pv none]; itrivial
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
      %hM⟩
    icombine Hp Hd gives %hp
    obtain ⟨-, hp⟩ := hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hp, hpt⟩ := hp
    subst hp; subst pt
    have hR' := rinv_back r m sy (pkB pk) st0 st k hk hM.2.1
    imod ghostVar_update_halves ((none, s.term) : PendV) (pndN γd) _ _ $$ Hp Hd with ⟨Hp, Hd⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, m, none, s.term, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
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
  -- (#68 H2b, helper hr: P5b) the pre-election open law, the epochs unused yet (`True`)
  · iapply pvOpen_true γ rc i hel.pv hel.rd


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
def winResX (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (X : IProp GF) : IProp GF :=
  iprop(X ∗ srvVPq rc s none (pendDp p) ∗ (∃ (D : StableAbs) (g : w64), stVq rc D g ∗ ⌜winPure s D g p⌝) ∗
    pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p⌝ ∗ winRole rc s p ∗ winElect γ rc i s p ∗
    winFlight rc.hk i s p)

theorem winRes_X (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) :
    winRes γ rc i s p = winResX γ rc i s p (pwWin rc i p) := rfl

/-- **A write's window, its role quarter apart** (any write but a discard): the quarter of raft's role at the role
the write is made in, and the rest of the window. -/
theorem winRes_roleX (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (X : IProp GF)
    (hp : ∀ d, p ≠ .discard d) :
    winResX γ rc i s p X ⊢ ∃ st : w32, roleW rc st ∗ ⌜winRoleOk s p st⌝ ∗ (roleW rc st -∗ winResX γ rc i s p X) := by
  unfold winResX winRole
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
theorem ant_winWithdrawX (γr : SID → GName) (γo : GName) (γd : RoleD) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (p : Pend) (X : IProp GF) (st : w32) (hst : winRoleOk s p st) (a : Str) :
    inv roleRN (roleSI γ γr γo γd rc i) ∗ depTok γd st ∗ (roleW rc st -∗ winResX γ rc i s p X) ∗ roleG γr i a ⊢
      |={⊤}=> winResX γ rc i s p X ∗ roleG γr i a ∗ ⌜roleOkV s p a⌝ ∗ synW γd := by
  iintro ⟨#Hsi, Hd, Hcl, Hg⟩
  imod roleSI_withdraw γ γr γo γd rc i a st $$ [Hd Hg] with ⟨Hw, Hg, %ha, #Hsw⟩
  · iframe Hsi Hd Hg
  imodintro
  iframe Hg Hsw
  isplitl [Hcl Hw]
  · iapply Hcl $$ Hw
  ipureintro; rw [ha]; exact roleOkV_of s p st hst

theorem ant_winWithdraw (γr : SID → GName) (γo : GName) (γd : RoleD) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (p : Pend) (st : w32) (hst : winRoleOk s p st) (a : Str) :
    inv roleRN (roleSI γ γr γo γd rc i) ∗ depTok γd st ∗ (roleW rc st -∗ winRes γ rc i s p) ∗ roleG γr i a ⊢
      |={⊤}=> winRes γ rc i s p ∗ roleG γr i a ∗ ⌜roleOkV s p a⌝ ∗ synW γd := by
  rw [winRes_X]; exact ant_winWithdrawX γr γo γd γ rc i s p _ st hst a

end defs


end HraftAnt
end EtcdGrove
end Perennial
