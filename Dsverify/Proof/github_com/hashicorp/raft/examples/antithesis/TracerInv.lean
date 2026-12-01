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
    vfH ac.γ i v.flight ∗ xvH ac.γ i (v.xfer, v.tnIn))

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
        vfH ac.γ i v.flight -∗ xvH ac.γ i (v.xfer, v.tnIn) -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iunfold emitStep
  rw [show (antSCV ac γa γr k i).R r = antRV ac γa γr i r from rfl]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, %ht1, #Hvt, Happ, Hvf, Hxv⟩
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
  iapply Hk $$ %(r + 1) %v %((atNode (nameOf i) ev, f v, nt, c) : RegV) Hreg [] Hidle Hrs Harm Happ [] Hvf Hxv [HPost Hout]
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
        vfH ac.γ i v.flight -∗ xvH ac.γ i (v.xfer, v.tnIn) -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  exact antV_reportL ac hs hL hE' γa γr k i hik hk ev f hboot P Post (repAccL_of ac γr i ev f P Post hC) r hfit Q

/-- (#68 H2b, helper ib: §12.8.f M-1..M-7) **A report that keeps the view's facts and moves the mirror** (`antV_reportL`
whose `Post` gives the role reported, the tokens and no write announced at `f v`): the continuation gets the mirror's
report-state half at the old view's `(xfer, tnIn)` and the report state back once given that half at `f v`'s. -/
theorem antV_reportKeepLX (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF)
    (Post : IProp GF)
    (hC : RepAccL ac γr i ev f P
      (fun v => iprop(⌜(f v).ann = none⌝ ∗ roleG γr i (f v).role ∗ tokSet ac.γ (viewToks i (f v)) ∗ Post)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF)
    (hap : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hfl : ∀ v, (f v).flight = v.flight := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗
      (∀ (r' : Nat) (v : NodeV), (xvH ac.γ i ((f v).xfer, (f v).tnIn) -∗ antRV ac γa γr i r') -∗
        xvH ac.γ i (v.xfer, v.tnIn) -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iapply antV_reportL ac hs hL hE' γa γr k i hik hk ev f hboot P _ hC r hfit Q
  iframe Hinv Hg Hrdy HP
  iintro %r' %v %x - - Hidle Hrs Harm Happ %ht1 Hvf Hxv ⟨%hann, Hrole, #Hvt, HPo⟩
  iapply Hk $$ %r' %v [Hidle Hrs Harm Hrole Happ Hvf] Hxv HPo
  iintro Hxv'
  iunfold antRV
  iexists f v
  rw [hap v, hfl v]
  iframe Hidle Hrs Harm Hrole Hvt Happ Hvf Hxv'
  isplitr
  · ipureintro; exact hann
  ipureintro; exact ht1

/-- `antV_reportKeepLX` from a `RepAcc`. -/
theorem antV_reportKeepX (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF)
    (Post : IProp GF)
    (hC : RepAcc ac γr i ev f P
      (fun v => iprop(⌜(f v).ann = none⌝ ∗ roleG γr i (f v).role ∗ tokSet ac.γ (viewToks i (f v)) ∗ Post)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF)
    (hap : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hfl : ∀ v, (f v).flight = v.flight := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗
      (∀ (r' : Nat) (v : NodeV), (xvH ac.γ i ((f v).xfer, (f v).tnIn) -∗ antRV ac γa γr i r') -∗
        xvH ac.γ i (v.xfer, v.tnIn) -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q :=
  antV_reportKeepLX ac hs hL hE' γa γr k i hik hk ev f hboot P Post (repAccL_of ac γr i ev f P _ hC) r hfit Q hap hfl

/-- (helper lcd) `antV_reportKeep` with the view lent (`RepAccL`). **A report that keeps the view's facts** (`antV_report` whose `Post` gives the role reported, the
tokens and no write announced at `f v`): the continuation gets the report state back; (helper ib) the step keeps the
view's `xfer` and `tnIn` (`hxt`), so the mirror's half is kept. -/
theorem antV_reportKeepL (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF)
    (Post : IProp GF)
    (hC : RepAccL ac γr i ev f P
      (fun v => iprop(⌜(f v).ann = none⌝ ∗ roleG γr i (f v).role ∗ tokSet ac.γ (viewToks i (f v)) ∗ Post)))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF)
    (hap : ∀ v, (f v).applied = v.applied := by intro v; rfl)
    (hfl : ∀ v, (f v).flight = v.flight := by intro v; rfl)
    (hxt : ∀ v, ((f v).xfer, (f v).tnIn) = (v.xfer, v.tnIn) := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iapply antV_reportKeepLX ac hs hL hE' γa γr k i hik hk ev f hboot P Post hC r hfit Q hap hfl
  iframe Hinv Hg Hrdy HP
  iintro %r' %v Hb Hxv HPo
  iapply Hk $$ %r' [Hb Hxv] HPo
  iapply Hb
  rw [hxt v]
  iexact Hxv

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
    (hfl : ∀ v, (f v).flight = v.flight := by intro v; rfl)
    (hxt : ∀ v, ((f v).xfer, (f v).tnIn) = (v.xfer, v.tnIn) := by intro v; rfl) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q :=
  antV_reportKeepL ac hs hL hE' γa γr k i hik hk ev f hboot P Post (repAccL_of ac γr i ev f P _ hC) r hfit Q hap hfl hxt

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

theorem xRel_false (m : w32) (pk : Option (w32 × Bool × Nat)) : XRel false m pk := fun h => (nomatch h)

/-- A sync's read of the mirror opens its window. -/
theorem xRel_peek {x m f q} (h : XRel x m none) : XRel x m (some (m, f, q)) := fun hx => by
  obtain ⟨hm, -⟩ := h hx
  refine ⟨hm, fun st f' q' hp => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  rw [← hp.1]; exact hm

/-- A window closed. -/
theorem xRel_pkNone {x m pk} (h : XRel x m pk) : XRel x m none := fun hx =>
  ⟨(h hx).1, fun _ _ _ hp => (nomatch hp)⟩

/-- The mirror moved to `Candidate`, the windows unchanged. -/
theorem xRel_cand {x m pk} (h : XRel x m pk) : XRel x stCandidate pk := fun hx => ⟨rfl, (h hx).2⟩

/-- (helper hu) **The role invariant's epoch part** (`roleSI`'s): its quarter of the live epoch, the closed counter's,
the records' and the seen counter's authorities, `PvRel`. ((#68 H2b, helper hx: §12.8.d) its half of the TimeoutNow token
was here, with `XRel`; helper ib moved them to `tnPart`'s `xvP`, beside the answered TimeoutNow, for XV.) -/
def pvPart (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) : IProp GF :=
  iprop(∃ (c : Option (Nat × Nat × Nat × Nat)) (cl : Nat) (R : GMap Nat (Nat × Nat × Nat)) (sn : Nat),
    ghostVar (γ.pv i) (1 : Qp).half.half c ∗ monoNatAuthOwn (γ.pcl i) 1 cl ∗ ghostMapAuth (γ.prd i) 1 R ∗
    monoNatAuthOwn (γ.psn i) 1 sn ∗ ⌜PvRel c cl R sn r m pk⌝)

instance pvPart_timeless γ i r m pk : Timeless (pvPart (GF := GF) γ i r m pk) := by unfold pvPart; infer_instance

theorem pvPart_mono (γ : AntNames) (i : SID) (r r' : Str) (m m' : w32) (pk pk' : Option (w32 × Bool × Nat))
    (h : ∀ c cl R sn, PvRel c cl R sn r m pk → PvRel c cl R sn r' m' pk') :
    pvPart (GF := GF) γ i r m pk ⊢ pvPart γ i r' m' pk' := by
  unfold pvPart
  iintro ⟨%c, %cl, %R, %sn, H1, H2, H3, H4, %hr⟩
  iexists c, cl, R, sn
  iframe
  ipureintro; exact h c cl R sn hr

/-- (helper hu) **The epoch part at the draw**: no epoch, none closed, no record, none seen. -/
theorem pvPart_init (γ : AntNames) (i : SID) :
    ghostVar (GF := GF) (γ.pv i) (1 : Qp).half.half (none : Option (Nat × Nat × Nat × Nat)) ∗
      monoNatAuthOwn (γ.pcl i) 1 0 ∗ ghostMapAuth (γ.prd i) 1 (∅ : GMap Nat (Nat × Nat × Nat)) ∗
      monoNatAuthOwn (γ.psn i) 1 0 ⊢ pvPart γ i follower stFollower none := by
  unfold pvPart
  iintro ⟨H1, H2, H3, H4⟩
  iexists none, 0, ∅, 0
  iframe
  ipureintro
  exact ⟨fun k x h => by simp at h, fun _ => ⟨fun k x h => by simp at h, Nat.le_refl _⟩, fun _ _ _ _ h => (nomatch h)⟩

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
  iintro ⟨⟨%c, %cl, %R, %sn, Hc, Hcl, HR, Hsn, %hr⟩, #Hrd⟩
  ihave %hl := ghost_map_lookup $$ HR Hrd
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hcl
  isplitl [Hc Hcl HR Hsn]
  · iexists c, cl, R, sn; iframe; ipureintro; exact hr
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

/-! ### (#68 H2b, helper ia: notes §12.8.f) The answered TimeoutNow and the two flushes -/

/-- (helper ia) **A flush's state** (`AntNames.fls`, `.flo`; `0` idle, `1` its permit out, `2` its token out): the role
invariant's half at `n`, and the other half too while idle; out, the other half is the window's permit (`flPm`, at `1`,
issued at a sync's read or at a store awaiting its observer) or the flusher's token (`flTok`, at `2`, made by the flush). -/
def flN (g : GName) (n : Nat) : IProp GF :=
  iprop(ghostVar g (1 : Qp).half n ∗ (⌜n ≠ 0⌝ ∨ ghostVar g (1 : Qp).half (0 : Nat)))

/-- (helper ia) **A flush's permit**: the window's (a sync's read, an observation awaiting its observer). -/
def flPm (g : GName) : IProp GF := ghostVar g (1 : Qp).half (1 : Nat)

/-- (helper ia) **A flusher's token**: its flush found no TimeoutNow answer it must report (§12.8.f T-6, T-8). -/
def flTok (g : GName) : IProp GF := ghostVar g (1 : Qp).half (2 : Nat)

instance flN_timeless g n : Timeless (flN (GF := GF) g n) := by unfold flN; infer_instance
instance flPm_timeless g : Timeless (flPm (GF := GF) g) := by unfold flPm; infer_instance
instance flTok_timeless g : Timeless (flTok (GF := GF) g) := by unfold flTok; infer_instance

omit hRB in
theorem flN_permit (g : GName) : flN (GF := GF) g 0 ⊢ |==> (flN g 1 ∗ flPm g) := by
  unfold flN flPm
  iintro ⟨H1, (%h | H2)⟩
  · exact absurd rfl h
  imod ghostVar_update_halves (1 : Nat) g _ _ $$ H1 H2 with ⟨H1, H2⟩
  imodintro; iframe H1 H2; ileft; ipureintro; decide

omit hRB in
theorem flN_flush (g : GName) (n : Nat) : flN (GF := GF) g n ∗ flPm g ⊢ |==> (flN g 2 ∗ flTok g ∗ ⌜n = 1⌝) := by
  unfold flN flPm flTok
  iintro ⟨⟨H1, -⟩, Hp⟩
  icombine H1 Hp gives %hn
  obtain ⟨-, hn⟩ := hn
  imod ghostVar_update_halves (2 : Nat) g _ _ $$ H1 Hp with ⟨H1, Hp⟩
  imodintro; iframe H1 Hp
  isplitr; · ileft; ipureintro; decide
  ipureintro; exact hn

omit hRB in
theorem flN_back (g : GName) (n : Nat) : flN (GF := GF) g n ∗ flTok g ⊢ |==> (flN g 0 ∗ ⌜n = 2⌝) := by
  unfold flN flTok
  iintro ⟨⟨H1, -⟩, Ht⟩
  icombine H1 Ht gives %hn
  obtain ⟨-, hn⟩ := hn
  imod ghostVar_update_halves (0 : Nat) g _ _ $$ H1 Ht with ⟨H1, Ht⟩
  imodintro; iframe H1
  isplitl; · iright; iexact Ht
  ipureintro; exact hn

/-- (helper ia) **The answered, unsent TimeoutNow's state** (`AntNames.xo`): the role invariant's half at `x`, and the
other half too while `none`; at `some k` the other half is out with raft's response law's continuation (`xoTok`). -/
def xoB (g : GName) (x : Option SpscNames) : IProp GF :=
  iprop(ghostVar g (1 : Qp).half x ∗ (⌜x ≠ none⌝ ∨ ghostVar g (1 : Qp).half (none : Option SpscNames)))

/-- (helper ia) **What raft parks while a TimeoutNow is answered and not sent**: its half of the TimeoutNow token (G1:
raft gets it back at the send), so that no store of a role other than `Candidate` can happen meanwhile (T-9). -/
def xoR (γ : AntNames) (i : SID) : Option SpscNames → IProp GF
  | some _ => xfStA γ i true
  | none => iprop(True)

instance xoB_timeless g x : Timeless (xoB (GF := GF) g x) := by unfold xoB; infer_instance
instance xoR_timeless γ i x : Timeless (xoR (GF := GF) γ i x) := by
  rcases x with _ | _ <;> (unfold xoR; try unfold xfStA) <;> infer_instance

/-- (#68 H2b, helper ib: §12.8.f XR, XQ, XV, TI; §12.8.h) **The TimeoutNow token's relations** in the role invariant,
over the token `x` (raft's the other half), the answered TimeoutNow `a` (the slot's other half), the received TimeoutNow
`rd` (its channel, the reply's obligation holding the other half), the mirror `(xm, tm)` of the view's `(xfer, tnIn)`
(the report state's other half), the role reported `r`, the mirror `m` and a sync in its window `pk`: while the token is
`true`, the mirror is `Candidate` and a sync in its window read `Candidate` (XR), the role reported is `candidate` (XQ),
and the view's `xfer` or `tnIn` is set, or a TimeoutNow is answered whose receive is not reported (XV); the view's
`tnIn` is set only while a received TimeoutNow's flight is open (TI). -/
structure XvRel (x : Bool) (a : Option (Bool × SpscNames)) (rd : Option SpscNames) (xm tm : Bool) (r : Str) (m : w32)
    (pk : Option (w32 × Bool × Nat)) : Prop where
  xr : XRel x m pk
  xq : x = true → r = candidate
  xv : x = true → xm = true ∨ tm = true ∨ (a ≠ none ∧ rd = none)
  t1 : tm = true → rd ≠ none
  t2 : ∀ k, rd = some k → ∃ b, a = some (b, k)

/-- (helper ib) **The role invariant's TimeoutNow token part**: its half of the token `x`, its half of the mirror, the
received TimeoutNow's state (`xoB` over `AntNames.rd`) and, while one is received, the reply's idle token (`frH`, the
obligation's, deposited at the receive: a second receive is refuted, three halves), `XvRel`. -/
def xvP (γ : AntNames) (i : SID) (a : Option (Bool × SpscNames)) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) :
    IProp GF :=
  iprop(∃ (x : Bool) (rd : Option SpscNames) (xm tm : Bool), ghostVar (γ.xf i) (1 : Qp).half x ∗
    ghostVar (γ.xm i) (1 : Qp).half (xm, tm) ∗ xoB (γ.rd i) rd ∗ (⌜rd = none⌝ ∨ frH γ i) ∗
    ⌜XvRel x a rd xm tm r m pk⌝)

instance xvP_timeless γ i a r m pk : Timeless (xvP (GF := GF) γ i a r m pk) := by
  unfold xvP frH; infer_instance

omit hRB in
theorem xvP_mono (γ : AntNames) (i : SID) (a a' : Option (Bool × SpscNames)) (r r' : Str) (m m' : w32)
    (pk pk' : Option (w32 × Bool × Nat))
    (h : ∀ x rd xm tm, XvRel x a rd xm tm r m pk → XvRel x a' rd xm tm r' m' pk') :
    xvP (GF := GF) γ i a r m pk ⊢ xvP γ i a' r' m' pk' := by
  unfold xvP
  iintro ⟨%x, %rd, %xm, %tm, H1, H2, H3, H4, %hr⟩
  iexists x, rd, xm, tm
  iframe
  ipureintro; exact h x rd xm tm hr

omit hRB in
theorem xvP_init (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) :
    ghostVar (GF := GF) (γ.xf i) (1 : Qp).half false ∗ ghostVar (γ.xm i) (1 : Qp).half (false, false) ∗
      ghostVar (γ.rd i) 1 (none : Option SpscNames) ⊢ xvP γ i none r m pk := by
  unfold xvP xoB
  iintro ⟨Hx, Hm, Hr⟩
  ihave ⟨Hr1, Hr2⟩ := (ghostVar_split_half (γ.rd i) 1 (none : Option SpscNames)).1 $$ Hr
  iexists false, none, false, false
  iframe Hx Hm Hr1
  isplitl [Hr2]; · iright; iexact Hr2
  isplitr; · ileft; ipureintro; rfl
  ipureintro
  exact ⟨xRel_false _ _, fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun _ h => (nomatch h)⟩

/-- A sync's read of the mirror `m` opens its window. -/
theorem xvRel_peek {x a rd xm tm r m f q} (h : XvRel x a rd xm tm r m none) :
    XvRel x a rd xm tm r m (some (m, f, q)) := { h with xr := xRel_peek h.xr }

/-- A window closed (its read reported or not, the role reported kept). -/
theorem xvRel_pkNone {x a rd xm tm r m pk} (h : XvRel x a rd xm tm r m pk) : XvRel x a rd xm tm r m none :=
  { h with xr := xRel_pkNone h.xr }

/-- A sync's report of its read `st`. -/
theorem xvRel_setSync {x a rd xm tm r m st f q} (r' : Str) (hr' : r' = roleNameV (uint.nat st))
    (h : XvRel x a rd xm tm r m (some (st, f, q))) : XvRel x a rd xm tm r' m none :=
  { h with
    xr := xRel_pkNone h.xr
    xq := fun hx => by rw [hr', (h.xr hx).2 st f q rfl]; exact roleNameV_stCandidate' }

/-- An observer's report of the mirror `m`'s role. -/
theorem xvRel_setObs {x a rd xm tm r m pk} (r' : Str) (hr' : r' = roleNameV (uint.nat m))
    (h : XvRel x a rd xm tm r m pk) : XvRel x a rd xm tm r' m pk :=
  { h with xq := fun hx => by rw [hr', (h.xr hx).1]; exact roleNameV_stCandidate' }

/-- The mirror moved to `Candidate`. -/
theorem xvRel_cand {x a rd xm tm r m pk} (h : XvRel x a rd xm tm r m pk) : XvRel x a rd xm tm r stCandidate pk :=
  { h with xr := xRel_cand h.xr }

/-- The mirror moved to `st`: `Candidate`, or with the token `false`. -/
theorem xvRel_store {x a rd xm tm r m pk} (st : w32) (hst : x = true → st = stCandidate)
    (h : XvRel x a rd xm tm r m pk) : XvRel x a rd xm tm r st pk :=
  { h with xr := fun hx => ⟨hst hx, (h.xr hx).2⟩ }

/-- The token taken back (`false`). -/
theorem xvRel_off {x a rd xm tm r m pk} (h : XvRel x a rd xm tm r m pk) : XvRel false a rd xm tm r m pk :=
  { h with xr := xRel_false _ _, xq := fun hx => (nomatch hx), xv := fun hx => (nomatch hx) }

/-- The answered TimeoutNow moved within its channel (sent, or still answered). -/
theorem xvRel_a {x a a' rd xm tm r m pk} (h : XvRel x a rd xm tm r m pk) (ha : a ≠ none → a' ≠ none)
    (hk : ∀ b k, a = some (b, k) → ∃ b', a' = some (b', k)) : XvRel x a' rd xm tm r m pk := by
  refine { h with xv := fun hx => ?_, t2 := fun k hrd => ?_ }
  · rcases h.xv hx with h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨ha h1, h2⟩)
  · obtain ⟨b, hb⟩ := h.t2 k hrd
    exact hk b k hb

/-- A candidate role report or a TimeoutNow's reply: `xfer := xfer || tnIn`, `tnIn := false`. -/
theorem xvRel_merge {x a rd xm tm r m pk} (h : XvRel x a rd xm tm r m pk) :
    XvRel x a rd (xm || tm) false r m pk := by
  refine { h with xv := fun hx => ?_, t1 := fun h1 => (nomatch h1) }
  rcases h.xv hx with h1 | h1 | h1
  · left; simp [h1]
  · left; simp [h1]
  · exact Or.inr (Or.inr h1)

/-- A report clearing `xfer` (a follower's or leader's role report, an adoption, the election's term write), the token
`false`; `tnIn` as the report sets it (kept, or cleared). -/
theorem xvRel_clear {a rd xm tm tm' r m pk} (htm : tm' = true → tm = true) (h : XvRel false a rd xm tm r m pk) :
    XvRel false a rd false tm' r m pk :=
  { h with xv := fun hx => (nomatch hx), t1 := fun h1 => h.t1 (htm h1) }

/-- A role report of `r'` (a follower's or leader's) from the role reported `r'` itself (the token then `false`, XQ),
the view's `xfer` cleared. -/
theorem xvRel_clearR {x a rd xm tm r m pk} (hr : r ≠ candidate) (h : XvRel x a rd xm tm r m pk) :
    x = false ∧ XvRel x a rd false tm r m pk := by
  have hx : x = false := by
    cases hx : x
    · rfl
    · exact absurd (h.xq hx) hr
  subst hx
  exact ⟨rfl, xvRel_clear id h⟩

/-- (helper ia: §12.8.f TnR, T-4, T-6', T-7, T-8) **The answered TimeoutNow's relations** in the role invariant, over the
answered TimeoutNow `a` (the slot's other half: `taOf`), the sync's and the observer's flush tokens `fs`, `fo`, the
answered unsent TimeoutNow's channel `xo`, the role reported `r`, the mirror `m`, the pending observation `p`, a sync in its
window `pk` and the synced flag `sy`: while a TimeoutNow is answered and not reported, the role reported is `candidate`
(and a sync window has closed, G2); while one is answered and not sent, raft is a candidate and a sync in its window read
`Candidate`; a sync window's flush permit or token out has its window open, and past its flush found no answer to report or reads `Candidate`;
an observation's permit or token out awaits its observer (`k = 1`), and past its flush found no answer to report or the
mirror is `Candidate`. -/
structure TnRel (a : Option (Bool × SpscNames)) (fs fo : Nat) (xo : Option SpscNames) (r : Str) (m : w32)
    (p : PendObs) (pk : Option (w32 × Bool × Nat)) (sy : Nat) : Prop where
  rc : a ≠ none → r = candidate ∧ 2 ≤ sy
  xm : xo ≠ none → m = stCandidate ∧ ∀ st f q, pk = some (st, f, q) → st = stCandidate
  ax : ∀ k, a = some (false, k) → xo = some k
  fw : fs ≠ 0 → pk ≠ none
  fd : fs = 2 → a = none ∨ ∀ st f q, pk = some (st, f, q) → st = stCandidate
  ow : fo ≠ 0 → ∃ x st, p = some (x, st, 1)
  od : fo = 2 → a = none ∨ m = stCandidate

/-- (helper ia) **The role invariant's TimeoutNow part**: its half of the answered TimeoutNow (`taH`, the slot's the
other), the flush tokens' states, the answered unsent TimeoutNow's and what it parks, `TnRel`. -/
def tnPart (γ : AntNames) (i : SID) (r : Str) (m : w32) (p : PendObs) (pk : Option (w32 × Bool × Nat)) (sy : Nat) :
    IProp GF :=
  iprop(∃ (a : Option (Bool × SpscNames)) (fs fo : Nat) (xo : Option SpscNames), taH γ i a ∗ flN (γ.fls i) fs ∗
    flN (γ.flo i) fo ∗ xoB (γ.xo i) xo ∗ xoR γ i xo ∗ xvP γ i a r m pk ∗ ⌜TnRel a fs fo xo r m p pk sy⌝)

instance tnPart_timeless γ i r m p pk sy : Timeless (tnPart (GF := GF) γ i r m p pk sy) := by
  unfold tnPart taH; infer_instance

omit hRB in
theorem tnPart_mono (γ : AntNames) (i : SID) (r r' : Str) (m m' : w32) (p p' : PendObs)
    (pk pk' : Option (w32 × Bool × Nat)) (sy sy' : Nat)
    (h : ∀ a fs fo xo, TnRel a fs fo xo r m p pk sy → TnRel a fs fo xo r' m' p' pk' sy')
    (hx : ∀ a x rd xm tm, XvRel x a rd xm tm r m pk → XvRel x a rd xm tm r' m' pk' := by
      intro _ _ _ _ _ h; exact h) :
    tnPart (GF := GF) γ i r m p pk sy ⊢ tnPart γ i r' m' p' pk' sy' := by
  unfold tnPart
  iintro ⟨%a, %fs, %fo, %xo, H1, H2, H3, H4, H5, Hxv, %hr⟩
  iexists a, fs, fo, xo
  iframe H1 H2 H3 H4 H5
  isplitl [Hxv]
  · iapply xvP_mono γ i a a r r' m m' pk pk' (fun x rd xm tm h => hx a x rd xm tm h) $$ Hxv
  ipureintro; exact h a fs fo xo hr

omit hRB in
/-- At the draw: nothing answered, no flush in progress. -/
theorem tnPart_init (γ : AntNames) (i : SID) (r : Str) (m : w32) (p : PendObs) (pk : Option (w32 × Bool × Nat))
    (sy : Nat) :
    ghostVar (GF := GF) (γ.ta i) (1 : Qp).half (none : Option (Bool × SpscNames)) ∗ ghostVar (γ.fls i) 1 (0 : Nat) ∗
      ghostVar (γ.flo i) 1 (0 : Nat) ∗ ghostVar (γ.xo i) 1 (none : Option SpscNames) ∗
      ghostVar (γ.xf i) (1 : Qp).half false ∗ ghostVar (γ.xm i) (1 : Qp).half (false, false) ∗
      ghostVar (γ.rd i) 1 (none : Option SpscNames) ⊢ tnPart γ i r m p pk sy := by
  iintro ⟨Ht, Hs, Ho, Hx, Hxv⟩
  ihave Hxv := xvP_init γ i r m pk $$ Hxv
  unfold tnPart flN xoB taH
  ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half (γ.fls i) 1 (0 : Nat)).1 $$ Hs
  ihave ⟨Ho1, Ho2⟩ := (ghostVar_split_half (γ.flo i) 1 (0 : Nat)).1 $$ Ho
  ihave ⟨Hx1, Hx2⟩ := (ghostVar_split_half (γ.xo i) 1 (none : Option SpscNames)).1 $$ Hx
  iexists none, 0, 0, none
  iframe Ht Hs1 Ho1 Hx1
  isplitl [Hs2]; · iright; iexact Hs2
  isplitl [Ho2]; · iright; iexact Ho2
  isplitl [Hx2]; · iright; iexact Hx2
  isplitr; · unfold xoR; itrivial
  iframe Hxv
  ipureintro
  exact ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun _ h => by simp at h, fun h => absurd rfl h,
    fun h => by simp at h, fun h => absurd rfl h, fun h => by simp at h⟩

/-- (helper ia) The pure part, kept by a step that does not lower `sy`. -/
theorem tnRel_sy {a fs fo xo r m p pk sy sy'} (hs : sy ≤ sy') (h : TnRel a fs fo xo r m p pk sy) :
    TnRel a fs fo xo r m p pk sy' :=
  { h with rc := fun ha => ⟨(h.rc ha).1, by have := (h.rc ha).2; omega⟩ }

/-- A sync's read of the mirror opens its window: no flush of a window before (`fs = 0`), its permit out (`fs := 1`). -/
theorem tnRel_peek {a fs fo xo r m p sy} (f : Bool) (q sy' : Nat) (hs : sy ≤ sy') (h : TnRel a fs fo xo r m p none sy) :
    fs = 0 ∧ TnRel a 1 fo xo r m p (some (m, f, q)) sy' := by
  refine ⟨?_, { h with
    rc := fun ha => ⟨(h.rc ha).1, by have := (h.rc ha).2; omega⟩
    xm := fun hx => ⟨(h.xm hx).1, fun st f' q' hp => ?_⟩
    fw := fun _ => by simp
    fd := fun h2 => by simp at h2 }⟩
  · exact Classical.byContradiction (fun hne => h.fw hne rfl)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hp
    rw [← hp.1]; exact (h.xm hx).1

/-- A sync's report of its read `st` (its flush token back): the role reported `candidate` while an answer is open. -/
theorem tnRel_setSync {a fs fo xo r m p sy st f q} (r' : Str) (hr' : r' = roleNameV (uint.nat st))
    (h : TnRel a fs fo xo r m p (some (st, f, q)) sy) (hfs : fs = 2) : TnRel a 0 fo xo r' m p none sy := by
  refine { h with
    rc := fun ha => ⟨?_, (h.rc ha).2⟩
    xm := fun hx => ⟨(h.xm hx).1, fun _ _ _ hp => by simp at hp⟩
    fw := fun h0 => absurd rfl h0
    fd := fun h2 => by simp at h2 }
  rcases h.fd hfs with hn | hc
  · exact absurd hn ha
  · rw [hr', hc st f q rfl]; exact roleNameV_stCandidate'

/-- An observer's report of `st` (`p = some (st0, st, k)`), the observation settled: with its flush token (`k = 1`), or
at `k ≠ 1` (then `REq` says the role reported is already `st`'s while an answer is open). -/
theorem tnRel_setObs {a fs fo xo r m sy pk st0 st k} (r' : Str) (hr' : r' = roleNameV (uint.nat st))
    (hR : RInv r m (some (st0, st, k)) sy (pkB pk)) (h : TnRel a fs fo xo r m (some (st0, st, k)) pk sy)
    (hk : k ≠ 1 ∨ fo = 2) : TnRel a fs 0 xo r' m (some (st0, st, 2)) pk sy := by
  refine { h with
    rc := fun ha => ⟨?_, (h.rc ha).2⟩
    ow := fun h0 => absurd rfl h0
    od := fun h2 => by simp at h2 }
  rw [hr']
  have hm : m = st := (hR.1 st0 st k rfl).1
  rcases hk with hk | hfo
  · obtain ⟨hc, hsy⟩ := h.rc ha
    rcases (hR.2.2.1 (by omega) (Or.inr hsy)).2 st0 st k rfl with he | ⟨hk1, -⟩
    · rw [← he]; exact hc
    · exact absurd hk1 hk
  · rcases h.od hfo with hn | hc
    · exact absurd hn ha
    · rw [← hm, hc]; exact roleNameV_stCandidate'

/-- With the observation pending at `k ≠ 1`, no observer's permit or token is out. -/
theorem tnRel_foZero {a fs fo xo r m pk sy st0 st k} (h : TnRel a fs fo xo r m (some (st0, st, k)) pk sy)
    (hk : k ≠ 1) : fo = 0 := by
  refine Classical.byContradiction (fun hfo => ?_)
  obtain ⟨x, y, hp⟩ := h.ow hfo
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  exact hk hp.2.2

/-- An observer that reports nothing: the observation settled (`k := 2`). -/
theorem tnRel_obsDone {a fs fo xo r m pk sy st0 st k} (h : TnRel a fs fo xo r m (some (st0, st, k)) pk sy) :
    TnRel a fs 0 xo r m (some (st0, st, 2)) pk sy :=
  { h with ow := fun h0 => absurd rfl h0, od := fun h2 => by simp at h2 }

/-- A store of the role `st` (nothing pending before, so no observer's permit out; with an answered unsent TimeoutNow only
at `Candidate`, T-9): the observation awaits its observer (`k = 1`) with its permit out, or not. -/
theorem tnRel_store {a fs fo xo r m pk sy} (st : w32) (k fo' : Nat) (h : TnRel a fs fo xo r m none pk sy)
    (hst : xo ≠ none → st = stCandidate) (hfo : fo' = 0 ∨ (fo' = 1 ∧ k = 1)) :
    fo = 0 ∧ TnRel a fs fo' xo r st (some (m, st, k)) pk sy := by
  refine ⟨?_, { h with
    xm := fun hx => ⟨hst hx, (h.xm hx).2⟩
    ow := fun h0 => ?_
    od := fun h2 => ?_ }⟩
  · refine Classical.byContradiction (fun hne => ?_); obtain ⟨_, _, hp⟩ := h.ow hne; simp at hp
  · rcases hfo with rfl | ⟨-, rfl⟩
    · exact absurd rfl h0
    · exact ⟨m, st, rfl⟩
  · rcases hfo with rfl | ⟨rfl, -⟩ <;> simp at h2

/-- An observation settled (`k ≠ 1`): nothing pending. -/
theorem tnRel_ready {a fs fo xo r m pk sy st0 st k} (hk : k ≠ 1) (h : TnRel a fs fo xo r m (some (st0, st, k)) pk sy) :
    TnRel a fs fo xo r m none pk sy := by
  have hfo := tnRel_foZero h hk
  subst hfo
  exact { h with ow := fun h0 => absurd rfl h0, od := fun h2 => by simp at h2 }

/-- The mirror moved to `Candidate` (`pvOpen`). -/
theorem tnRel_cand {a fs fo xo r m p pk sy} (h : TnRel a fs fo xo r m p pk sy) :
    TnRel a fs fo xo r stCandidate p pk sy :=
  { h with xm := fun hx => ⟨rfl, (h.xm hx).2⟩, od := fun _ => Or.inr rfl }

/-- (helper ia: §12.8.f T-1) **A TimeoutNow answered** on `k` (raft a settled candidate, the role reported `candidate`, a
sync window closed, a sync in its window read `Candidate`; nothing answered unsent). -/
theorem tnRel_grant {a fs fo r pk sy} (k : SpscNames) (h : TnRel a fs fo none r stCandidate none pk sy)
    (ha : a = none) (hr : r = candidate) (hsy : 2 ≤ sy) (hpk : ∀ st f q, pk = some (st, f, q) → st = stCandidate) :
    TnRel (some (false, k)) fs fo (some k) r stCandidate none pk sy := by
  subst ha
  refine { h with
    rc := fun _ => ⟨hr, hsy⟩
    xm := fun _ => ⟨rfl, hpk⟩
    ax := fun k' hk => ?_
    fd := fun _ => Or.inr hpk
    od := fun _ => Or.inr rfl }
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  rw [hk.2]

/-- (helper ia: T-2) **The answer sent** (on `k`, still open): sent, nothing answered unsent. -/
theorem tnRel_sent {fs fo r m p pk sy} (k : SpscNames) (h : TnRel (some (false, k)) fs fo (some k) r m p pk sy) :
    TnRel (some (true, k)) fs fo none r m p pk sy := by
  refine { h with
    rc := fun _ => h.rc (by simp)
    xm := fun hx => absurd rfl hx
    ax := fun k' hk => by simp at hk
    fd := fun hf => Or.inr ?_
    od := fun hf => Or.inr ?_ }
  · rcases h.fd hf with hn | hc
    · simp at hn
    · exact hc
  · exact (h.xm (by simp)).1

/-- (helper ia: T-2) **The answer sent** after its flight's end (the reply reported first): nothing answered unsent. -/
theorem tnRel_sentEnded {a fs fo xo r m p pk sy} (h : TnRel a fs fo xo r m p pk sy) (ha : ∀ k, a ≠ some (false, k)) :
    TnRel a fs fo none r m p pk sy :=
  { h with xm := fun hx => absurd rfl hx, ax := fun k hk => absurd hk (ha k) }

/-- (helper ia: T-3) **The TimeoutNow's flight ended** (its reply reported). -/
theorem tnRel_end {a fs fo xo r m p pk sy} (h : TnRel a fs fo xo r m p pk sy) : TnRel none fs fo xo r m p pk sy :=
  { h with
    rc := fun hn => absurd rfl hn
    ax := fun _ hk => (by simp at hk)
    fd := fun _ => Or.inl rfl
    od := fun _ => Or.inl rfl }

/-- (helper ia: T-6, T-6') **A sync's flush** (its permit, no sent answer to report): its token made. -/
theorem tnRel_fsFlush {a fs fo xo r m p pk sy} (h : TnRel a fs fo xo r m p pk sy) (hfs : fs = 1)
    (ha : ∀ k, a ≠ some (true, k)) : TnRel a 2 fo xo r m p pk sy := by
  refine { h with fw := fun _ => h.fw (by omega), fd := fun _ => ?_ }
  rcases ha' : a with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · cases b
    · exact Or.inr (h.xm (by rw [h.ax k ha']; simp)).2
    · exact absurd ha' (ha k)

/-- (helper ia: T-8) **An observer's flush** (its permit, no sent answer to report): its token made. -/
theorem tnRel_foFlush {a fs fo xo r m p pk sy} (h : TnRel a fs fo xo r m p pk sy) (hfo : fo = 1)
    (ha : ∀ k, a ≠ some (true, k)) : TnRel a fs 2 xo r m p pk sy := by
  refine { h with ow := fun _ => h.ow (by omega), od := fun _ => ?_ }
  rcases ha' : a with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · cases b
    · exact Or.inr (h.xm (by rw [h.ax k ha']; simp)).1
    · exact absurd ha' (ha k)

omit hRB in
/-- Three halves of a ghost variable cannot be held. -/
theorem ghostVar_three {A : Type} [Pos.Countable A] (g : GName) (a b c : A) :
    ghostVar (GF := GF) g (1 : Qp).half a ∗ ghostVar g (1 : Qp).half b ∗ ghostVar g (1 : Qp).half c ⊢ iprop(False) := by
  iintro ⟨H1, H2, H3⟩
  icombine H1 H2 gives %h
  obtain ⟨-, rfl⟩ := h
  ihave H := (ghostVar_split_half g 1 a).2 $$ [H1 H2]
  · isplitl [H1]
    · iexact H1
    · iexact H2
  icombine H H3 gives %h'
  exfalso
  have h1 := h'.1
  simp only [Qp.le_iff, Qp.val_add, Qp.val_one, Qp.val_half] at h1
  grind

omit hRB in
/-- (helper ia) Raft's half of the TimeoutNow token, lent, is not parked: nothing is answered unsent. (Helper ib: the
role invariant's half is `xvP`'s.) -/
theorem tnPart_noXo (γ : AntNames) (i : SID) (r : Str) (m : w32) (p : PendObs) (pk : Option (w32 × Bool × Nat))
    (sy : Nat) (b : Bool) :
    xfStA (GF := GF) γ i b ∗ tnPart γ i r m p pk sy ⊢
      xfStA γ i b ∗ ∃ (a : Option (Bool × SpscNames)) (fs fo : Nat), taH γ i a ∗
        flN (γ.fls i) fs ∗ flN (γ.flo i) fo ∗ xoB (γ.xo i) none ∗ xvP γ i a r m pk ∗ ⌜TnRel a fs fo none r m p pk sy⌝ := by
  unfold tnPart
  iintro ⟨Hb, %a, %fs, %fo, %xo, H1, H2, H3, H4, H5, Hxv, %hr⟩
  rcases xo with _ | k
  · iframe Hb
    iexists a, fs, fo; iframe
    ipureintro; exact hr
  · unfold xoR
    unfold xvP
    icases Hxv with ⟨%x, %rd, %xm, %tm, Hx, -, -, -, -⟩
    unfold xfStA
    iexfalso
    iapply ghostVar_three (γ.xf i) b x true
    iframe

omit hRB in
/-- (helper ia: §12.8.f T-9) **A store of the role `st`**: one but `Candidate` lends raft's half of the TimeoutNow token,
so nothing is answered unsent (`tnPart_noXo`); the pure part moves with the store, and an observation awaiting its
observer (`k = 1`) gets its flush permit. (Helper ib: `hX` also moves the token's part to the mirror `st`.) -/
theorem tnPart_store (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) (sy : Nat)
    (st : w32) (k : Nat) (X X' : IProp GF)
    (hX : X ∗ tnPart γ i r m none pk sy ⊢ |==> (X' ∗ ∃ (a : Option (Bool × SpscNames)) (fs fo : Nat)
      (xo : Option SpscNames),
      taH γ i a ∗ flN (γ.fls i) fs ∗ flN (γ.flo i) fo ∗ xoB (γ.xo i) xo ∗ xoR γ i xo ∗ xvP γ i a r st pk ∗
        ⌜TnRel a fs fo xo r m none pk sy ∧ (xo ≠ none → st = stCandidate)⌝)) :
    X ∗ tnPart (GF := GF) γ i r m none pk sy ⊢
      |==> (X' ∗ tnPart γ i r st (some (m, st, k)) pk sy ∗ (⌜k ≠ 1⌝ ∨ flPm (γ.flo i))) := by
  iintro H
  imod hX $$ H with ⟨HX, %a, %fs, %fo, %xo, H1, H2, H3, H4, H5, Hxv, %hr⟩
  iframe HX
  obtain ⟨hr, hst⟩ := hr
  have hfo0 := (tnRel_store st k 0 hr hst (Or.inl rfl)).1
  subst hfo0
  unfold tnPart
  by_cases hk : k = 1
  · subst hk
    imod flN_permit (γ.flo i) $$ H3 with ⟨H3, Hpm⟩
    imodintro
    iframe Hpm
    iexists a, fs, 1, xo
    iframe
    ipureintro; exact (tnRel_store st 1 1 hr hst (Or.inr ⟨rfl, rfl⟩)).2
  · imodintro
    isplitl [H1 H2 H3 H4 H5 Hxv]
    · iexists a, fs, 0, xo
      iframe
      ipureintro; exact (tnRel_store st k 0 hr hst (Or.inl rfl)).2
    ileft; ipureintro; exact hk

omit hRB in
/-- (helper ia) **A sync's read**: its window opened, the flush's permit out. -/
theorem tnPart_peek (γ : AntNames) (i : SID) (r : Str) (m : w32) (p : PendObs) (f : Bool) (q sy sy' : Nat)
    (hs : sy ≤ sy') :
    tnPart (GF := GF) γ i r m p none sy ⊢ |==> (tnPart γ i r m p (some (m, f, q)) sy' ∗ flPm (γ.fls i)) := by
  unfold tnPart
  iintro ⟨%a, %fs, %fo, %xo, H1, H2, H3, H4, H5, Hxv, %hr⟩
  obtain ⟨hfs, hr'⟩ := tnRel_peek f q sy' hs hr
  subst hfs
  imod flN_permit (γ.fls i) $$ H2 with ⟨H2, Hpm⟩
  ihave Hxv := xvP_mono γ i a a r r m m none (some (m, f, q)) (fun _ _ _ _ h => xvRel_peek h) $$ Hxv
  imodintro
  iframe Hpm
  iexists a, 1, fo, xo
  iframe
  ipureintro; exact hr'

omit hRB in
/-- (helper ia) **A sync's flush token back** at its window's close. -/
theorem tnPart_fsBack (γ : AntNames) (i : SID) (r r' : Str) (m : w32) (p : PendObs) (st : w32) (f : Bool) (q sy : Nat)
    (h : ∀ a fs fo xo, TnRel a fs fo xo r m p (some (st, f, q)) sy → fs = 2 → TnRel a 0 fo xo r' m p none sy)
    (hx : ∀ a x rd xm tm, XvRel x a rd xm tm r m (some (st, f, q)) → XvRel x a rd xm tm r' m none) :
    tnPart (GF := GF) γ i r m p (some (st, f, q)) sy ∗ flTok (γ.fls i) ⊢ |==> tnPart γ i r' m p none sy := by
  unfold tnPart
  iintro ⟨⟨%a, %fs, %fo, %xo, H1, H2, H3, H4, H5, Hxv, %hr⟩, Ht⟩
  imod flN_back (γ.fls i) fs $$ [H2 Ht] with ⟨H2, %hfs⟩
  · iframe
  ihave Hxv := xvP_mono γ i a a r r' m m _ none (fun x rd xm tm h => hx a x rd xm tm h) $$ Hxv
  imodintro
  iexists a, 0, fo, xo
  iframe
  ipureintro; exact h a fs fo xo hr hfs

omit hRB in
/-- (helper ia) **An observer's flush token back** (or, at `k ≠ 1`, none out) at its observation's settling. -/
theorem tnPart_foBack (γ : AntNames) (i : SID) (r r' : Str) (m : w32) (st0 st : w32) (k : Nat)
    (pk : Option (w32 × Bool × Nat)) (sy : Nat)
    (h : ∀ a fs fo xo, TnRel a fs fo xo r m (some (st0, st, k)) pk sy → (k ≠ 1 ∨ fo = 2) →
      TnRel a fs 0 xo r' m (some (st0, st, 2)) pk sy)
    (hx : ∀ a x rd xm tm, XvRel x a rd xm tm r m pk → XvRel x a rd xm tm r' m pk) :
    tnPart (GF := GF) γ i r m (some (st0, st, k)) pk sy ∗ (⌜k ≠ 1⌝ ∨ flTok (γ.flo i)) ⊢
      |==> tnPart γ i r' m (some (st0, st, 2)) pk sy := by
  unfold tnPart
  iintro ⟨⟨%a, %fs, %fo, %xo, H1, H2, H3, H4, H5, Hxv, %hr⟩, (%hk | Ht)⟩
  · have hfo := tnRel_foZero hr hk
    subst hfo
    ihave Hxv := xvP_mono γ i a a r r' m m pk pk (fun x rd xm tm h => hx a x rd xm tm h) $$ Hxv
    imodintro
    iexists a, fs, 0, xo
    iframe
    ipureintro; exact h a fs 0 xo hr (Or.inl hk)
  · imod flN_back (γ.flo i) fo $$ [H3 Ht] with ⟨H3, %hfo⟩
    · iframe
    ihave Hxv := xvP_mono γ i a a r r' m m pk pk (fun x rd xm tm h => hx a x rd xm tm h) $$ Hxv
    imodintro
    iexists a, fs, 0, xo
    iframe
    ipureintro; exact h a fs fo xo hr (Or.inr hfo)

omit hRB in
/-- `tnPart_store` at a store of `Candidate`. -/
theorem tnPart_storeC (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) (sy : Nat)
    (st : w32) (k : Nat) (h : st = stCandidate) :
    tnPart (GF := GF) γ i r m none pk sy ⊢
      |==> (tnPart γ i r st (some (m, st, k)) pk sy ∗ (⌜k ≠ 1⌝ ∨ flPm (γ.flo i))) := by
  have hX : iprop(True) ∗ tnPart (GF := GF) γ i r m none pk sy ⊢ |==> (iprop(True) ∗
      ∃ (a : Option (Bool × SpscNames)) (fs fo : Nat) (xo : Option SpscNames),
        taH γ i a ∗ flN (γ.fls i) fs ∗ flN (γ.flo i) fo ∗ xoB (γ.xo i) xo ∗ xoR γ i xo ∗ xvP γ i a r st pk ∗
          ⌜TnRel a fs fo xo r m none pk sy ∧ (xo ≠ none → st = stCandidate)⌝) := by
    unfold tnPart
    iintro ⟨-, %a, %fs, %fo, %xo, H1, H2, H3, H4, H5, Hxv, %hr⟩
    ihave Hxv := xvP_mono γ i a a r r m st pk pk (fun _ _ _ _ hx => xvRel_store st (fun _ => h) hx) $$ Hxv
    imodintro
    isplitr; · itrivial
    iexists a, fs, fo, xo
    iframe
    ipureintro; exact ⟨hr, fun _ => h⟩
  iintro H
  imod tnPart_store γ i r m pk sy st k iprop(True) iprop(True) hX $$ [H] with ⟨-, H1, H2⟩
  · iframe H
  imodintro; iframe

omit hRB in
/-- `tnPart_store` at a store lending raft's half of the TimeoutNow token (helper hx: §12.8.d K3; helper ib: the token,
now `xvP`'s, taken back to `false` here). -/
theorem tnPart_storeX (γ : AntNames) (i : SID) (r : Str) (m : w32) (pk : Option (w32 × Bool × Nat)) (sy : Nat)
    (st : w32) (k : Nat) (b : Bool) :
    xfStA (GF := GF) γ i b ∗ tnPart γ i r m none pk sy ⊢
      |==> (xfStA γ i false ∗ tnPart γ i r st (some (m, st, k)) pk sy ∗ (⌜k ≠ 1⌝ ∨ flPm (γ.flo i))) := by
  have hX : xfStA (GF := GF) γ i b ∗ tnPart γ i r m none pk sy ⊢ |==> (xfStA γ i false ∗
      ∃ (a : Option (Bool × SpscNames)) (fs fo : Nat) (xo : Option SpscNames),
        taH γ i a ∗ flN (γ.fls i) fs ∗ flN (γ.flo i) fo ∗ xoB (γ.xo i) xo ∗ xoR γ i xo ∗ xvP γ i a r st pk ∗
          ⌜TnRel a fs fo xo r m none pk sy ∧ (xo ≠ none → st = stCandidate)⌝) := by
    iintro H
    ihave ⟨Hb, %a, %fs, %fo, H1, H2, H3, H4, Hxv, %hr⟩ := tnPart_noXo γ i r m none pk sy b $$ H
    unfold xvP xfStA
    icases Hxv with ⟨%x, %rd, %xm, %tm, Hx, Hm, Hrd, Hfr, %hxv⟩
    imod ghostVar_update_halves false (γ.xf i) b x $$ Hb Hx with ⟨Hb, Hx⟩
    imodintro
    iframe Hb
    iexists a, fs, fo, none
    iframe H1 H2 H3 H4
    isplitr; · unfold xoR; itrivial
    isplitl [Hx Hm Hrd Hfr]
    · iexists false, rd, xm, tm
      iframe
      ipureintro; exact xvRel_store st (fun h => (nomatch h)) (xvRel_off hxv)
    ipureintro; exact ⟨hr, fun h => absurd rfl h⟩
  iintro H
  imod tnPart_store γ i r m pk sy st k _ _ hX $$ H with ⟨Hb, H1, H2⟩
  imodintro; iframe

omit hRB in
/-- (helper hx: §12.8.d K10; helper ib: in `xvP`) **The TimeoutNow token taken back** (`false`; raft's half lent). -/
theorem tnPart_xfOff (γ : AntNames) (i : SID) (r : Str) (m : w32) (p : PendObs) (pk : Option (w32 × Bool × Nat))
    (sy : Nat) (b : Bool) :
    xfStA (GF := GF) γ i b ∗ tnPart γ i r m p pk sy ⊢ |==> (xfStA γ i false ∗ tnPart γ i r m p pk sy) := by
  iintro H
  ihave ⟨Hb, %a, %fs, %fo, H1, H2, H3, H4, Hxv, %hr⟩ := tnPart_noXo γ i r m p pk sy b $$ H
  unfold xvP xfStA
  icases Hxv with ⟨%x, %rd, %xm, %tm, Hx, Hm, Hrd, Hfr, %hxv⟩
  imod ghostVar_update_halves false (γ.xf i) b x $$ Hb Hx with ⟨Hb, Hx⟩
  imodintro
  iframe Hb
  unfold tnPart
  iexists a, fs, fo, none
  iframe H1 H2 H3 H4
  isplitr; · unfold xoR; itrivial
  isplitl
  · unfold xvP
    iexists false, rd, xm, tm
    iframe
    ipureintro; exact xvRel_off hxv
  ipureintro; exact hr

omit hRB in
/-- (#68 H2b, helper ib: §12.8.f K1, M-2) **The TimeoutNow token granted** (with the answer): raft a settled candidate
whose windows read `Candidate`, the role reported `candidate`, nothing answered before (`a = none`): the token `true`. -/
theorem xvP_on (γ : AntNames) (i : SID) (a : Option (Bool × SpscNames)) (b : Bool) (k : SpscNames) (r : Str)
    (pk : Option (w32 × Bool × Nat)) (ha : a = none) (hr : r = candidate)
    (hpk : ∀ st f q, pk = some (st, f, q) → st = stCandidate) :
    xfStA (GF := GF) γ i b ∗ xvP γ i a r stCandidate pk ⊢
      |==> (xfStA γ i true ∗ xvP γ i (some (false, k)) r stCandidate pk) := by
  unfold xvP xfStA
  iintro ⟨Hb, %x, %rd, %xm, %tm, Hx, Hm, Hrd, Hfr, %hxv⟩
  imod ghostVar_update_halves true (γ.xf i) b x $$ Hb Hx with ⟨Hb, Hx⟩
  imodintro
  iframe Hb
  iexists true, rd, xm, tm
  iframe
  ipureintro
  subst ha
  have hrd : rd = none := by
    cases h : rd with
    | none => rfl
    | some k' => obtain ⟨_, h'⟩ := hxv.t2 k' h; cases h'
  subst hrd
  refine { xr := fun _ => ⟨rfl, hpk⟩, xq := fun _ => hr, xv := fun _ => Or.inr (Or.inr ⟨by simp, rfl⟩), t1 := ?_, t2 := ?_ }
  · intro h1; exact absurd (hxv.t1 h1) (by simp)
  · intro _ h; exact (nomatch h)

/-- **The role invariant of node `i`** (helper rp; helper lcd): its quarter of the role reported `r`; its half of
the sync record `(opn, pin, pk, lt)` (the other is `roleMu`'s); the deposits `M` (deposit `j` of raft's role quarter at
a role `s`, as a number), all at `pin`, open, below the next key `kc`, with the role reported `pin`'s, made once
synced; its halves of the mirror `m` and the pending observation `p` (helper af: with its term `pt`); the synced flag
`sy`, with raft's observer registration once set; `RInv`. (Helper af) A pending change to `Leader` has its term
reached (`termLb`); a frozen sync's read recorded that term; `LdFresh`. (#68 H2b, helper ia: §12.8.f) The answered TimeoutNow's part (`tnPart`, `TnRel`). -/
def roleSI (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ (r : Str) (opn : Bool) (pin : w32) (pk : Option (w32 × Bool × Nat)) (lt kc : Nat) (M : GMap Nat Nat)
      (m : w32) (p : PendObs) (pt sy : Nat),
    roleQ γr i r ∗ ghostVar γo (1 : Qp).half ((opn, pin, pk, lt) : SyncRec) ∗ ghostMapAuth (depN γd) 1 M ∗
    ([∗map] _j ↦ s ∈ M, ∃ st : w32, roleW rc st ∗ ⌜uint.nat st = s⌝) ∗
    ghostVar (mirN γd) (1 : Qp).half m ∗ ghostVar (pndN γd) (1 : Qp).half ((p, pt) : PendV) ∗
    monoNatAuthOwn (synN γd) 1 sy ∗ (⌜sy = 0⌝ ∨ obsRegW rc) ∗
    (⌜∀ x k, p ≠ some (x, stLeader, k)⌝ ∨ gprot.termLb γg i pt) ∗ pvPart γ i r m pk ∗ tnPart γ i r m p pk sy ∗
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
leader report's token; (helper af) at the change's term `T` or later, which the term reached; (#68 H2b, helper ia: §12.8.f
T-8) awaiting its observer (`k = 1`), the observer's flush permit. -/
def antDueS (γ : AntNames) (γg : GNames) (i : SID) (γd : RoleD) (st : w32) (k T : Nat) : IProp GF :=
  iprop(∃ st0 : w32, ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗
    (⌜st ≠ stLeader ∨ k = 1⌝ ∨ ldRec γ γg i T) ∗ (⌜k ≠ 1⌝ ∨ flPm (γ.flo i)))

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
  fun hx hr _ => h hx hr (fun _ _ e => (nomatch e))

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
      pvPart γ i follower stFollower none ∗ tnPart γ i follower stFollower none none 0 ⊢
      roleSI γ γg γr γo γd rc i := by
  iintro ⟨Hq, Ho, Hd, Hm, Hp, Hs, Hpv, Htn⟩
  unfold roleSI
  iexists follower, false, (0 : w32), none, 0, 0, (∅ : GMap Nat Nat), stFollower, none, 0, 0
  iframe Hq Ho Hd Hm Hp Hs Hpv Htn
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
      ghostVar (mirN γd) (1 : Qp).half st ∗ synW γd ∗ pkOut γ i oe st ∗ flPm (γ.fls i) ∗
      ∃ (opn : Bool) (pin : w32) (f : Bool) (q : Nat),
        ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt) : SyncRec) ∗
        ⌜(opn = true → pin = st) ∧ (st = stLeader → old ≠ leader → f = true ∧ old = candidate)⌝ := by
  iintro ⟨#Hsi, Hq, Hx, Hc, Hm, #Hreg, Hsy, #Hoe⟩
  imod inv_acc_timeless roleRN_stateN $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, Htn, %hM⟩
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
  ihave Hpv := pvPart_mono γ i r r m m none (some (m, pendK1 m p, pt)) (fun _ _ _ _ h => pvRel_peek h) $$ Hpv
  ihave ⟨Hsa, %hsyL⟩ := syn_or γd sy (m ≠ stLeader) $$ [Hsa Hsy]
  · iframe
  have hL : m = stLeader → 1 ≤ sy := fun h => hsyL (fun hn => hn h)
  obtain ⟨hR', hlead⟩ := rinv_peek r m p sy hR hL
  -- (#68 H2b, helper ia: §12.8.f T-4) the window reads `Candidate` while a TimeoutNow is answered
  imod tnPart_peek γ i r m p (pendK1 m p) pt sy (max sy 1) (by omega) $$ Htn with ⟨Htn, Hpm⟩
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
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hpv Htn] with -
    · unfold roleSI roleQ
      iexists r, opn, st', some (st', pendK1 st' p, pt), lt, kc, M, st', p, pt, max sy 1
      iframe Hr Ho HM Hw Hmi Hp Hsa Hpv Htn
      isplitr
      · iright; iexact Hreg
      isplitr
      · iexact Hc1
      ipureintro
      refine ⟨fun j s h => ?_, hR', hq st', ldfresh_peek _ _ _ hF⟩
      obtain ⟨a, b, c, d, -⟩ := hdep j s h
      exact ⟨a, b, c, d, by omega⟩
    imodintro
    iframe Hq Hc Hm Hsw Hpk Hpm
    iexists opn, st', pendK1 st' p, pt
    iframe Hx
    ipureintro
    exact ⟨fun _ => rfl, hlead⟩
  · imod ghostVar_update_halves ((false, pin, some (m, pendK1 m p, pt), lt) : SyncRec) γo _ _ $$ Ho Hx
      with ⟨Ho, Hx⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hpv Htn] with -
    · unfold roleSI roleQ
      iexists r, false, pin, some (m, pendK1 m p, pt), lt, kc, M, m, p, pt, max sy 1
      iframe Hr Ho HM Hw Hmi Hp Hsa Hpv Htn
      isplitr
      · iright; iexact Hreg
      isplitr
      · iexact Hc1
      ipureintro
      exact ⟨fun j' s' hj' => absurd ⟨j', s', hj'⟩ hne, hR', hq m, ldfresh_peek _ _ _ hF⟩
    imodintro
    iframe Hq Hc Hm Hsw Hpk Hpm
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
    Hpv, Htn, %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI
    iexists r, opn, pin, some (st, true, q), lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
      roleG γr i a ∗ roleQ γr i b ∗ flTok (γ.fls i) ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗ roleG γr i (roleNameV (uint.nat st)) ∗
      roleQ γr i (roleNameV (uint.nat st)) := by
  iintro ⟨#Hsi, Hx, Hg, Hq, Hft⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, Htn, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  subst opn' pin' lt0
  subst h3
  ihave Hpv := pvPart_mono γ i r _ m m _ none (fun _ _ _ _ h => pvRel_setSync h) $$ Hpv
  -- (#68 H2b, helper ia: §12.8.f T-7) the sync's flush token back: no answer open, or the read is `Candidate`
  ihave Htn := tnPart_fsBack γ i r (roleNameV (uint.nat st)) m p st f q sy
    (fun _ _ _ _ h hf => tnRel_setSync _ rfl h hf) (fun _ _ _ _ _ h => xvRel_setSync _ rfl h) $$ [Htn Hft]
  · iframe
  imod Htn
  obtain ⟨hR', -⟩ := rinv_setSync r m p sy st f hM.2.1
  have hF := ldfresh_close (lt' := lt') st f q hM.2.1 (fun hf => hM.2.2.1 st q (by rw [hf])) hl
  imod role3_update γr i a b r (roleNameV (uint.nat st)) _ $$ [Hg Hq Hr] with ⟨-, Hg, Hq, Hr⟩
  · iframe
  imod ghostVar_update_halves ((opn, pin, none, lt') : SyncRec) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI
    iexists roleNameV (uint.nat st), opn, pin, none, lt', kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
      roleQ γr i old ∗ flTok (γ.fls i) ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleQ γr i old := by
  iintro ⟨#Hsi, Hx, Hq, Hft⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, Htn, %hM⟩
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
  ihave Hpv := pvPart_mono γ i _ _ m m _ none (fun _ _ _ _ h => pvRel_pkNone h) $$ Hpv
  ihave Htn := tnPart_fsBack γ i (roleNameV (uint.nat st)) (roleNameV (uint.nat st)) m p st f q sy
    (fun _ _ _ _ h hf => tnRel_setSync _ rfl h hf) (fun _ _ _ _ _ h => xvRel_pkNone h) $$ [Htn Hft]
  · iframe
  imod Htn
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI roleQ
    iexists roleNameV (uint.nat st), opn, pin, none, lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
    Hpv, Htn, %hM⟩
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
  ihave Htn := tnPart_mono γ i r r m m p p none none sy (max sy 2) (fun _ _ _ _ h => tnRel_sy (by omega) h) $$ Htn
  obtain ⟨hd, hR, hq, hF⟩ := hM
  have hR' : RInv r m p (max sy 2) (pkB none) := by
    obtain ⟨a1, a2, a3, a4⟩ := hR
    refine ⟨fun x y k e => ?_, fun _ => by omega, fun _ _ => a3 hsy (Or.inl rfl), a4⟩
    obtain ⟨b1, b2, -⟩ := a1 x y k e
    exact ⟨b1, b2, fun h => by omega⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI
    iexists r, opn, pin, none, lt, kc, M, m, p, pt, max sy 2
    iframe Hr Ho HM Hw Hmi Hp Hsa Hpv Htn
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


/-- (#68 H2b, helper ia: §12.8.f T-6, T-6') **A sync's flush** (`TnFl`): with its window's permit, at the slot's answered
TimeoutNow `a` not sent, its token made (no answer it must report: none open, or one answered not sent, whose window
read `Candidate`). -/
theorem roleSI_fsFlush (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (a : Option (Bool × SpscNames)) (ha : ∀ k, a ≠ some (true, k)) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ flPm (γ.fls i) ∗ taH γ i a ⊢ |={E}=> taH γ i a ∗ flTok (γ.fls i) := by
  iintro ⟨#Hsi, Hpm, Hta⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart taH
  icases Htn with ⟨%a', %fs, %fo, %xo, Ha, Hfs, Hfo, Hxo, Hxr, Hxv, %hr⟩
  icombine Ha Hta gives %ha'
  obtain ⟨-, ha'⟩ := ha'
  subst ha'
  imod flN_flush (γ.fls i) fs $$ [Hfs Hpm] with ⟨Hfs, Htok, %hfs⟩
  · iframe
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hxo Hxr Hxv] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
    isplitl [Ha Hfs Hfo Hxo Hxr Hxv]
    · unfold tnPart taH
      iexists a', 2, fo, xo
      iframe
      ipureintro; exact tnRel_fsFlush hr hfs ha
    ipureintro; exact hM
  imodintro
  iframe Hta Htok

/-- (helper ia: §12.8.f T-8) **An observer's flush**: with its observation's permit, at the slot's answered TimeoutNow
`a` not sent, its token made (none open, or one answered not sent, so the mirror is `Candidate`). -/
theorem roleSI_foFlush (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (a : Option (Bool × SpscNames)) (ha : ∀ k, a ≠ some (true, k)) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ flPm (γ.flo i) ∗ taH γ i a ⊢ |={E}=> taH γ i a ∗ flTok (γ.flo i) := by
  iintro ⟨#Hsi, Hpm, Hta⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart taH
  icases Htn with ⟨%a', %fs, %fo, %xo, Ha, Hfs, Hfo, Hxo, Hxr, Hxv, %hr⟩
  icombine Ha Hta gives %ha'
  obtain ⟨-, ha'⟩ := ha'
  subst ha'
  imod flN_flush (γ.flo i) fo $$ [Hfo Hpm] with ⟨Hfo, Htok, %hfo⟩
  · iframe
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hxo Hxr Hxv] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
    isplitl [Ha Hfs Hfo Hxo Hxr Hxv]
    · unfold tnPart taH
      iexists a', fs, 2, xo
      iframe
      ipureintro; exact tnRel_foFlush hr hfo ha
    ipureintro; exact hM
  imodintro
  iframe Hta Htok

/-- (helper ia: §12.8.f T-3) **The answered TimeoutNow's end** (its reply reported, the slot's half moving to `none`).
(#68 H2b, helper ib: §12.8.f M-6, §12.8.h) Its receive was reported (the received TimeoutNow's half, `rd`, held by the
reply's obligation since) and its reply too (the report state's half of the mirror at `tnIn = false`): XV gives the
view's `xfer`; the obligation's idle token comes back. -/
theorem roleSI_taEnd (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (a : Option (Bool × SpscNames)) (k : SpscNames) (xm : Bool) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ taH γ i a ∗ ghostVar (γ.rd i) (1 : Qp).half (some k) ∗
      xvH γ i (xm, false) ⊢ |={E}=> taH γ i none ∗ frH γ i ∗ xvH γ i (xm, false) := by
  iintro ⟨#Hsi, Hta, Hk, Hm⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart taH
  icases Htn with ⟨%a', %fs, %fo, %xo, Ha, Hfs, Hfo, Hxo, Hxr, Hxv, %hr⟩
  unfold xvP xvH
  icases Hxv with ⟨%x, %rd, %xm', %tm', Hx, Hm', Hrd, Hfr, %hxv⟩
  iunfold xoB at Hrd
  icases Hrd with ⟨Hrd, Hrd2⟩
  ihave %hrd := ghostVar_agree _ _ _ _ _ $$ Hrd Hk
  subst hrd
  ihave %hmm := ghostVar_agree _ _ _ _ _ $$ Hm' Hm
  simp only [Prod.mk.injEq] at hmm
  obtain ⟨h1, h2⟩ := hmm
  subst xm' tm'
  icases Hfr with (%hn | Hfr)
  · cases hn
  icases Hrd2 with (-  | Hrd2)
  · imod ghostVar_update_halves (none : Option (Bool × SpscNames)) (γ.ta i) _ _ $$ Ha Hta with ⟨Ha, Hta⟩
    imod ghostVar_update_halves (none : Option SpscNames) (γ.rd i) _ _ $$ Hrd Hk with ⟨Hrd, Hk⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hk] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
      isplitl [Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hk]
      · unfold tnPart taH
        iexists none, fs, fo, xo
        iframe Ha Hfs Hfo Hxo Hxr
        isplitl [Hx Hm' Hrd Hk]
        · unfold xvP xoB
          iexists x, none, xm, false
          iframe Hx Hm' Hrd
          isplitl [Hk]; · iright; iexact Hk
          isplitr; · ileft; ipureintro; rfl
          ipureintro
          refine { hxv with xv := fun hx => ?_, t1 := fun h1 => (nomatch h1), t2 := fun _ h => (nomatch h) }
          rcases hxv.xv hx with h1 | h1 | ⟨-, h2⟩
          · exact Or.inl h1
          · cases h1
          · cases h2
        ipureintro; exact tnRel_end hr
      ipureintro; exact hM
    imodintro
    iframe Hta Hfr Hm
  · iexfalso
    iapply ghostVar_three (γ.rd i) (some k) (some k) _
    iframe

/-- (#68 H2b, helper ib: §12.8.f M-3, §12.8.h) **The TimeoutNow's receive reported** (`tnIn := true`), its flight open on
`k` (the slot's half of the answered TimeoutNow at `some (b, k)`): the reply's obligation deposits its idle token (a
second receive of the flight is refuted: the slot's half, the obligation's and a deposited one), and takes the received
TimeoutNow's half at `some k`. -/
theorem roleSI_tnRcv (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (b : Bool) (k : SpscNames) (xm tm : Bool) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ taH γ i (some (b, k)) ∗ frH γ i ∗ frH γ i ∗ xvH γ i (xm, tm) ⊢
      |={E}=> taH γ i (some (b, k)) ∗ frH γ i ∗ ghostVar (γ.rd i) (1 : Qp).half (some k) ∗ xvH γ i (xm, true) := by
  iintro ⟨#Hsi, Hta, Hf1, Hf2, Hm⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart taH
  icases Htn with ⟨%a', %fs, %fo, %xo, Ha, Hfs, Hfo, Hxo, Hxr, Hxv, %hr⟩
  ihave %ha := ghostVar_agree _ _ _ _ _ $$ Ha Hta
  subst ha
  unfold xvP xvH
  icases Hxv with ⟨%x, %rd, %xm', %tm', Hx, Hm', Hrd, Hfr, %hxv⟩
  iunfold xoB at Hrd
  icases Hrd with ⟨Hrd, Hrd2⟩
  ihave %hmm := ghostVar_agree _ _ _ _ _ $$ Hm' Hm
  simp only [Prod.mk.injEq] at hmm
  obtain ⟨h1, h2⟩ := hmm
  subst xm' tm'
  icases Hfr with (%hn | Hfr)
  · subst hn
    icases Hrd2 with (%hn' | Hrd2)
    · exact absurd rfl hn'
    imod ghostVar_update_halves (some k) (γ.rd i) _ _ $$ Hrd Hrd2 with ⟨Hrd, Hrd2⟩
    imod ghostVar_update_halves (xm, true) (γ.xm i) _ _ $$ Hm' Hm with ⟨Hm', Hm⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hf2] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
      isplitl [Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hf2]
      · unfold tnPart taH
        iexists some (b, k), fs, fo, xo
        iframe Ha Hfs Hfo Hxo Hxr
        isplitl [Hx Hm' Hrd Hf2]
        · unfold xvP xoB
          iexists x, some k, xm, true
          iframe Hx Hm' Hrd
          isplitr; · ileft; ipureintro; simp
          isplitl [Hf2]; · iright; iexact Hf2
          ipureintro
          refine { hxv with xv := fun _ => Or.inr (Or.inl rfl), t1 := fun _ => (by simp), t2 := ?_ }
          intro k' h; simp only [Option.some.injEq] at h; subst h; exact ⟨b, rfl⟩
        ipureintro; exact hr
      ipureintro; exact hM
    imodintro
    iframe Hta Hf1 Hrd2 Hm
  · iexfalso
    unfold frH
    iapply ghostVar_three (γ.fr i) true true true
    iframe

/-- (#68 H2b, helper ib: §12.8.f M-4, M-5, M-7) **The mirror moved** by a report (`(xm, tm)` to `(xm', tm')`), as the lent
`Z` shows it may (from the role reported, `roleQ`'s value, and the token, the role invariant's half). -/
theorem roleSI_xm (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (xm tm xm' tm' : Bool) (Z : IProp GF)
    (hZ : ∀ r x, Z ∗ roleQ γr i r ∗ ghostVar (γ.xf i) (1 : Qp).half x ⊢ Z ∗ roleQ γr i r ∗
      ghostVar (γ.xf i) (1 : Qp).half x ∗
      ⌜∀ a rd m pk, XvRel x a rd xm tm r m pk → XvRel x a rd xm' tm' r m pk⌝) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ Z ∗ xvH γ i (xm, tm) ⊢ |={E}=> Z ∗ xvH γ i (xm', tm') := by
  iintro ⟨#Hsi, HZ, Hm⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart
  icases Htn with ⟨%a', %fs, %fo, %xo, Ha, Hfs, Hfo, Hxo, Hxr, Hxv, %hr⟩
  unfold xvP xvH
  icases Hxv with ⟨%x, %rd, %xm0, %tm0, Hx, Hm', Hrd, Hfr, %hxv⟩
  ihave %hmm := ghostVar_agree _ _ _ _ _ $$ Hm' Hm
  simp only [Prod.mk.injEq] at hmm
  obtain ⟨h1, h2⟩ := hmm
  subst xm0 tm0
  ihave ⟨HZ, Hr, Hx, %hh⟩ := hZ r x $$ [HZ Hr Hx]
  · iframe
  imod ghostVar_update_halves (xm', tm') (γ.xm i) _ _ $$ Hm' Hm with ⟨Hm', Hm⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hfr] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
    isplitl [Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hfr]
    · unfold tnPart
      iexists a', fs, fo, xo
      iframe Ha Hfs Hfo Hxo Hxr
      isplitl [Hx Hm' Hrd Hfr]
      · unfold xvP
        iexists x, rd, xm', tm'
        iframe
        ipureintro; exact hh a' rd m pk hxv
      ipureintro; exact hr
    ipureintro; exact hM
  imodintro
  iframe HZ Hm

/-- `roleSI_xm` at a candidate role report or a TimeoutNow's reply (`xfer := xfer || tnIn`, `tnIn := false`). -/
theorem roleSI_xmMerge (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (xm tm : Bool) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ xvH γ i (xm, tm) ⊢ |={E}=> xvH γ i (xm || tm, false) := by
  iintro ⟨#Hsi, Hm⟩
  imod roleSI_xm γ γg γr γo γd rc i E hE xm tm (xm || tm) false iprop(True)
    (fun r x => by iintro ⟨-, Hr, Hx⟩; iframe; ipureintro; exact fun _ _ _ _ h => xvRel_merge h) $$ [Hm] with ⟨-, Hm⟩
  · iframe Hsi Hm
  imodintro; iexact Hm

/-- `roleSI_xm` at a report clearing `xfer` from a role reported other than `candidate` (lent at fraction `q`). -/
theorem roleSI_xmClearR (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (xm tm : Bool) (q : Qp) (r0 : Str) (hr0 : r0 ≠ candidate) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar (γr i) q r0 ∗ xvH γ i (xm, tm) ⊢
      |={E}=> ghostVar (γr i) q r0 ∗ xvH γ i (false, tm) := by
  iintro ⟨#Hsi, Hq, Hm⟩
  iapply roleSI_xm γ γg γr γo γd rc i E hE xm tm false tm (ghostVar (γr i) q r0)
  · intro r x
    unfold roleQ
    iintro ⟨Hq, Hr, Hx⟩
    ihave %h := ghostVar_agree _ _ _ _ _ $$ Hq Hr
    subst h
    iframe
    ipureintro
    intro _ _ _ _ hxv
    exact (xvRel_clearR hr0 hxv).2
  iframe Hsi Hq Hm

/-- `roleSI_xm` at a report clearing `xfer` with raft's half of the token lent at `false` (the election's, after its
close). -/
theorem roleSI_xmClearX (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (xm tm : Bool) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ xfStA γ i false ∗ xvH γ i (xm, tm) ⊢
      |={E}=> xfStA γ i false ∗ xvH γ i (false, tm) := by
  iintro ⟨#Hsi, Hq, Hm⟩
  iapply roleSI_xm γ γg γr γo γd rc i E hE xm tm false tm (xfStA γ i false)
  · intro r x
    unfold xfStA
    iintro ⟨Hq, Hr, Hx⟩
    ihave %h := ghostVar_agree _ _ _ _ _ $$ Hx Hq
    subst h
    iframe
    ipureintro
    intro _ _ _ _ hxv
    exact xvRel_clear id hxv
  iframe Hsi Hq Hm

/-- (#68 H2b, helper ib: §12.8.f M-8, K9) **The transfer's election's `xfer`** read from the role invariant: raft's half
of the token lent at `true`, the report state's half of the mirror at `(xm, tm)`, no TimeoutNow answered open (the slot's
half at `none`): the mirror's `xfer` is set. -/
theorem roleSI_xferH (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (xm tm : Bool) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ xfStA γ i true ∗ taH γ i none ∗ xvH γ i (xm, tm) ⊢
      |={E}=> xfStA γ i true ∗ taH γ i none ∗ xvH γ i (xm, tm) ∗ ⌜xm = true⌝ := by
  iintro ⟨#Hsi, Hb, Hta, Hm⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart taH
  icases Htn with ⟨%a', %fs, %fo, %xo, Ha, Hfs, Hfo, Hxo, Hxr, Hxv, %hr⟩
  ihave %ha := ghostVar_agree _ _ _ _ _ $$ Ha Hta
  subst ha
  unfold xvP xvH xfStA
  icases Hxv with ⟨%x, %rd, %xm0, %tm0, Hx, Hm', Hrd, Hfr, %hxv⟩
  ihave %hmm := ghostVar_agree _ _ _ _ _ $$ Hm' Hm
  simp only [Prod.mk.injEq] at hmm
  obtain ⟨h1, h2⟩ := hmm
  subst xm0 tm0
  ihave %hx := ghostVar_agree _ _ _ _ _ $$ Hx Hb
  subst hx
  have hrd : rd = none := by
    cases h : rd with
    | none => rfl
    | some k' => obtain ⟨_, h'⟩ := hxv.t2 k' h; cases h'
  have htm : tm = false := by
    cases h : tm
    · rfl
    · exact absurd hrd (hxv.t1 h)
  have hxm : xm = true := by
    rcases hxv.xv rfl with h1 | h1 | ⟨h1, -⟩
    · exact h1
    · rw [htm] at h1; cases h1
    · exact absurd rfl h1
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hfr] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
    isplitl [Ha Hfs Hfo Hxo Hxr Hx Hm' Hrd Hfr]
    · unfold tnPart taH
      iexists none, fs, fo, xo
      iframe Ha Hfs Hfo Hxo Hxr
      isplitl [Hx Hm' Hrd Hfr]
      · unfold xvP
        iexists true, rd, xm, tm
        iframe
        ipureintro; exact hxv
      ipureintro; exact hr
    ipureintro; exact hM
  imodintro
  iframe Hb Hta Hm
  ipureintro; exact hxm

/-- (helper ia: §12.8.f T-3, `TnRoleH`) **The role reported while a TimeoutNow is answered and not reported** (the slot's
half of `taH` at `a ≠ none`): `candidate`. -/
theorem roleSI_taRole (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF)
    (i : SID) (E : CoPset) (hE : ↑roleRN ⊆ E) (a : Option (Bool × SpscNames)) (ha : a ≠ none) (role : Str) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ taH γ i a ∗ roleG γr i role ⊢
      |={E}=> taH γ i a ∗ roleG γr i role ∗ ⌜role = candidate⌝ := by
  iintro ⟨#Hsi, Hta, Hg⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart taH
  icases Htn with ⟨%a', %fs, %fo, %xo, Ha, Hfs, Hfo, Hxo, Hxr, Hxv, %hr⟩
  icombine Ha Hta gives %ha'
  obtain ⟨-, ha'⟩ := ha'
  subst ha'
  ihave ⟨%hgr, Hg, Hr⟩ := roleGQ_agree γr i role r $$ [Hg Hr]
  · iframe
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hxo Hxr Hxv] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
    isplitl [Ha Hfs Hfo Hxo Hxr Hxv]
    · unfold tnPart taH
      iexists a', fs, fo, xo
      iframe
      ipureintro; exact hr
    ipureintro; exact hM
  imodintro
  iframe Hta Hg
  ipureintro; rw [hgr]; exact (hr.rc ha).1

/-- (helper lcd) **An observer's report**: with its quarter of raft's role at `st` and the observation of the change
(`due`), the role reported moved to `st`'s and the observation settled (`k := 2`); (helper af) the last leader
report's term `lt'`. -/
theorem roleSI_setObs (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (i : SID) (opn : Bool)
    (pin st st0 : w32) (k T lt lt' : Nat) (a b : Str) :
    inv roleRN (roleSI γ γg γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleW rc st ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗ roleG γr i a ∗ roleQ γr i b ∗
      (⌜k ≠ 1⌝ ∨ flTok (γ.flo i)) ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗ roleW rc st ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, 2), T) : PendV) ∗ roleG γr i (roleNameV (uint.nat st)) ∗
      roleQ γr i (roleNameV (uint.nat st)) := by
  iintro ⟨#Hsi, Hx, Hst, Hd, Hg, Hq, Hft⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, Htn, %hM⟩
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
  ihave Hpv := pvPart_mono γ i r _ m m _ _ (fun _ _ _ _ h => pvRel_setR st (hM.2.1.1 st0 st k rfl).1 h) $$ Hpv
  -- (#68 H2b, helper ia: §12.8.f T-8) the observer's flush token back (or none out, at `k ≠ 1`)
  imod tnPart_foBack γ i r (roleNameV (uint.nat st)) m st0 st k none sy
    (fun _ _ _ _ h hk => tnRel_setObs _ rfl hM.2.1 h hk)
    (fun _ _ _ _ _ h => xvRel_setObs _ (by rw [(hM.2.1.1 st0 st k rfl).1]) h) $$ [Htn Hft] with Htn
  · iframe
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI
    iexists roleNameV (uint.nat st), opn, pin, none, lt', kc, M, m, some (st0, st, 2), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, k), T) : PendV) ∗ roleQ γr i (roleNameV (uint.nat st)) ∗
      (⌜k ≠ 1⌝ ∨ flTok (γ.flo i)) ⊢
    |={⊤}=> ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
      ghostVar (pndN γd) (1 : Qp).half ((some (st0, st, 2), T) : PendV) ∗ roleQ γr i (roleNameV (uint.nat st)) ∗
      ⌜st = stLeader → k = 1 → T ≤ lt⌝ := by
  iintro ⟨#Hsi, Hx, Hd, Hq, Hft⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, Htn, %hM⟩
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
  imod tnPart_foBack γ i _ _ m st0 st k none sy (fun _ _ _ _ h _ => tnRel_obsDone h) (fun _ _ _ _ _ h => h)
    $$ [Htn Hft] with Htn
  · iframe
  imod ghostVar_update_halves ((some (st0, st, 2), T) : PendV) (pndN γd) _ _ $$ Hp Hd with ⟨Hp, Hd⟩
  ihave #Hc1' := c1_keep γg i st0 st k 2 T $$ Hc1
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI roleQ
    iexists roleNameV (uint.nat st), opn, pin, none, lt, kc, M, m, some (st0, st, 2), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
    Hpv, Htn, %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI roleQ
    iexists r, opn, pin, none, lt, kc, M, m, some (st0, stLeader, k), T, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
    #Hc1, Hpv, Htn, %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hst Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI roleQ
    iexists r, true, st, none, lt, kc + 1, M.insert kc (uint.nat st), m, p, pt, sy
    iframe Hr Ho HM Hmi Hp Hsa Hsr Hpv Htn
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
    #Hc1, Hpv, Htn, %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI roleQ
    iexists a, opn, st', pk, lt0, kc, M.delete j, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
    (o : Option (Nat × Nat × Nat × Nat)) (d : Dur) (Q : IProp GF) :
    pvStA (GF := GF) γ i o ∗ pvPart γ i r m pk ∗ epN γ i d ∗ Q ⊢
      |==> (pvStA γ i none ∗ pvPart γ i r m' pk ∗ epN γ i d ∗ Q) := by
  unfold pvStA pvPart epN
  iintro ⟨Ho, ⟨%c, %cl, %R, %sn, Hc, Hcl, HR, Hsn, %hr⟩, ⟨%o', Ho', %hok⟩, HQ⟩
  imod pv3_update γ i o c o' none $$ [Ho Hc Ho'] with ⟨-, Ho, Hc, Ho'⟩
  · isplitl [Ho]; · iexact Ho
    isplitl [Hc]; · iexact Hc
    iexact Ho'
  imod mono_nat_own_update (closeCl c cl) (closeCl_le c cl) $$ Hcl with ⟨Hcl, -⟩
  imodintro
  iframe Ho HQ
  isplitl [Hc Hcl HR Hsn]
  · iexists none, closeCl c cl, R, sn; iframe; ipureintro; exact pvRel_close m' hr
  iexists none; iframe; ipureintro; exact epOk_none d

/-- **An open** (`pvOpen`, the mirror at `Candidate`, the node's stores at the state `s`): the previous epoch closed,
the next one opened at the closed counter with its record. -/
theorem pv_open3 (γ : AntNames) (i : SID) (r : Str) (pk : Option (w32 × Bool × Nat))
    (o : Option (Nat × Nat × Nat × Nat)) (d : Dur) (s : SState) (hd : d.term = s.term ∧ d.log = s.log) :
    pvStA (GF := GF) γ i o ∗ pvPart γ i r stCandidate pk ∗ epN γ i d ⊢
      |==> (∃ e : Nat, pvStA γ i (some (e, s.term + 1, s.log.length, lastTerm s.log)) ∗
        pvPart γ i r stCandidate pk ∗ epN γ i d ∗ pvRdA γ i e (s.term + 1) s.log.length (lastTerm s.log)) := by
  iintro ⟨H1, H2, H3⟩
  imod pv_close3 γ i r stCandidate stCandidate pk o d iprop(True)
    $$ [H1 H2 H3] with ⟨Ho, Hp, He, -⟩
  · iframe
  unfold pvStA pvPart epN pvRdA
  icases Hp with ⟨%c, %cl, %R, %sn, Hc, Hcl, HR, Hsn, %hr⟩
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
  isplitl [Hc Hcl HR Hsn]
  · iexists _, cl, _, sn; iframe; ipureintro; exact hr'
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
  iintro ⟨⟨%c, %cl, %R, %sn, Hc, Hcl, HR, Hsn, %hr⟩, #Hrd⟩
  ihave %hl := ghost_map_lookup $$ HR Hrd
  have hle := hr.1 e _ hl
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hcl
  rcases c with _ | ⟨e', T', li', lt'⟩
  · have := (hr.2.1 rfl).1 e _ hl
    imodintro
    isplitl [Hc Hcl HR Hsn]
    · iexists none, cl, R, sn; iframe; ipureintro; exact hr
    iright; iapply monoNatLbOwn_le (e + 1) (by omega) $$ Hlb
  · obtain ⟨he', -, -, -, -⟩ := hr.2.2 e' T' li' lt' rfl
    by_cases hee : e = e'
    · subst hee
      obtain ⟨hr', hsn⟩ := pvRel_seen hr rfl
      imod mono_nat_own_update (e + 1) hsn $$ Hsn with ⟨Hsn, #Hsl⟩
      imodintro
      isplitl [Hc Hcl HR Hsn]
      · iexists _, cl, R, (e + 1); iframe; ipureintro; exact hr'
      ileft; iexact Hsl
    · imodintro
      isplitl [Hc Hcl HR Hsn]
      · iexists _, cl, R, sn; iframe; ipureintro; exact hr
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
    Hpv, Htn, %hM⟩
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
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI roleQ
    iexists candidate, opn, pin, none, lt, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
    Hpv, Htn, %hM⟩
  imod ant_epAcc ac ac.γ rfl k i hik (⊤ \ ↑roleRN) (by unfold antN roleRN; solve_ndisj) $$ Hinv
    with ⟨%d, Hep, Hecl⟩
  -- (#68 H2b, helper hx: §12.8.d K10) the election's report takes the TimeoutNow token back (`false`)
  imod tnPart_xfOff ac.γ i r m p pk sy b $$ [Hxb Htn] with ⟨Hxb, Htn⟩
  · iframe
  imod pv_close3 ac.γ i r m m pk o d (xfStA ac.γ i false) $$ [Hpo Hpv Hep Hxb]
    with ⟨Hpo, Hpv, Hep, Hxb⟩
  · iframe
  imod Hecl $$ Hep with -
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
      Hpv, HtP, %hM⟩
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
    -- (#68 H2b, helper ia: §12.8.f T-9) and is refuted while a TimeoutNow is answered, not sent (raft's half parked)
    ihave Htb : (|==> ((⌜st = stCandidate⌝ ∨ xfStA γn i false) ∗ pvPart γn i r m pk ∗
        tnPart γn i r st (some (m, st, if m = st then 2 else if 1 ≤ sy then 1 else 0)) pk sy ∗
        (⌜(if m = st then 2 else if 1 ≤ sy then 1 else 0) ≠ 1⌝ ∨ flPm (γn.flo i)))) $$ [Htb Hpv HtP]
    · icases Htb with (%h | ⟨%b, Hb⟩)
      · imod tnPart_storeC γn i r m pk sy st _ h $$ HtP with ⟨HtP, Hpm⟩
        imodintro; iframe Hpv HtP Hpm; ileft; ipureintro; exact h
      · rw [hel.tn b]
        imod tnPart_storeX γn i r m pk sy st _ b $$ [Hb HtP] with ⟨Hb, HtP, Hpm⟩
        · iframe
        imodintro; iframe Hpv HtP Hpm; iright; iexact Hb
    imod Htb with ⟨Htb, Hpv, HtP, Hpm⟩
    imod ant_epAcc ac γn h1 k i hik _ antN_law $$ Hinv with ⟨%d, Hep, Hecl⟩
    ihave Hc3 : (|==> (pvStA γn i none ∗ pvPart γn i r st pk ∗ epN γn i d ∗ (⌜st = stCandidate⌝ ∨ xfStA γn i false)))
      $$ [Hpo Hpv Hep Htb]
    · icases Htb with (%h | Hb)
      · imod pv_close3 γn i r m st pk o d iprop(True)
          $$ [Hpo Hpv Hep] with ⟨Hpo, Hpv, Hep, -⟩
        · iframe
        imodintro; iframe; ileft; ipureintro; exact h
      · imod pv_close3 γn i r m st pk o d (xfStA γn i false) $$ [Hpo Hpv Hep Hb]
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
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hpv HtP] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, st, some (m, st, if m = st then 2 else if 1 ≤ sy then 1 else 0),
        s.term, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv HtP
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
    isplitl [Hrd Hpm]
    · iexists m; iframe Hrd Hpm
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
    icases Hdue with ⟨%st0, Hd, #Hld, -⟩
    imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
    iunfold roleSI at HS
    icases HS with ⟨%r, %opn, %pin, %pk, %lt, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, -,
      Hpv, Htn, %hM⟩
    icombine Hp Hd gives %hp
    obtain ⟨-, hp⟩ := hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hp, hpt⟩ := hp
    subst hp; subst pt
    have hR' := rinv_back r m sy (pkB pk) st0 st k hk hM.2.1
    ihave Htn := tnPart_mono γn i r r m m _ none pk pk sy sy (fun _ _ _ _ h => tnRel_ready hk h) $$ Htn
    imod ghostVar_update_halves ((none, s.term) : PendV) (pndN γd) _ _ $$ Hp Hd with ⟨Hp, Hd⟩
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, m, none, s.term, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
      Hpv, Htn, %hM⟩
    icombine Hmi Hm gives %hm
    obtain ⟨-, hm⟩ := hm
    subst hm
    imod ant_epAccS ac γn γ h1 h2 γa hlk k i hik rc s _ epS_masks.1 epS_masks.2.1 epS_masks.2.2.1 epS_masks.2.2.2
      $$ [Hinv Hcr Hdi Hg Hsv] with ⟨Hsv, %d, %hd, Hep, Hecl⟩
    · iframe Hinv Hcr Hdi Hg Hsv
    imod pv_open3 γn i r pk o d s hd $$ [Hpo Hpv Hep] with ⟨%e, Hpo, Hpv, Hep, #Hrd⟩
    · iframe
    ihave Htn := tnPart_mono γn i r r _ stCandidate p p pk pk sy sy (fun _ _ _ _ h => tnRel_cand h) (fun _ _ _ _ _ h => xvRel_cand h) $$ Htn
    imod Hecl $$ Hep with -
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, stCandidate, p, pt, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hpv Htn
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
    (Q : Nat → IProp GF) (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role)))
    (γo : GName) (γd : RoleD) (rc : RCtx GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ∗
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
  iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, Hold, HK, Hk⟩
  iapply antV_reportKeepX ac hs hL hE' γa γr k i hik hk (evRoleV role) (fun v => roleV v role)
    (by show go!"role" ≠ go!"boot"; decide) _ iprop(roleQ γr i role ∗ K') hC r hfit Q
  iframe Hinv Hg Hold HK Hrd
  -- (#68 H2b, helper ib: §12.8.f M-4, M-7) the mirror moves with the view: a follower's clears `xfer` (the role reported
  -- `follower`, so the token is `false`, XQ), a candidate's merges `tnIn` into it
  iintro %r' %v Hb Hxv ⟨Hro, HK⟩
  rcases hrole with rfl | rfl
  · imod roleSI_xmClearR ac.γ ac.γg γr γo γd rc i ⊤ (fun _ _ => CoPset.mem_full) v.xfer v.tnIn (1 : Qp).half.half follower
      (by unfold follower candidate; decide) $$ [Hro Hxv] with ⟨Hro, Hxv⟩
    · unfold roleQ; iframe Hsi Hro Hxv
    ihave Hro : roleQ γr i follower $$ [Hro]
    · unfold roleQ; iexact Hro
    iapply Hk $$ %r' [Hb Hxv] Hro HK
    iapply Hb
    have e : ((roleV v follower).xfer, (roleV v follower).tnIn) = (false, v.tnIn) := by
      simp only [roleV, if_true, Prod.mk.injEq, _root_.true_and]
      rw [if_neg (by unfold follower candidate; decide)]
    rw [e]; iexact Hxv
  · imod roleSI_xmMerge ac.γ ac.γg γr γo γd rc i ⊤ (fun _ _ => CoPset.mem_full) v.xfer v.tnIn $$ [Hxv] with Hxv
    · iframe Hsi Hxv
    iapply Hk $$ %r' [Hb Hxv] Hro HK
    iapply Hb
    have e : ((roleV v candidate).xfer, (roleV v candidate).tnIn) = (v.xfer || v.tnIn, false) := by
      simp only [roleV, if_true, Prod.mk.injEq, _root_.and_true]
      rw [if_neg (by unfold follower candidate; decide)]
    rw [e]; iexact Hxv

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
