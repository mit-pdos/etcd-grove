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

(helper rw, 2026-11-30) Also proved here:
* `ant_winView`: **a write's window against the tracer's view**: the deployment keeps raft's crash token
  (`inv antCrN (srvCrashTok rc)`), so it opens raft's crash state itself and reads, against the quarters a
  window lends (`srvVPq`, `stVq`), that the view's log and vote term are the window's state's, its stored
  term and candidate the stable store's, coupled to the state (`termDurOk`, `voteMatches`) (`ant_durPeek`,
  `durBody_peek`);
* `ant_obsLaw`: **the deployment's `obsLaw`** (raft observes only roles, `obsArg_role`), its leader case by
  `LeadAcc` (`repAcc_frame`).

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
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗
      (∀ (r' : Nat) (v : NodeV) (x : RegV), regF ac.γ i r' x -∗ ⌜x.2.1 = f v⌝ -∗ idleTok ac i r' (f v) -∗
        ⧗ r' -∗ armH γa i none -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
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
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iapply antV_report ac hs hL hE' γa γr k i hik hk ev f hboot P _ hC r hfit Q
  iframe Hinv Hg Hrdy HP
  iintro %r' %v %x - - Hidle Hrs Harm ⟨%hann, Hrole, #Hvt, HPo⟩
  iapply Hk $$ %r' [Hidle Hrs Harm Hrole] HPo
  iunfold antRV
  iexists f v
  iframe Hidle Hrs Harm Hrole Hvt
  ipureintro; exact hann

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

/-- **The window's state against the image** (helper rw): with raft's crash token in the deployment's
invariant, a quarter of raft's views of its state `s` (pending steps `tp`, `dp`) and of its stable store `D`
(what a write's window lends) and the client's quarter of the image `m`: the image's log and vote term are
`s`'s, its stored term and candidate `D`'s, and `D` is coupled to `s` (`termDurOk`, `voteMatches`). -/
theorem ant_durPeek [sem : go.Semantics] (γ : GNames) (rc : RCtx GF) (i : SID) (E : CoPset) (hE1 : ↑antCrN ⊆ E)
    (hE2 : ↑durN ⊆ E \ ↑antCrN) (hE3 : ↑gprotN ⊆ (E \ ↑antCrN) \ ↑durN)
    (s : SState) (tp : Option TermPend) (dp : Option DiscPend) (D : StableAbs) (g : w64) (m : Img) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ gprot.Inv γ ∗ srvVPq rc s tp dp ∗ stVq rc D g ∗
      imgQ γ i m ⊢
    |={E}=> srvVPq rc s tp dp ∗ stVq rc D g ∗ imgQ γ i m ∗
      ⌜m.log = s.log ∧ m.vterm = s.vterm ∧ m.ub = curTermD D ∧ m.sc = candD D ∧ termDurOk D s tp ∧
        voteMatches D s ∧ s.term < 2 ^ 62 ∧ s.log.length < 2 ^ 62⌝ := by
  iintro ⟨#Hc, #Hd, #Hg, Hv, Hs, Hq⟩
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
  unfold srvVPq
  icombine Hsv Hv gives %h1
  have e1 := h1.2
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl, rfl⟩ := e1
  unfold stVq
  icombine Hst Hs gives %h2
  have e2 := h2.2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, -⟩ := e2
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
  iframe Hv Hs Hq
  ipureintro
  exact ⟨hpk.1, hpk.2.1, hm'.1, hm'.2, hX.2, hX.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩

/-- **A window's state against the tracer's view** (helper rw; item 1 of "Helper tv", its state half): with
raft's crash token in the deployment's invariant, the quarters of raft's views a write's window lends (its
state `s`, its stable store `D`) and the tracer's half of its view `v` (idle: the invariant's view is `v`,
whose stores' contents the image holds, `ImgD`): `v`'s log and vote term are `s`'s, its stored term and
candidate `D`'s, and `D` is coupled to `s` (`termDurOk`, `voteMatches`; with no term step pending, `v`'s
term is `s`'s, `termDurOk_none`). -/
theorem ant_winView [sem : go.Semantics] (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (hE1 : ↑antCrN ⊆ E \ ↑antN) (hE2 : ↑durN ⊆ (E \ ↑antN) \ ↑antCrN)
    (hE3 : ↑gprotN ⊆ ((E \ ↑antN) \ ↑antCrN) \ ↑durN) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (rc : RCtx GF) (v : NodeV) (s : SState) (tp : Option TermPend) (dp : Option DiscPend) (D : StableAbs)
    (g : w64) :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗
      srvVPq rc s tp dp ∗ stVq rc D g ⊢
    |={E}=> viewH ac.γ i v ∗ srvVPq rc s tp dp ∗ stVq rc D g ∗
      ⌜v.dur.log = s.log ∧ v.dur.vterm = s.vterm ∧ v.dur.term = curTermD D ∧ v.dur.vcand = candD D ∧
        termDurOk D s tp ∧ voteMatches D s ∧ s.term < 2 ^ 62 ∧ s.log.length < 2 ^ 62⌝ := by
  iintro ⟨#Hinv, #Hc, #Hd, #Hg, Hv, Hsv, Hst⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨⟨%M, HM, %hM⟩, Harm⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  ihave ⟨Hq, Hqcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ HM
  -- the tracer's view is the invariant's
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, %hn, Hcs⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  imod ant_durPeek ac.γg rc i (E \ ↑antN) hE1 hE2 hE3 s tp dp D g (M i) $$ [Hc Hd Hg Hsv Hst Hq]
    with ⟨Hsv, Hst, Hq, %hpk⟩
  · iframe Hc Hd Hg Hsv Hst Hq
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
    iframe Harm
    iexists M
    iframe HM
    ipureintro; exact hM
  imodintro
  iframe Hv Hsv Hst
  ipureintro
  have hd := (hM i hi).2
  unfold ImgD durs at hd
  rw [hvv] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpk
  exact ⟨d1.symm.trans p1, d3.symm.trans p2, d2.symm.trans p3, d4.symm.trans p4, p5, p6, p7, p8⟩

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
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ⊢
    emitStep (antSCV ac γa γr k i) ev r
      (fun r' => iprop(W ∗ antAr γa i (wop w) ∗ (antCl γa i (wop w) ={⊤}=∗ antRV ac γa γr i r'))) := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP⟩
  iapply antV_report ac hs hL hE' γa γr k i hik hk ev (fun v => { v with ann := some w }) hboot P _ hC r hfit
  iframe Hinv Hg Hrdy HP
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

/-! ## The role protocol (helper rp)

The role reported (`lastRole`, the ghost variable `γr i`) is split three ways: the report state's half
(`antRV`'s `roleG`), `roleMu`'s quarter (`antRoleR`) and a quarter in the deployment's **role invariant**
(`roleSI`). A write's wrapper, holding its window's quarter of raft's role (`roleW rc st`), syncs the role
before its report (`beforeWrite` → `syncRole`); its sync, having read raft's role with the `state` cell's
half lent (`Raft.State()`'s third form: the role read is the window's), **deposits** the window's quarter in
the invariant once the role reported is `st`'s (`roleSI_deposit`), and its report withdraws it
(`roleSI_withdraw`): while a quarter is deposited, the role reported is the deposit's (a report changing it
must agree with the deposit: `roleSI_set`'s `hK`). Raft changes its role only with its whole role ghost, so a
deposit also pins raft's role; the invariant needs nothing of raft for that. A sync's report comes after its
read (`roleMu` held): the record `(opn, pin)` (halves: `roleMu`'s and the invariant's) is closed (`opn =
false`) at a read that finds no deposit, so no deposit is made until the reader's report (a deposit needs
`roleMu`'s half to open it), and when a deposit is found, `pin` is the role read (`roleSI_peek`). -/

/-- A quarter of node `i`'s role reported (`roleMu`'s, and the role invariant's). -/
def roleQ (γr : SID → GName) (i : SID) (role : Str) : IProp GF := ghostVar (γr i) (1 : Qp).half.half role

/-- The namespace of the deployment's role invariants. -/
def roleRN : Namespace := nroot .@ "hraftantrole"

/-- **The role invariant of node `i`** (helper rp): its quarter of the role reported `r`; its half of the sync
record `(opn, pin)` (the other is `roleMu`'s); the deposits `M` (deposit `j` of raft's role quarter at a role
`s`, as a number), all at `pin`, open, below the next key `kc`, with the role reported `pin`'s. -/
def roleSI (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ (r : Str) (opn : Bool) (pin : w32) (kc : Nat) (M : GMap Nat Nat),
    roleQ γr i r ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ ghostMapAuth γd 1 M ∗
    ([∗map] _j ↦ s ∈ M, ∃ st : w32, roleW rc st ∗ ⌜uint.nat st = s⌝) ∗
    ⌜∀ j s, M.lookup j = some s → j < kc ∧ opn = true ∧ s = uint.nat pin ∧ r = roleNameV (uint.nat pin)⌝)

instance roleSI_timeless γr γo γd rc i : Timeless (roleSI (GF := GF) γr γo γd rc i) := by
  unfold roleSI roleQ roleW; infer_instance

/-- **`roleMu`'s ghost content** (`TracerCtx.roleR`): its quarter of the role reported and its half of the
sync record. -/
def antRoleR (γr : SID → GName) (γo : GName) (i : SID) : GoString → IProp GF :=
  fun role => iprop(roleQ γr i role ∗ ∃ x : Bool × w32, ghostVar γo (1 : Qp).half x)

/-- **A deposit** of raft's role quarter at `st` (the depositor's token). -/
def depTok (γd : GName) (st : w32) : IProp GF := iprop(∃ j : Nat, j ↪[γd] (uint.nat st))

theorem roleNameV_inj_w32 {a b : w32} (h : uint.nat a = uint.nat b) : a = b := by word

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

/-- A quarter of raft's role agrees with the `state` cell's half. -/
theorem roleW_agree_half (rc : RCtx GF) (a b : w32) :
    roleW rc a ∗ ghostVar rc.dur.role (1 : Qp).half b ⊢
      ⌜a = b⌝ ∗ roleW rc a ∗ ghostVar rc.dur.role (1 : Qp).half b := by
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

/-- **The role invariant's allocation** (node `i`, role reported `follower`, `lastRole`'s initial value):
from the invariant's quarter, the invariant, and `roleMu`'s half of the sync record. -/
theorem roleSI_alloc (γr : SID → GName) (rc : RCtx GF) (i : SID) (E : CoPset) :
    roleQ γr i follower ⊢ |={E}=> ∃ γo γd : GName, inv roleRN (roleSI γr γo γd rc i) ∗
      ∃ x : Bool × w32, ghostVar γo (1 : Qp).half x := by
  iintro Hq
  imod ghostVar_alloc ((false, (0 : w32)) : Bool × w32) with ⟨%γo, Ho⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Nat) with ⟨%γd, Hd⟩
  ihave ⟨Ho1, Ho2⟩ := (ghostVar_split_half γo 1 ((false, (0 : w32)) : Bool × w32)).1 $$ Ho
  imod inv_alloc roleRN E (roleSI γr γo γd rc i) $$ [Hq Ho1 Hd] with #Hi
  · inext
    unfold roleSI
    iexists follower, false, (0 : w32), 0, (∅ : GMap Nat Nat)
    iframe Hq Ho1 Hd
    isplitr
    · iapply BigSepM.bigSepM_empty.2; iempintro
    ipureintro
    intro j s h
    simp at h
  imodintro
  iexists γo, γd
  iframe Hi
  iexists _
  iexact Ho2

/-- **A role report's update** of the three parts of the role reported to `role`, keeping the invariant: the
reporter's `K` shows that, were a deposit open at `pin` (its quarter `roleW rc pin` in hand), `role` is
`pin`'s (`hK`: from the sync record read at the reporter's peek, or from an observer's own quarter). -/
theorem roleSI_set (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) (a b role : Str) (K : IProp GF)
    (hK : ∀ (opn : Bool) (pin : w32), K ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin ⊢
      ⌜opn = true → role = roleNameV (uint.nat pin)⌝ ∗ K ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin) :
    inv roleRN (roleSI γr γo γd rc i) ∗ K ∗ roleG γr i a ∗ roleQ γr i b ⊢
      |={⊤}=> K ∗ roleG γr i role ∗ roleQ γr i role := by
  iintro ⟨#Hsi, HK, Hg, Hq⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %kc, %M, Hr, Ho, HM, Hw, %hM⟩
  have hdec : (∃ j s, M.lookup j = some s) ∨ ¬ (∃ j s, M.lookup j = some s) := Classical.em _
  rcases hdec with ⟨j, s, hj⟩ | hne
  · obtain ⟨-, hop, hs, -⟩ := hM j s hj
    ihave ⟨Hwj, Hwcl⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : Nat) (s : Nat) =>
      iprop(∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝)) ((gmap_get?_eq M j).trans hj)).1 $$ Hw
    icases Hwj with ⟨%st, Hwj, %hst⟩
    have hp : st = pin := roleNameV_inj_w32 (hst.trans hs)
    subst hp
    ihave ⟨%hk, HK, Ho, Hwj⟩ := hK opn st $$ [HK Ho Hwj]
    · iframe
    ihave Hw := Hwcl $$ [Hwj]
    · iexists st; iframe Hwj; ipureintro; exact hst
    imod role3_update γr i a b r role _ $$ [Hg Hq Hr] with ⟨-, Hg, Hq, Hr⟩
    · iframe
    imod Hclose $$ [Hr Ho HM Hw] with -
    · unfold roleSI
      iexists role, opn, st, kc, M
      iframe Hr Ho HM Hw
      ipureintro
      intro j' s' hj'
      obtain ⟨h1, h2, h3, -⟩ := hM j' s' hj'
      exact ⟨h1, h2, h3, hk h2⟩
    imodintro
    iframe
  · imod role3_update γr i a b r role _ $$ [Hg Hq Hr] with ⟨-, Hg, Hq, Hr⟩
    · iframe
    imod Hclose $$ [Hr Ho HM Hw] with -
    · unfold roleSI
      iexists role, opn, pin, kc, M
      iframe Hr Ho HM Hw
      ipureintro
      intro j' s' hj'
      exact absurd ⟨j', s', hj'⟩ hne
    imodintro
    iframe

/-- **A sync's read** (at the peek, the `state` cell's half of raft's role at `st` lent): the sync record, with
`roleMu`'s half, is closed if no deposit is open, and otherwise open at the role read. -/
theorem roleSI_peek (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) (x : Bool × w32) (st : w32) :
    inv roleRN (roleSI γr γo γd rc i) ∗ ghostVar γo (1 : Qp).half x ∗ ghostVar rc.dur.role (1 : Qp).half st ⊢
      |={⊤ \ ↑github_com.hashicorp.raft.stateN}=> ghostVar rc.dur.role (1 : Qp).half st ∗
        ∃ (opn : Bool) (pin : w32), ghostVar γo (1 : Qp).half (opn, pin) ∗ ⌜opn = true → pin = st⌝ := by
  iintro ⟨#Hsi, Hx, Hc⟩
  imod inv_acc_timeless roleRN_stateN $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %kc, %M, Hr, Ho, HM, Hw, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  subst hx
  have hdec : (∃ j s, M.lookup j = some s) ∨ ¬ (∃ j s, M.lookup j = some s) := Classical.em _
  rcases hdec with ⟨j, s, hj⟩ | hne
  · obtain ⟨-, hop, hs, -⟩ := hM j s hj
    ihave ⟨Hwj, Hwcl⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : Nat) (s : Nat) =>
      iprop(∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝)) ((gmap_get?_eq M j).trans hj)).1 $$ Hw
    icases Hwj with ⟨%st', Hwj, %hst⟩
    have hp : st' = pin := roleNameV_inj_w32 (hst.trans hs)
    subst hp
    ihave ⟨%hc, Hwj, Hc⟩ := roleW_agree_half rc st' st $$ [Hwj Hc]
    · iframe
    subst hc
    ihave Hw := Hwcl $$ [Hwj]
    · iexists st'; iframe Hwj; ipureintro; exact hst
    imod Hclose $$ [Hr Ho HM Hw] with -
    · unfold roleSI
      iexists r, opn, st', kc, M
      iframe Hr Ho HM Hw
      ipureintro; exact hM
    imodintro
    iframe Hc
    iexists opn, st'
    iframe Hx
    ipureintro; intro; rfl
  · imod ghostVar_update_halves ((false, pin) : Bool × w32) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
    imod Hclose $$ [Hr Ho HM Hw] with -
    · unfold roleSI
      iexists r, false, pin, kc, M
      iframe Hr Ho HM Hw
      ipureintro
      intro j' s' hj'
      exact absurd ⟨j', s', hj'⟩ hne
    imodintro
    iframe Hc
    iexists false, pin
    iframe Hx
    ipureintro; intro h; cases h

/-- **A deposit** (a writer's sync, its role reported `st`'s): raft's role quarter `roleW rc st` into the
invariant, the sync record open at `st`; the depositor's token back. -/
theorem roleSI_deposit (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) (old : Str) (opn : Bool)
    (pin st : w32) (hp : opn = true → pin = st) (h : old = roleNameV (uint.nat st)) :
    inv roleRN (roleSI γr γo γd rc i) ∗ roleQ γr i old ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc st ⊢
      |={⊤}=> roleQ γr i old ∗ ghostVar γo (1 : Qp).half (true, st) ∗ depTok γd st := by
  iintro ⟨#Hsi, Hq, Hx, Hst⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn', %pin', %kc, %M, Hr, Ho, HM, Hw, %hM⟩
  icombine Ho Hx gives %hx
  obtain ⟨-, hx⟩ := hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2⟩ := hx
  subst opn' pin'
  unfold roleQ
  icombine Hr Hq gives %hr
  obtain ⟨-, hr⟩ := hr
  subst hr
  imod ghostVar_update_halves ((true, st) : Bool × w32) γo _ _ $$ Ho Hx with ⟨Ho, Hx⟩
  have hfresh : M.lookup kc = none := by
    cases hk : M.lookup kc with
    | none => rfl
    | some s => exact absurd (hM kc s hk).1 (Nat.lt_irrefl _)
  imod ghost_map_insert kc (uint.nat st) hfresh $$ HM with ⟨HM, Htok⟩
  imod Hclose $$ [Hr Ho HM Hw Hst] with -
  · unfold roleSI roleQ
    iexists r, true, st, kc + 1, M.insert kc (uint.nat st)
    iframe Hr Ho HM
    isplitl [Hw Hst]
    · iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (s : Nat) =>
        iprop(∃ st : w32, roleW (GF := GF) rc st ∗ ⌜uint.nat st = s⌝)) ((gmap_get?_eq M kc).trans hfresh)).2
      iframe Hw
      iexists st; iframe Hst; ipureintro; rfl
    ipureintro
    intro j s hj
    by_cases hkj : kc = j
    · subst hkj
      rw [GMap.lookup_insert] at hj
      cases hj
      exact ⟨by omega, rfl, rfl, h⟩
    · rw [GMap.lookup_insert_ne M (uint.nat st) hkj] at hj
      obtain ⟨h1, h2, h3, -⟩ := hM j s hj
      have : pin = st := hp h2
      subst this
      exact ⟨by omega, rfl, h3, h⟩
  imodintro
  iframe Hq Hx
  unfold depTok
  iexists kc
  iexact Htok

/-- **A withdrawal** (a writer's report): with the deposit's token and the report state's half of the role
reported `a`, the quarter back, and `a` is the deposit's role. -/
theorem roleSI_withdraw (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) (a : Str) (st : w32) :
    inv roleRN (roleSI γr γo γd rc i) ∗ depTok γd st ∗ roleG γr i a ⊢
      |={⊤}=> roleW rc st ∗ roleG γr i a ∗ ⌜a = roleNameV (uint.nat st)⌝ := by
  iintro ⟨#Hsi, Htok, Hg⟩
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %kc, %M, Hr, Ho, HM, Hw, %hM⟩
  unfold depTok
  icases Htok with ⟨%j, Htok⟩
  icombine HM Htok gives %hj'
  have hj := (gmap_get?_eq M j).trans hj'
  obtain ⟨-, -, hs, hrp⟩ := hM j _ hj'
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
  imod Hclose $$ [Hr Ho HM Hw] with -
  · unfold roleSI roleQ
    iexists a, opn, st', kc, M.delete j
    iframe Hr Ho HM Hw
    ipureintro
    intro j' s' hj''
    by_cases hjj : j = j'
    · subst hjj
      rw [GMap.lookup_delete] at hj''
      cases hj''
    · rw [GMap.lookup_delete_ne M hjj] at hj''
      exact hM j' s' hj''
  imodintro
  iframe Hwj Hg
  ipureintro; exact hrp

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


/-- **The leader report's acceptance** (what `ant_syncLaw`/`ant_obsLaw` take): from the leader's facts `LF` (the
mirror at `Leader`), the role last reported `old` (not `leader`, `roleMu`'s quarter), the reporter's `K` (as in
`roleSI_set`, at `leader`), the node's readiness and the protocol's invariants, the report `role leader`
accepted at the view found, the role reported moved to `leader`. Not yet proved (`notes/hraft-antithesis-h2-refinement.md`
§8, "Helper rp": `sim_roleLeader` needs the view a candidate's at the election's term, which needs raft to say that
its candidacy made its election write). -/
def LeadAcc (ac : AntCtx GF) (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) (LF : SID → IProp GF) :
    Prop :=
  ∀ (old : Str) (K : IProp GF), old ≠ leader →
    (∀ (opn : Bool) (pin : w32), K ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin ⊢
      ⌜opn = true → leader = roleNameV (uint.nat pin)⌝ ∗ K ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin) →
    RepAcc ac γr i (evRoleV leader) (fun v => { v with role := leader, xfer := false })
      iprop(LF i ∗ roleQ γr i old ∗ K ∗ tokF ac.γ (.ready (nameOf i)) ∗ gprot.Inv ac.γg ∗
        inv roleRN (roleSI γr γo γd rc i))
      (fun v => iprop(⌜({ v with role := leader, xfer := false } : NodeV).ann = none⌝ ∗
        roleG γr i ({ v with role := leader, xfer := false } : NodeV).role ∗
        tokSet ac.γ (viewToks i { v with role := leader, xfer := false }) ∗ (roleQ γr i leader ∗ K)))

theorem roleNameV_0 : roleNameV 0 = follower := rfl
theorem roleNameV_1 : roleNameV 1 = candidate := rfl
theorem roleNameV_2 : roleNameV 2 = leader := rfl

/-- **A follower or candidate role report** (`roleStep1`'s report branch, `old ≠ role`): from any view, the
role reported `old` (`roleMu`'s quarter), the reporter's `K` (`roleSI_set`'s), the node's readiness (`Tok.ready`)
and raft's invariant, the report (`sim_roleOther`), the role reported moved to `role` (`roleSI_set`). -/
theorem antV_roleOther (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64) (old role : Str) (hrole : role = follower ∨ role = candidate)
    (K : IProp GF)
    (hK : ∀ (opn : Bool) (pin : w32), K ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin ⊢
      ⌜opn = true → role = roleNameV (uint.nat pin)⌝ ∗ K ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin)
    (Q : Nat → IProp GF) (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr γo γd rc i) ∗
      roleQ γr i old ∗ K ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ roleQ γr i role -∗ K ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) (evRoleV role) r Q := by
  have hnl : role ≠ leader := by
    rcases hrole with h | h <;> subst h <;> decide
  have hC : RepAcc ac γr i (evRoleV role) (fun v => roleV v role)
      iprop(roleQ γr i old ∗ K ∗ tokF ac.γ (.ready (nameOf i)) ∗ gprot.Inv ac.γg ∗
        inv roleRN (roleSI γr γo γd rc i))
      (fun v => iprop(⌜(roleV v role).ann = none⌝ ∗ roleG γr i (roleV v role).role ∗
        tokSet ac.γ (viewToks i (roleV v role)) ∗ (roleQ γr i role ∗ K))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hold, HK, #Hrd, #Hg, #Hsi⟩
    imod roleSI_set γr γo γd rc i v.role old role K hK $$ [Hsi HK Hrole Hold] with ⟨HK, Hrole, Hold⟩
    · iframe Hsi HK Hrole Hold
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
  iapply antV_reportKeep ac hs hL hE' γa γr k i hik hk (evRoleV role) (fun v => roleV v role)
    (by show go!"role" ≠ go!"boot"; decide) _ iprop(roleQ γr i role ∗ K) hC r hfit Q
  iframe Hinv Hg Hold HK Hrd Hsi
  iintro %r' HR ⟨Hro, HK⟩
  iapply Hk $$ HR Hro HK

/-- `K` of a sync: its record read at the peek, open only at the role read. -/
theorem syncK (γo : GName) (rc : RCtx GF) (opn0 : Bool) (pin0 st : w32) (role : Str)
    (hp : opn0 = true → pin0 = st) (hr : role = roleNameV (uint.nat st)) (opn : Bool) (pin : w32) :
    iprop(ghostVar (GF := GF) γo (1 : Qp).half (opn0, pin0)) ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗
      roleW rc pin ⊢
    ⌜opn = true → role = roleNameV (uint.nat pin)⌝ ∗ ghostVar γo (1 : Qp).half (opn0, pin0) ∗
      ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin := by
  iintro ⟨H0, H1, Hw⟩
  icombine H0 H1 gives %h
  obtain ⟨-, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  iframe
  ipureintro
  intro ho; rw [hr, hp ho]

/-- `K` of an observer: its own quarter of raft's role. -/
theorem obsK (γo : GName) (rc : RCtx GF) (st : w32) (role : Str) (hr : role = roleNameV (uint.nat st))
    (opn : Bool) (pin : w32) :
    roleW (GF := GF) rc st ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗ roleW rc pin ⊢
    ⌜opn = true → role = roleNameV (uint.nat pin)⌝ ∗ roleW rc st ∗ ghostVar γo (1 : Qp).half (opn, pin) ∗
      roleW rc pin := by
  iintro ⟨H0, H1, Hw⟩
  ihave ⟨%h, H0, Hw⟩ := roleW_agree rc st pin $$ [H0 Hw]
  · iframe
  subst h
  iframe
  ipureintro
  intro _; exact hr

/-- **A role sync, generically** (`syncStep tc Q`, for the tracer of node `i` over the deployment's sink, `roleMu`'s
ghost `antRoleR` and the mirror `antMirror`): at the peek, the caller's `Pre` read against the role (`hpk`: the
`state` cell's half lent) and the sync record (`roleSI_peek`); a follower or candidate report accepted
(`antV_roleOther`), a leader report by `LeadAcc`; then the caller's finish `hfin` (the role reported is the role
read), e.g. a deposit. Every role report fits (helper rf: `repFits_role`). -/
theorem ant_syncGen (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (γo γd : GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR γr γo i) (hmir : tc.rc.hk.elect.role = antMirror LF) (hi : tc.i = i)
    (hsz : AntSizes ac) (hLead : LeadAcc ac γr γo γd tc.rc i LF) (Pre Q : IProp GF) (Pre' : w32 → IProp GF)
    (hpk : ∀ st : w32, Pre ∗ ghostVar tc.rc.dur.role (1 : Qp).half st ⊢
      Pre' st ∗ ghostVar tc.rc.dur.role (1 : Qp).half st)
    (hfin : ∀ (st : w32) (opn : Bool) (pin : w32) (role : Str), (opn = true → pin = st) →
      role = roleNameV (uint.nat st) →
      inv roleRN (roleSI γr γo γd tc.rc i) ∗ Pre' st ∗ roleQ γr i role ∗ ghostVar γo (1 : Qp).half (opn, pin) ⊢
        |={⊤}=> roleQ γr i role ∗ (∃ x : Bool × w32, ghostVar γo (1 : Qp).half x) ∗ Q) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr γo γd tc.rc i) ∗ Pre ⊢
      syncStep tc Q := by
  have hn : (antSCV ac γa γr k i).name.length ≤ 68 := by
    show (nameOf i).length ≤ 68
    have := nameOf_len i
    have := hsz.2.1 i (List.mem_of_getElem? hik)
    omega
  have hfit : ∀ (role : Str), role.length ≤ 32 → ∀ r : Nat,
      repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role)) :=
    fun role hr r => repFits_role _ _ _ hn hr
  iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, HPre⟩
  unfold syncStep roleStep1
  rw [hsc, hrR, hmir, hi]
  iintro %old Hold %st ⟨#Hmir, Hc⟩
  unfold antRoleR
  icases Hold with ⟨Hq, %x, Hx⟩
  ihave ⟨HP, Hc⟩ := hpk st $$ [HPre Hc]
  · iframe
  imod roleSI_peek γr γo γd tc.rc i x st $$ [Hx Hc] with ⟨Hc, %opn, %pin, Hx, %hp⟩
  · iframe Hsi Hx Hc
  imodintro
  iframe Hmir Hc
  unfold antMirror
  icases Hmir with ⟨%hst, #HLF⟩
  isplit
  · iintro %heq
    imod hfin st opn pin old hp heq $$ [HP Hq Hx] with ⟨Hq, Hx, HQ⟩
    · iframe Hsi HP Hq Hx
    imodintro
    iframe
  iintro %hne %r
  rw [antSCV_R]
  have h3 : uint.nat st = 0 ∨ uint.nat st = 1 ∨ uint.nat st = 2 := by omega
  rcases h3 with h | h | h
  · have hr : follower = roleNameV (uint.nat st) := by rw [h]; rfl
    rw [h, roleNameV_0]
    iapply antV_roleOther ac hs hL hE' γa γr γo γd tc.rc k i hik hk old follower (Or.inl rfl)
      (ghostVar γo (1 : Qp).half (opn, pin)) (syncK γo tc.rc opn pin st follower hp hr) _ r
      (hfit _ (by decide) r)
    iframe Hinv Hg Hrd Hsi Hq Hx
    iintro %r' HR Hro HK
    imod hfin st opn pin follower hp hr $$ [HP Hro HK] with ⟨Hro, Hx, HQ⟩
    · iframe Hsi HP Hro HK
    imodintro
    iframe
  · have hr : candidate = roleNameV (uint.nat st) := by rw [h]; rfl
    rw [h, roleNameV_1]
    iapply antV_roleOther ac hs hL hE' γa γr γo γd tc.rc k i hik hk old candidate (Or.inr rfl)
      (ghostVar γo (1 : Qp).half (opn, pin)) (syncK γo tc.rc opn pin st candidate hp hr) _ r
      (hfit _ (by decide) r)
    iframe Hinv Hg Hrd Hsi Hq Hx
    iintro %r' HR Hro HK
    imod hfin st opn pin candidate hp hr $$ [HP Hro HK] with ⟨Hro, Hx, HQ⟩
    · iframe Hsi HP Hro HK
    imodintro
    iframe
  · have hr : leader = roleNameV (uint.nat st) := by rw [h]; rfl
    have hst2 : st = stLeader := by unfold stLeader; word
    rw [h, roleNameV_2] at hne ⊢
    ihave #HL := HLF $$ %hst2
    iapply antV_reportKeep ac hs hL hE' γa γr k i hik hk (evRoleV leader)
      (fun v => { v with role := leader, xfer := false }) (by show go!"role" ≠ go!"boot"; decide) _
      iprop(roleQ γr i leader ∗ ghostVar γo (1 : Qp).half (opn, pin))
      (hLead old _ hne (syncK γo tc.rc opn pin st leader hp hr)) r (hfit _ (by decide) r)
    iframe Hinv Hg HL Hq Hx Hrd Hsi
    iintro %r' HR ⟨Hro, HK⟩
    imod hfin st opn pin leader hp hr $$ [HP Hro HK] with ⟨Hro, Hx, HQ⟩
    · iframe Hsi HP Hro HK
    imodintro
    iframe

/-- **The deployment's `syncLaw`** (a role sync off raft's main goroutine, `ant_syncGen` with nothing to
finish). -/
theorem ant_syncLaw (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (γo γd : GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR γr γo i) (hmir : tc.rc.hk.elect.role = antMirror LF) (hi : tc.i = i)
    (hsz : AntSizes ac) (hLead : LeadAcc ac γr γo γd tc.rc i LF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr γo γd tc.rc i) ⊢
      syncLaw tc := by
  iintro #⟨Hinv, Hg, Hrd, Hsi⟩
  unfold syncLaw
  imodintro
  iapply ant_syncGen ac hs hL hE' γa γr γo γd k i hik hk LF tc hsc hrR hmir hi hsz hLead iprop(True) iprop(True)
    (fun _ => iprop(True)) (fun st => by iintro ⟨-, Hc⟩; iframe Hc)
    (fun st opn pin role _ _ => by
      iintro ⟨-, -, Hq, Hx⟩
      imodintro
      iframe Hq
      isplitl [Hx]
      · iexists _; iexact Hx
      itrivial)
  iframe Hinv Hg Hrd Hsi

/-- **A writer's sync** (`beforeWrite`'s `syncArgPre`, helper rp): the window's quarter of raft's role at `st0`
(and the rest `W`); after the sync, deposited (`depTok`), the role reported `st0`'s (`ant_syncGen`, the role read
the window's by the lent half, then `roleSI_deposit`); for `NewRaft`'s own writes (`pre`), maybe no sync at all. -/
theorem ant_syncDep (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (γo γd : GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR γr γo i) (hmir : tc.rc.hk.elect.role = antMirror LF) (hi : tc.i = i)
    (hsz : AntSizes ac) (hLead : LeadAcc ac γr γo γd tc.rc i LF) (pre : Bool) (W : IProp GF) (st0 : w32) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr γo γd tc.rc i) ∗
      roleW tc.rc st0 ∗ W ⊢
      syncArgPre tc pre iprop((depTok γd st0 ∗ W) ∨ (roleW tc.rc st0 ∗ W)) := by
  have H : antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr γo γd tc.rc i) ∗
      iprop(roleW tc.rc st0 ∗ W) ⊢ syncStep tc iprop((depTok γd st0 ∗ W) ∨ (roleW tc.rc st0 ∗ W)) :=
    ant_syncGen ac hs hL hE' γa γr γo γd k i hik hk LF tc hsc hrR hmir hi hsz hLead
      iprop(roleW tc.rc st0 ∗ W) _ (fun st => iprop(roleW tc.rc st ∗ W ∗ ⌜st = st0⌝))
      (fun st => by
        iintro ⟨⟨Hw, HW⟩, Hc⟩
        ihave ⟨%h, Hw, Hc⟩ := roleW_agree_half tc.rc st0 st $$ [Hw Hc]
        · iframe
        subst h
        iframe
        ipureintro; rfl)
      (fun st opn pin role hp hr => by
        iintro ⟨#Hsi, ⟨Hw, HW, %he⟩, Hq, Hx⟩
        subst he
        imod roleSI_deposit γr γo γd tc.rc i role opn pin st hp hr $$ [Hq Hx Hw] with ⟨Hq, Hx, Hd⟩
        · iframe Hsi Hq Hx Hw
        imodintro
        iframe Hq
        isplitl [Hx]
        · iexists _; iexact Hx
        ileft
        iframe)
  cases pre
  · exact H
  · unfold syncArgPre
    iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, Hw, HW⟩
    isplit
    · iright; iframe
    · iapply H
      iframe Hinv Hg Hrd Hsi Hw HW

/-- **The deployment's `obsLaw`**: the role report of raft's observer (`setState`'s observation, on the main
goroutine), for the tracer of node `i` over the deployment's sink (`antSCV`) and `roleMu`'s ghost (`antRoleR`):
the observation is of a role (`obsArg_role`: raft never observes `Shutdown`, helper rw); a follower or candidate
report is accepted (`antV_roleOther`, the observer's own quarter as `K`), a leader report by `LeadAcc` from the
election's facts (`obsArg`'s leader case gives `LF`, `hLF`); every role report fits (helper rf, `hfit`; helper lw: at the three roles only). The
observation's argument and raft's role quarter are kept. -/
theorem ant_obsLaw [sem : go.Semantics] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (γo γd : GName) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64) (LF : SID → IProp GF) (tc : TracerCtx GF)
    (hsc : tc.sc = antSCV ac γa γr k i) (hrR : tc.roleR = antRoleR γr γo i) (hi : tc.i = i) (hγ : tc.γ = ac.γg)
    (hLF : ∀ s : SState, obsArg ac.γg tc.rc.hk i s (interface.mkOk RaftState.ty #stLeader) ⊢ LF i)
    (hfit : ∀ (role : Str) (r : Nat), (role = follower ∨ role = candidate ∨ role = leader) →
      repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role)))
    (hLead : LeadAcc ac γr γo γd tc.rc i LF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr γo γd tc.rc i) ⊢
      obsLaw tc := by
  iintro #⟨Hinv, Hg, Hrd, Hsi⟩
  unfold obsLaw roleStep
  rw [hsc, hrR, hi, hγ]
  iintro !> %s %st #Harg Hro %old Hold
  ihave %hst := obsArg_role ac.γg i s st $$ Harg
  isplit
  · iintro %_
    imodintro
    iframe Hold Hro Harg
  iintro %hne %r
  unfold antRoleR
  icases Hold with ⟨Hq, %x, Hx⟩
  rw [antSCV_R]
  rcases hst with h | h | h
  · subst h
    have hn : uint.nat stFollower = 0 := by unfold stFollower; word
    have hr : follower = roleNameV (uint.nat stFollower) := by rw [hn]; rfl
    rw [hn, roleNameV_0] at hne ⊢
    iapply antV_roleOther ac hs hL hE' γa γr γo γd tc.rc k i hik hk old follower (Or.inl rfl)
      (roleW tc.rc stFollower) (obsK γo tc.rc stFollower follower hr) _ r (hfit _ r (Or.inl rfl))
    iframe Hinv Hg Hrd Hsi Hq Hro
    iintro %r' HR Hq Hro
    imodintro
    iframe HR Hq Hro Harg
    iexists _; iexact Hx
  · subst h
    have hn : uint.nat stCandidate = 1 := by unfold stCandidate; word
    have hr : candidate = roleNameV (uint.nat stCandidate) := by rw [hn]; rfl
    rw [hn, roleNameV_1] at hne ⊢
    iapply antV_roleOther ac hs hL hE' γa γr γo γd tc.rc k i hik hk old candidate (Or.inr rfl)
      (roleW tc.rc stCandidate) (obsK γo tc.rc stCandidate candidate hr) _ r (hfit _ r (Or.inr (Or.inl rfl)))
    iframe Hinv Hg Hrd Hsi Hq Hro
    iintro %r' HR Hq Hro
    imodintro
    iframe HR Hq Hro Harg
    iexists _; iexact Hx
  · subst h
    have hn : uint.nat stLeader = 2 := by unfold stLeader; word
    have hr : leader = roleNameV (uint.nat stLeader) := by rw [hn]; rfl
    rw [hn, roleNameV_2] at hne ⊢
    ihave #HL := hLF s $$ Harg
    iapply antV_reportKeep ac hs hL hE' γa γr k i hik hk (evRoleV leader)
      (fun v => { v with role := leader, xfer := false }) (by show go!"role" ≠ go!"boot"; decide) _
      iprop(roleQ γr i leader ∗ roleW tc.rc stLeader)
      (hLead old _ hne (obsK γo tc.rc stLeader leader hr)) r (hfit _ r (Or.inr (Or.inr rfl)))
    iframe Hinv Hg HL Hq Hro Hrd Hsi
    iintro %r' HR ⟨Hq, Hro⟩
    imodintro
    iframe HR Hq Hro Harg
    iexists _; iexact Hx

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

/-- **A write's window, its role quarter apart** (any write but a discard): the quarter of raft's role at the role
the write is made in, and the rest of the window. -/
theorem winRes_role (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (hp : ∀ d, p ≠ .discard d) :
    winRes γ rc i s p ⊢ ∃ st : w32, roleW rc st ∗ ⌜winRoleOk s p st⌝ ∗ (roleW rc st -∗ winRes γ rc i s p) := by
  unfold winRes winRole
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

/-- **A write's sync** (`beforeWrite`'s `syncArgPre`, for a window `winRes` of any write but a discard, and the
caller's rest `W`): the window's role quarter, at the role `st` the write is made in, deposited (`ant_syncDep`);
after the sync, the depositor's token (or, no sync, `pre`, the quarter) and the rest of the window. -/
theorem ant_syncWin (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (γo γd : GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (LF : SID → IProp GF) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR γr γo i) (hmir : tc.rc.hk.elect.role = antMirror LF) (hi : tc.i = i)
    (hsz : AntSizes ac) (hLead : LeadAcc ac γr γo γd tc.rc i LF) (pre : Bool) (γ : GNames) (s : SState) (p : Pend)
    (hp : ∀ d, p ≠ .discard d) (W : IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr γo γd tc.rc i) ∗
      winRes γ tc.rc i s p ∗ W ⊢
      ∃ st : w32, ⌜winRoleOk s p st⌝ ∗ syncArgPre tc pre
        iprop((depTok γd st ∗ ((roleW tc.rc st -∗ winRes γ tc.rc i s p) ∗ W)) ∨
          (roleW tc.rc st ∗ ((roleW tc.rc st -∗ winRes γ tc.rc i s p) ∗ W))) := by
  iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, HW, HR⟩
  ihave ⟨%st, Hw, %hst, Hcl⟩ := winRes_role γ tc.rc i s p hp $$ HW
  iexists st
  isplitr
  · ipureintro; exact hst
  iapply ant_syncDep ac hs hL hE' γa γr γo γd k i hik hk LF tc hsc hrR hmir hi hsz hLead pre
    iprop((roleW tc.rc st -∗ winRes γ tc.rc i s p) ∗ W) st
  iframe Hinv Hg Hrd Hsi Hw Hcl HR

/-- **A write's report withdraws its deposit** (`roleSI_withdraw`): the window whole again, and the role reported
`a` (the report state's half) is the one the write is made in (`roleOkV`: the Sim law's role premise). -/
theorem ant_winWithdraw (γr : SID → GName) (γo γd : GName) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (p : Pend) (st : w32) (hst : winRoleOk s p st) (a : Str) :
    inv roleRN (roleSI γr γo γd rc i) ∗ depTok γd st ∗ (roleW rc st -∗ winRes γ rc i s p) ∗ roleG γr i a ⊢
      |={⊤}=> winRes γ rc i s p ∗ roleG γr i a ∗ ⌜roleOkV s p a⌝ := by
  iintro ⟨#Hsi, Hd, Hcl, Hg⟩
  imod roleSI_withdraw γr γo γd rc i a st $$ [Hd Hg] with ⟨Hw, Hg, %ha⟩
  · iframe Hsi Hd Hg
  imodintro
  iframe Hg
  isplitl [Hcl Hw]
  · iapply Hcl $$ Hw
  ipureintro; rw [ha]; exact roleOkV_of s p st hst

end defs


end HraftAnt
end EtcdGrove
end Perennial
