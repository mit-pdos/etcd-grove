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
        voteMatches D s⌝ := by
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
  exact ⟨hpk.1, hpk.2.1, hm'.1, hm'.2, hX.2, hX.1⟩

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
        termDurOk D s tp ∧ voteMatches D s⌝ := by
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
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpk
  exact ⟨d1.symm.trans p1, d3.symm.trans p2, d2.symm.trans p3, d4.symm.trans p4, p5, p6⟩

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

/-- **The deployment's `obsLaw`**: the role report of raft's observer (`setState`'s observation, on the main
goroutine), for the tracer of node `i` over the deployment's sink (`antSCV`) and `lastRole`'s ghost
(`antRoleR`): the observation is of a role (`obsArg_role`: raft never observes `Shutdown`, helper rw); a
follower or candidate report is accepted (`antV_roleOther`), a leader report by `LeadAcc` from the
election's facts (`obsArg`'s leader case gives `LF`, `hLF`, as for `ant_roleLaw`); every role report fits
(`hfit`). The observation's argument and raft's role quarter are kept. -/
theorem ant_obsLaw [sem : go.Semantics] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (LF : SID → IProp GF) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR γr i) (hi : tc.i = i) (hγ : tc.γ = ac.γg)
    (hLF : ∀ s : SState, obsArg ac.γg tc.rc.hk i s (interface.mkOk RaftState.ty #stLeader) ⊢ LF i)
    (hfit : ∀ (role : Str) (r : Nat), repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role)))
    (hLead : LeadAcc ac γr i LF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢ obsLaw tc := by
  iintro #⟨Hinv, Hg, Hrd⟩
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
  rw [antSCV_R]
  rcases hst with h | h | h
  · subst h
    have hn : uint.nat stFollower = 0 := by unfold stFollower; word
    rw [hn, roleNameV_0] at hne ⊢
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old follower (Or.inl rfl)
      iprop(obsArg ac.γg tc.rc.hk i s (interface.mkOk RaftState.ty #stFollower) ∗ roleW tc.rc stFollower) r
      (hfit _ r)
    iframe Hinv Hg Hrd Hold Harg Hro
  · subst h
    have hn : uint.nat stCandidate = 1 := by unfold stCandidate; word
    rw [hn, roleNameV_1] at hne ⊢
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old candidate (Or.inr rfl)
      iprop(obsArg ac.γg tc.rc.hk i s (interface.mkOk RaftState.ty #stCandidate) ∗ roleW tc.rc stCandidate) r
      (hfit _ r)
    iframe Hinv Hg Hrd Hold Harg Hro
  · subst h
    have hn : uint.nat stLeader = 2 := by unfold stLeader; word
    rw [hn, roleNameV_2] at hne ⊢
    ihave #HL := hLF s $$ Harg
    have hC := repAcc_frame ac γr i (evRoleV leader) (fun v => { v with role := leader, xfer := false })
      iprop(LF i ∗ roleG γr i old ∗ tokF ac.γ (.ready (nameOf i)) ∗ gprot.Inv ac.γg) _
      (fun v => iprop(⌜({ v with role := leader, xfer := false } : NodeV).ann = none⌝ ∗
        roleG γr i ({ v with role := leader, xfer := false } : NodeV).role ∗
        tokSet ac.γ (viewToks i { v with role := leader, xfer := false }) ∗
        (roleG γr i leader ∗ (obsArg ac.γg tc.rc.hk i s (interface.mkOk RaftState.ty #stLeader) ∗
          roleW tc.rc stLeader))))
      iprop(obsArg ac.γg tc.rc.hk i s (interface.mkOk RaftState.ty #stLeader) ∗ roleW tc.rc stLeader)
      (hLead old hne) (fun v => by
        iintro ⟨⟨%ha, Hr, #Ht, Hl⟩, Hf⟩
        iframe Hr Ht
        isplitr
        · ipureintro; exact ha
        iframe Hl Hf)
    iapply antV_reportKeep ac hs hL hE' γa γr k i hik hk (evRoleV leader)
      (fun v => { v with role := leader, xfer := false }) (by show go!"role" ≠ go!"boot"; decide) _
      iprop(roleG γr i leader ∗ (obsArg ac.γg tc.rc.hk i s (interface.mkOk RaftState.ty #stLeader) ∗
        roleW tc.rc stLeader)) hC r (hfit _ r)
    iframe Hinv Hg
    isplitl [Hold Harg Hro]
    · iframe Hold Hrd HL Harg Hro
    iintro %r' HR ⟨Hro', Hf⟩
    imodintro
    iframe HR Hro' Hf

end defs

end HraftAnt
end EtcdGrove
end Perennial
