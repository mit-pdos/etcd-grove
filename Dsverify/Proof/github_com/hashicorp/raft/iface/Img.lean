/-
Lean-first (no Rocq counterpart).

# #68 H2b, hook R9: the server image's law

What raft promises, at each step that moves server `i`'s image (`gprot.Img`, the client's quarter
`gprot.imgQ`), about the step (`ImgStep`), and the client's law raft calls there (`imgLaw`, a `NewRaft`
premise as `core.respLaw` is): an accessor of the client's quarter, under the client's namespace
`hk.img.N`, which raft opens with the store's evidence that the write is announced (`hk.img.ar`) and
closes with the image's new value, getting back the evidence that it was made (`hk.img.cl`), which it
hands to the store. A write under a snapshot (a compaction, an install's discard: the log store's
contents are not the protocol log's) carries the snapshot store's latest, not empty (`ImgEv.wsnap`). A
client that watches nothing keeps its quarters in an invariant of its own (`imgLaw_inv`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.iface.StoresH
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Hooks

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.hashicorp.raft

open proto gprot

/-! ### The main goroutine's pending-write record (moved from `core/Defs`: the image law borrows it) -/

/-- (hraft_robust L0, R1 §2.3) A term step made durable (`SetUint64(CurrentTerm)` synced) but not yet
taken (the `currentTerm` atomic's store, where `setTerm_upd`/`electTerm_upd` fire): adopt `t`, or
start an election (`electSelf`, the term `s.term + 1`). -/
inductive TermPend where
  | set (t : Nat)
  | elect
  deriving DecidableEq

instance termPend_countable : Pos.Countable TermPend :=
  Pos.Countable.ofInjective
    (fun p => match p with | .set t => Pos.Countable.encode (some t) | .elect => Pos.Countable.encode (none : Option Nat))
    (by
      intro a b h
      cases a <;> cases b <;> simp only at h <;> first | rfl | (have h := Pos.encode_inj h; simp_all))

/-- (hraft_robust L0, R1 §6.2, fix 2) An install's discard pending: the snapshot `(x, st)` from the
leader `ℓ` is durable (its sink closed), the log not yet discarded (`installDiscard_upd`). -/
structure DiscPend where
  x : Nat
  st : Nat
  ℓ : SID
  deriving DecidableEq

instance discPend_countable : Pos.Countable DiscPend :=
  Pos.Countable.ofInjective (fun d => Pos.Countable.encode (d.x, d.st, d.ℓ))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1; subst h2; subst h3; rfl)

/-- (hraft_robust L0, R1 §2.2) **A durable step pending at a store write's commit point**: the model
step that the write's atomic update fires, recorded in the window resource the write lends to the
store (`winRes`), so that a crash that keeps the write's new contents can fire it (`pend_fire`).
* `app es`: the leader's appends (`leaderAppendCmd_upd`: no-ops, barriers, commands), `StoreLogs`;
* `cfg e k p`: a configuration entry (`leaderAppendCfg_upd`), `StoreLogs`;
* `trunc prev pt ents lci j snd`: the follower's truncation (`truncate_upd`), `DeleteRange`;
* `fstore prev pt ents lci j lc snd`: the follower's append (`followerStore_upd`), then, if `lc = some v`,
  the commit learnt with it (`learnCommitFollower` of `min lci v`, the written commit index),
  `StoreLogs`;
* `discard d`: an install's discard (`installDiscard_upd`), `DeleteRange`;
* `vote c li lt`: the vote (`grantVote_upd`), the second vote write (`SetUint64(LastVoteTerm)`);
* `term tp`: a term step made durable (`SetUint64(CurrentTerm)`): recorded as `durBody`'s `tp`. -/
inductive Pend where
  | app (es : RLog)
  | cfg (e : Entry) (k p : Nat)
  | trunc (prev pt : Nat) (ents : RLog) (lci j : Nat) (snd : SID)
  | fstore (prev pt : Nat) (ents : RLog) (lci j : Nat) (lc : Option Nat) (snd : SID)
  | discard (d : DiscPend)
  | vote (c : SID) (li lt : Nat)
  | term (tp : TermPend)

/-- (hraft_robust, R2 req. 2) `Pend` is countable (the main goroutine's pending-write record `pw`). -/
def Pend.code : Pend → Nat × Pos
  | .app es => (0, Pos.Countable.encode es)
  | .cfg e k p => (1, Pos.Countable.encode (e, k, p))
  | .trunc prev pt ents lci j snd => (2, Pos.Countable.encode (prev, pt, ents, lci, j, snd))
  | .fstore prev pt ents lci j lc snd => (3, Pos.Countable.encode (prev, pt, ents, lci, j, lc, snd))
  | .discard d => (4, Pos.Countable.encode d)
  | .vote c li lt => (5, Pos.Countable.encode (c, li, lt))
  | .term tp => (6, Pos.Countable.encode tp)

instance pend_countable : Pos.Countable Pend :=
  Pos.Countable.ofInjective (fun p => Pos.Countable.encode p.code)
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a <;> cases b <;> (try simp only [Pend.code, Prod.mk.injEq] at h) <;> (try omega) <;>
        (obtain ⟨-, h⟩ := h; have h := Pos.encode_inj h; simp_all))

/-- A log store's write, as the image hooks see it. -/
@[reducible] def LogOp.w : LogOp → WOp
  | .store first es => .store first es
  | .del _ mn mx => .del mn mx

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A step that moves server `i`'s image**: a store write's commit (`w`), a write under a snapshot
(`wsnap`, with the snapshot store's latest), or `i`'s election (`lead`). -/
inductive ImgEv where
  | w (op : WOp)
  | wsnap (op : WOp) (lat : SnapLatest)
  /-- a step under a snapshot that no write of this generation makes (a discard pending from before a
  crash, made at the boot's first read) -/
  | snap (lat : SnapLatest)
  | lead

/-- **What the step does to the image** (raft's promise; the client reads its stores' contents off it):
a log write applies to the log (a leader's append also to its term's leader log, the term being the
stored one, `ub`); `CurrentTerm` sets `ub`, `LastVoteCand` sets `sc`, `LastVoteTerm` records the vote
for `sc`; a write under a snapshot moves the log only; an election adds led terms. -/
def ImgStep : ImgEv → Img → Img → Prop
  | .w (.store first es), m, m' =>
      m' = { m with log := m.log.take (first - 1) ++ es, led := m'.led } ∧
      (m'.led = m.led ∨
        m'.led = m.led.map (fun x => if x.1 = m.ub then (x.1, x.2 ++ es) else x))
  | .w (.del mn _), m, m' => m' = { m with log := m.log.take (mn - 1) }
  | .w (.setU kb v), m, m' =>
      if kb = (go!"CurrentTerm" : List w8) then m' = { m with ub := v }
      else if kb = (go!"LastVoteTerm" : List w8) then
        m' = { m with vterm := v, vset := m'.vset } ∧ (v, m.sc) ∈ m'.vset ∧ ∀ x ∈ m.vset, x ∈ m'.vset
      else m' = m
  | .w (.set kb vb), m, m' =>
      if kb = (go!"LastVoteCand" : List w8) then m' = { m with sc := vb } else m' = m
  | .wsnap _ _, m, m' => m' = { m with log := m'.log }
  | .snap _, m, m' => m' = { m with log := m'.log }
  | .lead, m, m' => m' = { m with led := m'.led } ∧ ∀ x ∈ m.led, x ∈ m'.led

/-- A stable store's write, as the image hooks see it. -/
@[reducible] def StableOp.w : StableOp → WOp
  | .setU kb v => .setU kb (uint.nat v)
  | .set kb vb => .set kb vb

/-- (#68 H2b, helper fy) **A write window's half of the pending-write record `g` at `v`**, as two quarters: the first
stays in the window (raft identifies the window by it when it comes back), the second the window's holder may deposit
with the client, leaving the client's receipt `hk.img.wb i g` (the antithesis' traced stores, at their flush); raft
lends it at the write's step (`imgPre`) and the client returns the record whole (`imgPost`). -/
def pwW (hk : RaftHooks GF) (i : SID) (g : GName) (v : Option Pend) : IProp GF :=
  iprop(ghostVar g (1 : Qp).half.half v ∗ (ghostVar g (1 : Qp).half.half v ∨ hk.img.wb i g))

/-- A half of the record makes the window's, nothing deposited. -/
theorem pwW_of (hk : RaftHooks GF) (i : SID) (g : GName) (v : Option Pend) :
    ghostVar (GF := GF) g (1 : Qp).half v ⊢ pwW hk i g v := by
  iintro H
  ihave ⟨H1, H2⟩ := (ghostVar_split_half g (1 : Qp).half v).1 $$ H
  unfold pwW; iframe H1; ileft; iexact H2

/-- The whole record, split into raft's half and the window's. -/
theorem pw_lend (hk : RaftHooks GF) (i : SID) (g : GName) (v : Option Pend) :
    ghostVar (GF := GF) g 1 v ⊢ ghostVar g (1 : Qp).half v ∗ pwW hk i g v := by
  iintro H
  ihave ⟨H1, H2⟩ := (ghostVar_split_half g 1 v).1 $$ H
  iframe H1; iapply pwW_of $$ H2

/-- The window's half agrees with any other piece of the record. -/
theorem pwW_agree (hk : RaftHooks GF) (i : SID) (g : GName) (v v' : Option Pend) (q : Qp) :
    pwW (GF := GF) hk i g v ∗ ghostVar g q v' ⊢ ⌜v = v'⌝ ∗ pwW hk i g v ∗ ghostVar g q v' := by
  unfold pwW
  iintro ⟨⟨H1, H2⟩, H⟩
  icombine H1 H gives %h
  have e := h.2
  try simp only [Option.some.injEq] at e
  iframe; ipureintro; exact e

/-- What raft lends at a write's step, closed: the record whole, or its three quarters and the client's receipt of
the fourth (deposited with the client). -/
theorem pwW_close (hk : RaftHooks GF) (i : SID) (g : GName) (v : Option Pend) :
    ghostVar (GF := GF) g (1 : Qp).half v ∗ pwW hk i g v ⊢
      ghostVar g 1 v ∨ (ghostVar g (1 : Qp).half v ∗ ghostVar g (1 : Qp).half.half v ∗ hk.img.wb i g) := by
  unfold pwW
  iintro ⟨H, H1, (H2 | Hw)⟩
  · ileft
    ihave Hq := (ghostVar_split_half g (1 : Qp).half v).2 $$ [H1 H2]
    · iframe
    iapply (ghostVar_split_half g 1 v).2
    isplitl [H]
    · iexact H
    · iexact Hq
  · iright
    isplitl [H]
    · iexact H
    isplitl [H1]
    · iexact H1
    · iexact Hw

/-- (#68 H2b, helper ht: P5-G8) **The pre-election epoch token a log write's step lends** (pending `v`): a log write
(a follower's append or truncation, a leader's append or configuration entry) is made with the epoch closed (raft's
`mslot`: a follower's and a leader's is, a transfer candidate's was closed by `timeoutNow`'s store), so raft lends
`pvSt i none` to the image law at its step and gets it back (`imgPre`, `imgPost`): the client's made step knows no
pre-election epoch is live when the log changes. Nothing for the other writes. -/
def pvLend (hk : RaftHooks GF) (i : SID) : Option Pend → IProp GF
  | some (.app _) => hk.elect.pvSt i none
  | some (.cfg _ _ _) => hk.elect.pvSt i none
  | some (.trunc _ _ _ _ _ _) => hk.elect.pvSt i none
  | some (.fstore _ _ _ _ _ _ _) => hk.elect.pvSt i none
  | _ => iprop(True)

/-- (helper ht) A write that is no log write lends no epoch token. -/
theorem pvLend_true (hk : RaftHooks GF) (i : SID) (v : Option Pend)
    (h : ∀ p, v = some p → (∀ es, p ≠ .app es) ∧ (∀ e k q, p ≠ .cfg e k q) ∧
      (∀ a b c d e f, p ≠ .trunc a b c d e f) ∧ (∀ a b c d e f g, p ≠ .fstore a b c d e f g)) :
    ⊢ pvLend (GF := GF) hk i v := by
  rcases v with _ | ⟨_ | _ | _ | _ | _ | _ | _⟩
  all_goals first
    | (unfold pvLend; iintro; itrivial)
    | (exfalso; obtain ⟨h1, h2, h3, h4⟩ := h _ rfl
       first | exact h1 _ rfl | exact h2 _ _ _ rfl | exact h3 _ _ _ _ _ _ rfl | exact h4 _ _ _ _ _ _ _ rfl)

/-- (helper ht) Under the trivial hooks a log write lends nothing. -/
theorem pvLend_triv (i : SID) (v : Option Pend) : ⊢ pvLend (GF := GF) RaftHooks.trivial i v := by
  rcases v with _ | ⟨_ | _ | _ | _ | _ | _ | _⟩ <;> (unfold pvLend; simp only [RaftHooks.trivial]; iintro; itrivial)

/-- What raft brings to the image law at the step `e`: the store's evidence of the write; under a
snapshot, also the snapshot store's client view, at a latest that is not empty. (#68 H2b, helper fz) At a
store write's step (`w`), raft also lends its pending-write record `g` whole (named through the client's `tie`):
(helper fy) its own half and the window's (`pwW`, its second quarter possibly the client's receipt of a deposit): raft holds it at every write's commit, so a client that keeps a half of it
(an answer parked by `core.respLaw`) knows no write's step comes while it does. -/
def imgPre (hk : RaftHooks GF) (ownSS : SnapLatest → IProp GF) (i : SID) (g : GName) (v : Option Pend) :
    ImgEv → IProp GF
  | .w op => iprop(hk.img.ar i op ∗ hk.net.tie i g ∗ ghostVar g (1 : Qp).half v ∗ pwW hk i g v ∗ pvLend hk i v)
  | .wsnap op lat => iprop(hk.img.ar i op ∗ ▷ ownSS lat ∗ ⌜lat ≠ none⌝)
  | .snap lat => iprop(▷ ownSS lat ∗ ⌜lat ≠ none⌝)
  | .lead => iprop(True)

/-- What raft gets back: the evidence that the write's step was made (and the snapshot store's view); (helper ht:
P5-G8) a log write's epoch token. -/
def imgPost (hk : RaftHooks GF) (ownSS : SnapLatest → IProp GF) (i : SID) (g : GName) (v : Option Pend) :
    ImgEv → IProp GF
  | .w op => iprop(hk.img.cl i op ∗ ghostVar g 1 v ∗ pvLend hk i v)
  | .wsnap op lat => iprop(hk.img.cl i op ∗ ▷ ownSS lat)
  | .snap lat => iprop(▷ ownSS lat)
  | .lead => iprop(True)

/-- **The client's image law** at server `i` (`NewRaft`'s premise; persistent): an accessor of its
quarter of `i`'s image, under its namespace, closed with the step's new image (`ImgStep`), `gprot`'s
invariant available inside. -/
def imgLaw (γ : GNames) (hk : RaftHooks GF) (ownSS : SnapLatest → IProp GF) (i : SID) : IProp GF :=
  iprop(□ ∀ (E : CoPset) (e : ImgEv) (g : GName) (v : Option Pend), ⌜↑hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑hk.img.N⌝ -∗
    imgPre hk ownSS i g v e -∗
    |={E, E \ ↑hk.img.N}=> ∃ m : Img, imgQ γ i m ∗
      (∀ m' : Img, ⌜ImgStep e m m'⌝ -∗ imgQ γ i m' ={E \ ↑hk.img.N, E}=∗ imgPost hk ownSS i g v e))

instance imgLaw_persistent γ hk ownSS i : Persistent (imgLaw (GF := GF) γ hk ownSS i) := by
  unfold imgLaw; infer_instance

/-- `imgQ` is timeless (the trivial law's invariant). -/
instance imgQ_timeless γ i m : Timeless (imgQ (GF := GF) γ i m) := by
  unfold imgQ; infer_instance

/-- **The trivial image law** (a client that watches nothing: the kits): its quarter in an invariant of
its own, any step accepted. -/
theorem imgLaw_inv (γ : GNames) (ownSS : SnapLatest → IProp GF) (i : SID) :
    inv (nroot .@ "hraftimg") iprop(∃ m, imgQ γ i m) ⊢ imgLaw γ RaftHooks.trivial ownSS i := by
  iintro #Hinv
  unfold imgLaw
  rw [show (RaftHooks.trivial (GF := GF)).img.N = nroot .@ "hraftimg" from rfl]
  iintro !> %E %e %g %v %hE Hpre
  obtain ⟨hN', -⟩ := hE
  imod inv_acc_timeless hN' $$ Hinv with ⟨⟨%m, Hq⟩, Hcl⟩
  imodintro
  iexists m
  iframe Hq
  iintro %m' %_ Hq'
  imod Hcl $$ [Hq'] with -
  · iexists m'; iexact Hq'
  imodintro
  rcases e with op | ⟨op, lat⟩ | lat | _ <;> simp only [imgPost, imgPre] at *
  · icases Hpre with ⟨-, -, Hg1, Hg2, Hpv⟩
    ihave Hg := pwW_close _ i g v $$ [Hg1 Hg2]
    · iframe
    icases Hg with (Hg | ⟨-, -, Hf⟩)
    · iframe Hg Hpv; simp only [RaftHooks.trivial]; itrivial
    · simp only [RaftHooks.trivial]; icases Hf with ⟨⟩
  · icases Hpre with ⟨-, Hss, -⟩
    isplitr
    · simp only [RaftHooks.trivial]; itrivial
    · iexact Hss
  · icases Hpre with ⟨Hss, -⟩
    iexact Hss
  · itrivial

/-- (#68 H2b, hook R9) **The client's quarter, for any step** (under `N`): what raft's crash laws take to fire a
surviving write's step, which no store's evidence announces (`dead_fire`). A client that watches nothing
(the kits) has it from its invariant (`imgFree_inv`). -/
def imgFree (γ : GNames) (N : Namespace) (i : SID) : IProp GF :=
  iprop(□ ∀ E : CoPset, ⌜↑N ⊆ E⌝ -∗
    |={E, E \ ↑N}=> ∃ m : Img, imgQ γ i m ∗ (∀ m' : Img, imgQ γ i m' ={E \ ↑N, E}=∗ True))

instance imgFree_persistent γ N i : Persistent (imgFree (GF := GF) γ N i) := by
  unfold imgFree; infer_instance

/-- Opening `imgFree`. -/
theorem imgFree_open (γ : GNames) (N : Namespace) (i : SID) (E : CoPset) (h : ↑N ⊆ E) :
    imgFree (GF := GF) γ N i ⊢
      |={E, E \ ↑N}=> ∃ m : Img, imgQ γ i m ∗ (∀ m' : Img, imgQ γ i m' ={E \ ↑N, E}=∗ True) := by
  unfold imgFree
  iintro #HF
  iapply HF $$ %E %h

/-- The kits' invariant gives the client's quarter for any step. -/
theorem imgFree_inv (γ : GNames) (i : SID) :
    inv (nroot .@ "hraftimg") iprop(∃ m, imgQ γ i m) ⊢ imgFree (GF := GF) γ (nroot .@ "hraftimg") i := by
  iintro #Hinv
  unfold imgFree
  iintro !> %E %hE
  imod inv_acc_timeless hE $$ Hinv with ⟨⟨%m, Hq⟩, Hcl⟩
  imodintro
  iexists m
  iframe Hq
  iintro %m' Hq'
  imod Hcl $$ [Hq'] with -
  · iexists m'; iexact Hq'
  imodintro
  itrivial

/-- (#68 H2b, hook R9) **The kit's image invariant**: allocated from the client's quarter. -/
theorem imgLaw_alloc (E : CoPset) (γ : GNames) (ownSS : SnapLatest → IProp GF) (i : SID) (m : Img) :
    imgQ (GF := GF) γ i m ⊢ |={E}=> imgLaw γ RaftHooks.trivial ownSS i := by
  iintro Hq
  imod inv_alloc (nroot .@ "hraftimg") E iprop(∃ m, imgQ γ i m) $$ [Hq] with #Hinv
  · inext; iexists m; iexact Hq
  imodintro
  iapply imgLaw_inv γ ownSS i $$ Hinv

/-- (#68 H2b, hook R9) **The kit's image invariant**, with its law and its access for raft's crash laws. -/
theorem imgLaw_alloc_free (E : CoPset) (γ : GNames) (ownSS : SnapLatest → IProp GF) (i : SID) (m : Img) :
    imgQ (GF := GF) γ i m ⊢ |={E}=> imgLaw γ RaftHooks.trivial ownSS i ∗ imgFree γ (nroot .@ "hraftimg") i := by
  iintro Hq
  imod inv_alloc (nroot .@ "hraftimg") E iprop(∃ m, imgQ γ i m) $$ [Hq] with #Hinv
  · inext; iexists m; iexact Hq
  imodintro
  isplitl
  · iapply imgLaw_inv γ ownSS i $$ Hinv
  · iapply imgFree_inv γ i $$ Hinv

/-- (#68 H2b, hook R9) **A log store, for raft with the trivial hooks** (the kits). -/
theorem isLogStore_triv [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions]
    (x : GoInterfaceOk) (own : LogAbs → IProp GF) (Wl : LogOp → IProp GF) (i : SID) :
    isLogStore x own Wl ⊢ isLogStoreH x own Wl (fun op => (RaftHooks.trivial (GF := GF)).img.ar i op.w)
      (fun op => (RaftHooks.trivial (GF := GF)).img.cl i op.w) :=
  isLogStore_H x own Wl _

/-- (#68 H2b, hook R9) **A stable store, for raft with the trivial hooks** (the kits). -/
theorem isStableStore_triv [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions]
    (x : GoInterfaceOk) (own : StableAbs → IProp GF) (Ws Wb : StableOp → IProp GF) (hW : ∀ op, Ws op ⊢ Wb op)
    (i : SID) :
    isStableStore x own Ws ⊢ isStableStoreH x own Ws Wb (fun op => (RaftHooks.trivial (GF := GF)).img.ar i op.w)
      (fun op => (RaftHooks.trivial (GF := GF)).img.cl i op.w) :=
  isStableStore_H x own Ws Wb _ hW

end law

end github_com.hashicorp.raft

end Perennial
