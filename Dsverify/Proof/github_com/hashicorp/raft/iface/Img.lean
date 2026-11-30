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

/-- What raft brings to the image law at the step `e`: the store's evidence of the write; under a
snapshot, also the snapshot store's client view, at a latest that is not empty. -/
def imgPre (hk : RaftHooks GF) (ownSS : SnapLatest → IProp GF) (i : SID) : ImgEv → IProp GF
  | .w op => hk.img.ar i op
  | .wsnap op lat => iprop(hk.img.ar i op ∗ ▷ ownSS lat ∗ ⌜lat ≠ none⌝)
  | .snap lat => iprop(▷ ownSS lat ∗ ⌜lat ≠ none⌝)
  | .lead => iprop(True)

/-- What raft gets back: the evidence that the write's step was made (and the snapshot store's view). -/
def imgPost (hk : RaftHooks GF) (ownSS : SnapLatest → IProp GF) (i : SID) : ImgEv → IProp GF
  | .w op => hk.img.cl i op
  | .wsnap op lat => iprop(hk.img.cl i op ∗ ▷ ownSS lat)
  | .snap lat => iprop(▷ ownSS lat)
  | .lead => iprop(True)

/-- **The client's image law** at server `i` (`NewRaft`'s premise; persistent): an accessor of its
quarter of `i`'s image, under its namespace, closed with the step's new image (`ImgStep`), `gprot`'s
invariant available inside. -/
def imgLaw (γ : GNames) (hk : RaftHooks GF) (ownSS : SnapLatest → IProp GF) (i : SID) : IProp GF :=
  iprop(□ ∀ (E : CoPset) (e : ImgEv), ⌜↑hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑hk.img.N⌝ -∗ imgPre hk ownSS i e -∗
    |={E, E \ ↑hk.img.N}=> ∃ m : Img, imgQ γ i m ∗
      (∀ m' : Img, ⌜ImgStep e m m'⌝ -∗ imgQ γ i m' ={E \ ↑hk.img.N, E}=∗ imgPost hk ownSS i e))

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
  iintro !> %E %e %hE Hpre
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
  · simp only [RaftHooks.trivial]; itrivial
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
