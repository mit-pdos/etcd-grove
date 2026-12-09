/- Lean-first (no Rocq counterpart).

# The WAL row lent to code's plain AUs (hNS H7, F1; 2026-12-09)

A first start's keep slot holds the WAL directory's disk fragment (`walNoSaveF0`); `wal.Discard`'s first AU and
`wal.Create`'s rename AU are plain (no `notCrashed`), so they cannot open the slot. The row lends the fragment
(`walLentF`, ledger "hNS H7 (d) + F1", amendments (l) and (o), coordinator-E #84 7541023627, 7541139073, 7541221981):
an invariant `walLentN` holding the fragment or, once the lend is cancelled, the whole token `γl`, half of which the
row keeps and half code. Code reads the fragment at its plain AUs (`walLent_acc`); code and the row together cancel
the lend inside a slot open (`walLentF_cancel`), and a crash reads the lent fragment through the keep lemmas
(`memberFirst_walCrash`'s third arm).

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, F1) The lend's content at the incarnation `i` and state `o` (`walLentI`'s left arm but the state ghost's
half). -/
def walLentCI (h : WalH GF) (i : Nat) (o : Option WalDur) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.walDirIsI (W := h.W) h.dir i o ∗
    ⌜∀ d, o = some d → walNoSaveD d⌝ ∗ (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i))

/-- (hNS H7, F1, (α)) The lend's content: `walLentI`'s left arm, with the state ghost `γs`'s half. -/
def walLentC (h : WalH GF) (γs : GName) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := h.W) h.dir i o ∗
      ⌜∀ d, o = some d → walNoSaveD d⌝ ∗ (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗
      ghostVar γs (1 : Qp).half (i, o))

theorem walLentC_iff (h : WalH GF) (γs : GName) :
    walLentC h γs ⊣⊢ ∃ (i : Nat) (o : Option WalDur), walLentCI h i o ∗ ghostVar γs (1 : Qp).half (i, o) := by
  unfold walLentC walLentCI
  constructor
  · iintro ⟨%i, %o, Hd, %ho, Hc, Hs⟩
    iexists i, o
    iframe Hd Hc Hs
    ipureintro; exact ho
  · iintro ⟨%i, %o, ⟨Hd, %ho, Hc⟩, Hs⟩
    iexists i, o
    iframe Hd Hc Hs
    ipureintro; exact ho

theorem walLentI_eq (h : WalH GF) (γl γs : GName) :
    walLentI h γl γs = iprop(walLentC h γs ∨ dghostVar γl (DFrac.own 1) ()) := rfl

instance walLentCI_timeless (h : WalH GF) (i : Nat) (o : Option WalDur) : Timeless (walLentCI h i o) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  have : ∀ i, Timeless (WalFs.walCleanI (W := h.W) h.dir i) := fun _ => by unfold WalFs.walCleanI; infer_instance
  unfold walLentCI; infer_instance

instance walLentC_timeless (h : WalH GF) (γs : GName) : Timeless (walLentC h γs) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  have : ∀ i, Timeless (WalFs.walCleanI (W := h.W) h.dir i) := fun _ => by unfold WalFs.walCleanI; infer_instance
  unfold walLentC; infer_instance

/-- (hNS H7, F1) **The lend's content is the row's fragment at `blank = false`** (`walNoSaveF0I`'s third arm). -/
theorem walLentCI_F0I (h : WalH GF) (i : Nat) (o : Option WalDur) : walLentCI h i o ⊢ walNoSaveF0I h false i o := by
  unfold walLentCI walNoSaveF0I
  iintro ⟨Hd, %ho, Hc⟩
  iframe Hd Hc
  isplitr
  · ipureintro; exact ho
  iright; iright; ipureintro; rfl

/-- The row's fragment is the lend's content. -/
theorem walNoSaveF0I_CI (h : WalH GF) (blank : Bool) (i : Nat) (o : Option WalDur) :
    walNoSaveF0I h blank i o ⊢ walLentCI h i o := by
  unfold walLentCI walNoSaveF0I
  iintro ⟨Hd, %ho, Hc, -⟩
  iframe Hd Hc
  ipureintro; exact ho

/-- (hNS H7, F1, plan §3 item 3; (α)) **Lending the WAL row** at the state `(i, o)` recorded by both halves of the row's
state ghost `γw`: the fragment into a fresh invariant `walLentN` with half of a fresh state ghost `γs` at `(i, o)`, the
token `γl` halved: the row's half in `walLentF`, code's half, `γs`'s other half and a copy of the invariant out; both
halves of `γw` at `.lent γl`. A ghost and an invariant allocation: no slot open. -/
theorem walRow_lend (h : WalH GF) (γw : GName) (i : Nat) (o : Option WalDur) (E : CoPset) :
    ⊢ walLentCI h i o -∗ ghostVar γw (1 : Qp).half (WalRowSt.own i o) -∗
      ghostVar γw (1 : Qp).half (WalRowSt.own i o) ={E}=∗
      ∃ γl γs, walLentF h γl γs ∗ ghostVar γw (1 : Qp).half (WalRowSt.lent γl) ∗
        ghostVar γw (1 : Qp).half (WalRowSt.lent γl) ∗ dghostVar γl (DFrac.own (1 : Qp).half) () ∗
        inv walLentN (walLentI h γl γs) ∗ ghostVar γs (1 : Qp).half (i, o) := by
  iintro Hc Hw1 Hw2
  imod dghostVar_alloc (GF := GF) () with ⟨%γl, Ht⟩
  icases dghostVar_split γl () (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Ht] with ⟨Ht1, Ht2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Ht
  imod ghostVar_alloc (GF := GF) (i, o) with ⟨%γs, Hs⟩
  icases (ghostVar_split_half (GF := GF) γs 1 (i, o)).1 $$ Hs with ⟨Hs1, Hs2⟩
  imod ghostVar_update_halves (GF := GF) (WalRowSt.lent γl) γw _ _ $$ Hw1 Hw2 with ⟨Hw1, Hw2⟩
  imod inv_alloc walLentN E (walLentI h γl γs) $$ [Hc Hs1] with #Hinv
  · inext
    rw [walLentI_eq]
    ileft
    iapply (walLentC_iff h γs).2
    iexists i, o
    iframe Hc Hs1
  imodintro
  iexists γl, γs
  unfold walLentF
  iframe Ht1 Ht2 Hinv Hw1 Hw2 Hs2

/-- (hNS H7, F1, plan §3 item 3') **Code's access to the lent fragment** at a plain AU: code's half of the token
excludes the cancelled arm. -/
theorem walLent_acc (h : WalH GF) (γl γs : GName) (E : CoPset) (hE : ↑walLentN ⊆ E) :
    ⊢ inv walLentN (walLentI h γl γs) -∗ dghostVar γl (DFrac.own (1 : Qp).half) () ={E, E \ ↑walLentN}=∗
      walLentC h γs ∗ dghostVar γl (DFrac.own (1 : Qp).half) () ∗ (walLentC h γs ={E \ ↑walLentN, E}=∗ True) := by
  iintro #Hinv Ht
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  rw [walLentI_eq]
  icases Hi with (>Hc | >Hf)
  · imodintro
    iframe Hc Ht
    iintro Hc
    iapply Hclose
    inext; ileft; iexact Hc
  · iexfalso; iapply walLent_tok_excl γl $$ Hf Ht

/-- (hNS H7, F1, plan §3 items 4-5) **Cancelling the lend** with both halves of the token: the fragment back (with
the state ghost's half), the whole token in the invariant. Inside a slot open (`walLentN` disjoint from `srvKeepN`). -/
theorem walLentF_cancel (h : WalH GF) (γl γs : GName) (E : CoPset) (hE : ↑walLentN ⊆ E) :
    ⊢ walLentF h γl γs -∗ dghostVar γl (DFrac.own (1 : Qp).half) () ={E}=∗ walLentC h γs := by
  unfold walLentF
  iintro ⟨Ht1, #Hinv⟩ Ht2
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  rw [walLentI_eq]
  icases Hi with (>Hc | >Hf)
  · icombine Ht1 Ht2 as Ht
    imod Hclose $$ [Ht] with -
    · inext; iright
      iexact Ht
    imodintro; iexact Hc
  · iexfalso; iapply walLent_tok_excl γl $$ Hf Ht1

/-- (hNS H7, (α)) **Cancelling the lend at code's copy of the invariant**: the row's half of the token (its own copy
of the invariant is under the slot's `▷`), code's half and code's invariant. -/
theorem walLent_cancel2 (h : WalH GF) (γl γs : GName) (E : CoPset) (hE : ↑walLentN ⊆ E) :
    ⊢ inv walLentN (walLentI h γl γs) -∗ dghostVar γl (DFrac.own (1 : Qp).half) () -∗
      dghostVar γl (DFrac.own (1 : Qp).half) () ={E}=∗ walLentC h γs := by
  iintro #Hinv Ht1 Ht2
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  rw [walLentI_eq]
  icases Hi with (>Hc | >Hf)
  · icombine Ht1 Ht2 as Ht
    imod Hclose $$ [Ht] with -
    · inext; iright
      iexact Ht
    imodintro; iexact Hc
  · iexfalso; iapply walLent_tok_excl γl $$ Hf Ht1

/-- (hNS H7, (α)) **The lend reads only the handle's area** (the WAL area's instances, directory and names). -/
theorem walLentI_toWalA {h1 h2 : WalH GF} (e : h1.toWalA = h2.toWalA) (γl γs : GName) :
    walLentI h1 γl γs = walLentI h2 γl γs := by
  obtain ⟨a1, _, _, _, _, _⟩ := h1
  obtain ⟨a2, _, _, _, _, _⟩ := h2
  simp only at e
  subst e
  rfl

/-- (hNS H7, (α)) **The lend's state agrees with code's half**. -/
theorem walLentC_agree (h : WalH GF) (γs : GName) (i : Nat) (o : Option WalDur) :
    ⊢ walLentC h γs -∗ ghostVar γs (1 : Qp).half (i, o) -∗
      walLentCI h i o ∗ ghostVar γs (1 : Qp).half (i, o) ∗ ghostVar γs (1 : Qp).half (i, o) := by
  iintro Hc Hs2
  icases (walLentC_iff h γs).1 $$ Hc with ⟨%i', %o', Hc, Hs1⟩
  icases ghostVar_agree (GF := GF) γs _ _ _ _ $$ Hs1 Hs2 with %Heq
  cases Heq
  iframe Hc Hs1 Hs2

end lend

end EtcdGrove
end Perennial
