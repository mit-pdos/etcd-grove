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

/-- (hNS H7, F1) The lend's content: `walLentI`'s left arm. -/
def walLentC (h : WalH GF) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := h.W) h.dir i o ∗
    ⌜∀ d, o = some d → walNoSaveD d⌝ ∗ (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i))

theorem walLentI_eq (h : WalH GF) (γl : GName) :
    walLentI h γl = iprop(walLentC h ∨ dghostVar γl (DFrac.own 1) ()) := rfl

instance walLentC_timeless (h : WalH GF) : Timeless (walLentC h) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  have : ∀ i, Timeless (WalFs.walCleanI (W := h.W) h.dir i) := fun _ => by unfold WalFs.walCleanI; infer_instance
  unfold walLentC; infer_instance

/-- (hNS H7, F1) **The lend's content is the row's fragment at `blank = false`** (`walNoSaveF0`'s third arm). -/
theorem walLentC_F0 (h : WalH GF) : walLentC h ⊢ walNoSaveF0 h false := by
  unfold walLentC walNoSaveF0
  iintro ⟨%i, %o, Hd, %ho, Hc⟩
  iexists i, o
  iframe Hd Hc
  isplitr
  · ipureintro; exact ho
  iright; iright; ipureintro; rfl

/-- (hNS H7, F1, plan §3 item 3) **Lending the WAL row** (at `blank = false`): the fragment into a fresh invariant
`walLentN`, the token `γl` halved: the row's half in `walLentF`, code's half and a copy of the invariant out. A ghost
and an invariant allocation: no slot open, no `notCrashed`. -/
theorem walRow_lend (h : WalH GF) (E : CoPset) :
    ⊢ walNoSaveF0 h false ={E}=∗ ∃ γl, walLentF h γl ∗ dghostVar γl (DFrac.own (1 : Qp).half) () ∗
      inv walLentN (walLentI h γl) := by
  unfold walNoSaveF0
  iintro ⟨%i, %o, Hd, %ho, Hc, -⟩
  imod dghostVar_alloc (GF := GF) () with ⟨%γl, Ht⟩
  icases dghostVar_split γl () (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Ht] with ⟨Ht1, Ht2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Ht
  imod inv_alloc walLentN E (walLentI h γl) $$ [Hd Hc] with #Hinv
  · inext
    rw [walLentI_eq]
    ileft
    unfold walLentC
    iexists i, o
    iframe Hd Hc
    ipureintro; exact ho
  imodintro
  iexists γl
  unfold walLentF
  iframe Ht1 Ht2 Hinv

/-- (hNS H7, F1, plan §3 item 3') **Code's access to the lent fragment** at a plain AU: code's half of the token
excludes the cancelled arm. -/
theorem walLent_acc (h : WalH GF) (γl : GName) (E : CoPset) (hE : ↑walLentN ⊆ E) :
    ⊢ inv walLentN (walLentI h γl) -∗ dghostVar γl (DFrac.own (1 : Qp).half) () ={E, E \ ↑walLentN}=∗
      walLentC h ∗ dghostVar γl (DFrac.own (1 : Qp).half) () ∗ (walLentC h ={E \ ↑walLentN, E}=∗ True) := by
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

/-- (hNS H7, F1, plan §3 items 4-5) **Cancelling the lend** with both halves of the token: the fragment back, the
whole token in the invariant. Inside a slot open (`walLentN` disjoint from `srvKeepN`); the caller closes the row at
`walNoSaveF0` (by `walLentC_F0` at `blank = false`, or at the fragment's new shape) or `walNoSaveF1`. -/
theorem walLentF_cancel (h : WalH GF) (γl : GName) (E : CoPset) (hE : ↑walLentN ⊆ E) :
    ⊢ walLentF h γl -∗ dghostVar γl (DFrac.own (1 : Qp).half) () ={E}=∗ walLentC h := by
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

end lend

end EtcdGrove
end Perennial
