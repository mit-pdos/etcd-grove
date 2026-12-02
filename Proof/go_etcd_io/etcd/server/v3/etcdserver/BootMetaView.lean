/-
**The boot window's meta view** (bootstrap restart, 2026-12-02): the reads of the stored consistent index
(and term) that a restart makes between `OpenBackend` and the apply loop (`bootstrapBackend`'s
`ci.ConsistentIndex()`, `recoverSnapshot`'s `RecoverSnapshotBackend` (`schema.ReadConsistentIndex`) and
`kvindex`, `bootstrapWALFromSnapshot`'s `catchUpWithBackend`) return exactly the keys the backend was opened
with, even after the background commits' hooks have written the meta keys. Definitions, a law (open, as
`bootstrapBackend.metaSnap.law` is) and lemmas proved from the apply protocol's invariant (`InvApply.lean`).
Lean-first.

**Why the protocol's read view does not do.** `readView γ m` (`InvApply.lean`) borrows `γ.wr`'s whole `false`
from the invariant: it exists only while no commit has stored meta keys since the open. At a restart the
consistent index is loaded (`ci = γ.m0.1 ≠ 0`, `ci_load_store_au`) before `recoverSnapshot`, and every commit
of the backend's loop (`OnPreCommitUnsafe` → `UnsafeSave`) stores it again (`commit_save_au` sets
`wrDone`); after that, `readView` is gone for good. Nor does any view borrowed from the invariant have a
persistent opener (the `□ (|={⊤,E}=> ∃ m, View m ∗ …)` premise of `bootstrappedWAL.catchUpWithBackend.spec`,
`bootstrapWALFromSnapshot.spec` and the proposed `storage.RecoverSnapshotBackend.spec`): what it borrows
holds only at some states.

**What is true of Go.** In the boot window the only writers of the two keys are the commits' hooks, which
store `ci`'s pair; `ci` is `0` (store nothing) or the loaded pair `γ.m0` (store it again: `metaAfterSave`
of the same pair is the pair). In the protocol's terms: while the protocol's state `s` is in the window
(`bootWinSt`: nothing in flight, `s.k ∈ {0, γ.m0.1}`) at the backend's physical names (`γ.ph` current),
`ciEff γ s.k` has been `γ.m0.1` since the names became current (it never decreases at one names: the
`hle` of `consInv_close`, and `ci_swap_au` moves to new names), so every commit since stored `γ.m0.1` with
`ci`'s term, which the load set to `γ.m0.2` (the apply thread, whose half the boot thread holds, is the only
other writer of the pair, and each of its steps moves `ciEff` strictly up). The invariant records only
`mi ≤ ciEff` of the stored index, not this history, so the fact is a law (`bootstrapBackend.metaBoot.law`)
at the same place, and of the same kind, as `bootstrapBackend.metaSnap.law`: what the real `ReadTx` reads
of the hook's keys is not in the backend's proved model (`CindexBackend.lean`'s header).

**The design.**
- `bootView γ m` (the law's view): at the read's linearization point, the invariant's halves of the
  protocol's state (at a window state) and of the current names (`γ.ph`), lent; `m = γ.m0`. A reader holding
  the apply thread's half at a window state makes it (`read_boot_au`, `read_ci_boot_au`), with the invariant
  only: no `wr` is read, so it survives any number of commits.
- `bootMetaAt γ γB P bl b`: `b` is `bl`, whose `ReadTx` reads the meta keys at `bootView γ` (`isMetaBackend`)
  for a reader slot `metaSlot γB P bl` (the caller's, as `applyMeta`'s), no unlocked read (`BL := False`).
- **The gate moves into the token** (`isMetaBackend_gate`, generic): a backend read at a view `V'` that a
  resource `G` lends from a pure view `V` (`metaLend`) is read at `V` with `G` added to the reader's token.
  At the boot window (`bootMetaAt_gate`): `isMetaBackend b (⊤ \ ↑applyN) (pureMeta γ.m0) (metaSlot ∗
  applyThread γ s) (False ∗ applyThread γ s)`. The view is pure, so the persistent openers exist
  (`pureMeta_open_le`, `pureMeta_open_eq`); the apply thread's half rides in the token, which `RLock` takes
  and `RUnlock` gives back, at the same state `s`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.etcdserver

/-! ## The window -/

/-- **The boot window's states**: nothing in flight, and the consistent index unloaded (`0`) or loaded with
the meta keys the backend was opened with (`γ.m0.1`). `consInv_alloc`'s and `ci_swap_au`'s states, the
load's (`stLoaded`) and a restart's `bootOkR` state `⟨γ.m0.1, γ.m0.1, 0, false⟩` are in it; the apply
thread's first step (`hook_set_au`, `ci_advance_au`) leaves it. -/
def bootWinSt (γ : ApplyNames) (s : ApplyState) : Prop :=
  s.pending = false ∧ (s.k = W64 0 ∨ s.k = γ.m0.1)

/-- In the window the consistent index, as an index, is the stored one the backend was opened with. -/
theorem bootWinSt_ciEff {γ : ApplyNames} {s : ApplyState} (h : bootWinSt γ s) :
    ciEff γ s.k = γ.m0.1 := by
  unfold ciEff
  rcases h.2 with h0 | h1
  · rw [if_pos h0]
  · by_cases h0 : s.k = W64 0
    · rw [if_pos h0]
    · rw [if_neg h0]; exact h1

/-- The load (`ConsistentIndex`/`UnsafeConsistentIndex` at `0`) keeps the window. -/
theorem bootWinSt_loaded {γ : ApplyNames} {s : ApplyState} (h : bootWinSt γ s) :
    bootWinSt γ (stLoaded γ s) := by
  unfold stLoaded
  by_cases h0 : s.k = W64 0
  · rw [if_pos h0]; exact ⟨h.1, Or.inr rfl⟩
  · rw [if_neg h0]; exact h

/-- A restart's loaded state (`bootOkR`'s `Hthr`) is in the window. -/
theorem bootWinSt_restart (γ : ApplyNames) :
    bootWinSt γ ⟨γ.m0.1, γ.m0.1, W64 0, false⟩ := ⟨rfl, Or.inr rfl⟩

/-- A state at `0` with nothing in flight (`consInv_alloc`'s, `ci_swap_au`'s) is in the window. -/
theorem bootWinSt_zero (γ : ApplyNames) (p e : w64) :
    bootWinSt γ ⟨W64 0, p, e, false⟩ := ⟨rfl, Or.inl rfl⟩

/-! ## The views -/

section views
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The pure view of the meta keys `m0`**: a read returns `m0`. -/
abbrev pureMeta (m0 : MetaCI) (m : MetaCI) : IProp GF := iprop(⌜m = m0⌝)

/-- **The boot window's view** of the meta keys at the names `γ`: the invariant's halves of the protocol's
state, at a window state, and of the current names, `γ.ph` (lent by a reader at its linearization point:
`read_boot_au`); the keys read are the ones the backend was opened with. -/
def bootView (γ : ApplyNames) (m : MetaCI) : IProp GF :=
  iprop(∃ s : ApplyState, ghostVar γ.st (1 : Qp).half s ∗ curOwn γ ∗ ⌜bootWinSt γ s ∧ m = γ.m0⌝)

/-- **`G` lends the view `V'` from the pure view `V`** at the mask `E` (persistent): a read of `V` and `G`
make a read of `V'` that gives `G` back. -/
def metaLend (E : CoPset) (V V' : MetaCI → IProp GF) (G : IProp GF) : IProp GF :=
  iprop(□ ∀ Ψ : MetaCI → IProp GF, G -∗ readAU E V Ψ -∗ readAU E V' (fun m => iprop(G ∗ Ψ m)))

instance metaLend_persistent (E : CoPset) (V V' : MetaCI → IProp GF) (G : IProp GF) :
    Persistent (metaLend E V V' G) := by
  unfold metaLend; infer_instance

/-- A read's opening may be preceded by an update at `⊤`. -/
theorem readAU_fupd (E : CoPset) (V Ψ : MetaCI → IProp GF) :
    (|={⊤}=> readAU E V Ψ) ⊢ readAU E V Ψ := by
  unfold readAU
  iintro H
  imod H with H
  iexact H

/-- A lend, used: its continuation weakened, `G` given to it. -/
theorem metaLend_apply (E : CoPset) (V V' : MetaCI → IProp GF) (G : IProp GF)
    (Ψ Ψ' : MetaCI → IProp GF) :
    metaLend E V V' G ⊢ G -∗ readAU E V Ψ -∗ (∀ m, G -∗ Ψ m -∗ Ψ' m) -∗ readAU E V' Ψ' := by
  iintro #HL HG HAU HW
  iunfold metaLend at HL
  ihave H := HL $$ %Ψ HG HAU
  iapply readAU_wand $$ H
  iintro %m ⟨HG, HΨ⟩
  iapply HW $$ HG HΨ

/-- A value readable under `A` is readable under `B` if `B` lends `A` and takes it back. -/
theorem metaValsA_mono (A B : IProp GF) (vs : GoSlice) (x : w64) (h : B ⊢ A ∗ (A -∗ B)) :
    metaValsA A vs x ⊢ metaValsA B vs x := by
  unfold metaValsA
  by_cases hx : x = W64 0
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, if_neg hx]
    iintro ⟨%s, #Hvs, #Hacc⟩
    iexists s
    isplitr
    · iexact Hvs
    iintro !> HB
    icases h $$ HB with ⟨HA, Hret⟩
    icases Hacc $$ HA with ⟨%dq, Hs, Hback⟩
    iexists dq
    iframe Hs
    iintro Hs
    iapply Hret
    iapply Hback $$ Hs

/-- The token with `G` lends the token and takes it back. -/
theorem acc_gate (Tok G : IProp GF) :
    iprop(iprop(True) ∗ iprop(Tok ∗ G)) ⊢
      iprop(iprop(True) ∗ Tok) ∗ (iprop(iprop(True) ∗ Tok) -∗ iprop(iprop(True) ∗ iprop(Tok ∗ G))) := by
  iintro ⟨-, HT, HG⟩
  isplitl [HT]
  · isplitr
    · itrivial
    · iexact HT
  · iintro ⟨-, HT⟩
    isplitr
    · itrivial
    · iframe HT HG

/-- **A read with the gate in the token**: a range read at the lent view `V'` is one at the pure view `V`
holding `G` with the token. -/
theorem metaRangeSpec_gate (r : GoInterfaceOk) (keyName : GoString) (sel : MetaCI → w64) (E : CoPset)
    (V V' : MetaCI → IProp GF) (Tok G : IProp GF) :
    metaLend E V V' G ⊢ metaRangeSpec r keyName sel E V' (fun _ => iprop(True)) Tok -∗
      metaRangeSpec r keyName sel E V (fun _ => iprop(True)) iprop(Tok ∗ G) := by
  iintro #HL Hr
  iunfold metaRangeSpec at Hr
  iunfold metaRangeSpec
  iintro %b %key %Φ #HM #Hk ⟨HT, HG⟩ HAU
  iapply Hr $$ %b %key %Φ HM Hk HT
  iapply metaLend_apply $$ HL HG HAU
  iintro %m HG HΨ
  try dsimp only
  iintro %ks %vs ⟨#Hv, HT⟩
  iapply HΨ $$ %ks %vs
  isplitr [HT HG]
  · iapply (metaValsA_mono _ _ vs (sel m) (acc_gate Tok G)) $$ Hv
  · iframe HT HG

/-- `metaReader` with the gate in the token. -/
theorem metaReader_gate (r : GoInterfaceOk) (E : CoPset) (V V' : MetaCI → IProp GF) (Tok G : IProp GF) :
    metaLend E V V' G ⊢ metaReader r E V' (fun _ => iprop(True)) Tok -∗
      metaReader r E V (fun _ => iprop(True)) iprop(Tok ∗ G) := by
  iintro #HL Hr
  iunfold metaReader at Hr
  icases Hr with ⟨#Hi, #Ht⟩
  iunfold metaReader
  isplitr
  · iintro !>
    iapply metaRangeSpec_gate $$ HL Hi
  · iintro !>
    iapply metaRangeSpec_gate $$ HL Ht

/-- `metaReadTx` with the gate in the reader's token: `RLock` takes `RT ∗ G` (`G` kept with the locked
read's token), `RUnlock` gives it back. -/
theorem metaReadTx_gate (rt : GoInterfaceOk) (E : CoPset) (V V' : MetaCI → IProp GF) (RT G : IProp GF) :
    metaLend E V V' G ⊢ metaReadTx rt E V' RT -∗ metaReadTx rt E V iprop(RT ∗ G) := by
  iintro #HL Htx
  iunfold metaReadTx at Htx
  icases Htx with #Htx
  iunfold metaReadTx
  iintro !> %Φ !> ⟨HRT, HG⟩ HΦ
  wp_apply Htx $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #HRU⟩
  iapply HΦ
  iexists iprop(Tok ∗ G)
  isplitl [HTok HG]
  · iframe HTok HG
  isplitr
  · iapply metaReader_gate $$ HL Hrd
  iintro !> %Φ' !> ⟨HTok, HG⟩ HΦ'
  wp_apply HRU $$ [$HTok] as HRT
  iapply HΦ'
  iframe HRT HG

/-- **`isMetaBackend` with the gate in the tokens** (generic): a backend whose `ReadTx` reads the lent view
`V'` reads the pure view `V` for the tokens with `G` added. -/
theorem isMetaBackend_gate (b : GoInterface) (E : CoPset) (V V' : MetaCI → IProp GF) (RT BL G : IProp GF) :
    metaLend E V V' G ⊢ isMetaBackend b E V' RT BL -∗ isMetaBackend b E V iprop(RT ∗ G) iprop(BL ∗ G) := by
  iintro #HL Hm
  iunfold isMetaBackend at Hm
  icases Hm with ⟨%bi, %Hb, #HR⟩
  iunfold isMetaBackend
  iexists bi
  isplitr
  · ipureintro; exact Hb
  iintro !> %Φ !> - HΦ
  wp_apply HR as %rt ⟨#Htx, #Hrd⟩
  iapply HΦ
  isplitr
  · iapply metaReadTx_gate $$ HL Htx
  · iapply metaReader_gate $$ HL Hrd

/-- **The persistent opener of the pure view**, at an upper bound of the index (`catchUpWithBackend.spec`'s
and `bootstrapWALFromSnapshot.spec`'s premise, at `View := pureMeta m0`). -/
theorem pureMeta_open_le (m0 : MetaCI) (c : w64) (h : uint.nat m0.1 ≤ uint.nat c) (E : CoPset) :
    ⊢ □ (|={⊤,E}=> ∃ m : MetaCI, pureMeta (GF := GF) m0 m ∗ ⌜uint.nat m.1 ≤ uint.nat c⌝ ∗
      (pureMeta m0 m ={E,⊤}=∗ True)) := by
  iintro !>
  iapply fupd_mask_intro (show E ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)
  iintro Hcl
  iexists m0
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact h
  iintro -
  imod Hcl with -
  imodintro
  itrivial

/-- **The persistent opener of the pure view**, at the index (the proposed
`storage.RecoverSnapshotBackend.spec`'s premise, at `View := pureMeta m0`, `c := m0.1`). -/
theorem pureMeta_open_eq (m0 : MetaCI) (E : CoPset) :
    ⊢ □ (|={⊤,E}=> ∃ m : MetaCI, pureMeta (GF := GF) m0 m ∗ ⌜m.1 = m0.1⌝ ∗
      (pureMeta m0 m ={E,⊤}=∗ True)) := by
  iintro !>
  iapply fupd_mask_intro (show E ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)
  iintro Hcl
  iexists m0
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  iintro -
  imod Hcl with -
  imodintro
  itrivial

/- The protocol's image row: the reads below are generic over it. -/
variable {Rw : TRow GF}

/-- **One read of the boot view** by the holder of the apply thread's half at a window state `s`: it reads
`γ.m0`, whatever commits stored since the open (no `wr` is read). -/
theorem read_boot_au (γ : ApplyNames) (s : ApplyState) (hs : bootWinSt γ s) (Ψ : MetaCI → IProp GF) :
    inv applyN (consInv γ Rw) ⊢ applyThread γ s -∗ (applyThread γ s -∗ Ψ γ.m0) -∗
      readAU (⊤ \ ↑applyN) (bootView γ) Ψ := by
  iintro #Hinv Hst HΨ
  unfold readAU
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  imodintro
  iexists γ.m0
  isplitl [Hs Hci]
  · iunfold bootView
    iexists s
    isplitl [Hs]
    · iexact Hs
    isplitl [Hci]
    · iexact Hci
    ipureintro; exact ⟨hs, rfl⟩
  iintro Hv
  iunfold bootView at Hv
  icases Hv with ⟨%s1, Hs, Hci, %Hs1⟩
  icombine Hst Hs gives %Heq'
  obtain ⟨_, rfl⟩ := Heq'
  imod Hclose $$ [Hci Hr Hk Hs Hm Hw Hrel Hfzt] with -
  · inext
    iapply consInv_close γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    ipureintro
    exact ⟨Hmk, Hk0, Hw0⟩
  imodintro
  iapply HΨ
  iunfold applyThread
  iframe Hcu
  iexact Hst

/-- **The two reads of `UnsafeReadConsistentIndex` at the boot view** (a window state): they return
`loadedMeta γ.m0`, the pair the load stores. -/
theorem read_ci_boot_au (γ : ApplyNames) (s : ApplyState) (hs : bootWinSt γ s) (Ψ : MetaCI → IProp GF) :
    inv applyN (consInv γ Rw) ⊢ applyThread γ s -∗ (applyThread γ s -∗ Ψ (loadedMeta γ.m0)) -∗
      readCIAU (⊤ \ ↑applyN) (bootView γ) Ψ := by
  iintro #Hinv Hst HΨ
  unfold readCIAU
  iapply read_boot_au γ s hs $$ Hinv Hst
  iintro Hst
  unfold loadedMeta
  by_cases h0 : γ.m0.1 = W64 0
  · simp only [h0, ↓reduceIte]
    iapply HΨ $$ Hst
  · simp only [h0, ↓reduceIte]
    iapply read_boot_au γ s hs $$ Hinv Hst
    iintro Hst
    iapply HΨ $$ Hst

/-- **The apply thread's half at a window state lends the boot view from the pure view of `γ.m0`.** -/
theorem bootLend (γ : ApplyNames) (s : ApplyState) (hs : bootWinSt γ s) :
    inv applyN (consInv γ Rw) ⊢
      metaLend (⊤ \ ↑applyN) (pureMeta γ.m0) (bootView γ) (applyThread γ s) := by
  iintro #Hinv
  iunfold metaLend
  iintro !> %Ψ Hst HAU
  iapply readAU_fupd
  iunfold readAU at HAU
  imod HAU with ⟨%m, %hm, Hcl⟩
  ihave HΨ := Hcl $$ %hm
  imod HΨ with HΨ
  imodintro
  subst hm
  iapply read_boot_au γ s hs (fun m => iprop(applyThread γ s ∗ Ψ m)) $$ Hinv Hst
  iintro Hst
  try dsimp only
  iframe Hst HΨ

end views

/-! ## The law -/

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The boot window's meta reads of the backend `bl`, at its names** (persistent): `b` is `bl`, whose
`ReadTx` reads the meta keys at the boot view `bootView γ` (`isMetaBackend`) for one of its reader slots
(`metaSlot γB P bl`, the caller's: `RLock` takes it, `RUnlock` gives it back); no read without `RLock`
(`BL := False`: the boot window makes none, and the apply thread's keep `applyMetaAt`'s). -/
def bootMetaAt (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (b : GoInterface) :
    IProp GF :=
  iprop(⌜b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗
    isMetaBackend b (⊤ \ ↑applyN) (bootView γ) (metaSlot γB P bl) iprop(False))

instance bootMetaAt_persistent (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) : Persistent (bootMetaAt (GF := GF) γ γB P bl b) := by
  unfold bootMetaAt; infer_instance

/-- **TEMPORARY (a gap, as `bootstrapBackend.metaSnap.law`): the boot window's meta reads of a backend
opened at the apply protocol's names**, in `metaSnap.law`'s shape (the same premises at the open, which come
back; any image row), with `bootMetaAt` for `applyMetaAt`: every read of the real `ReadTx`'s meta keys made
while the protocol is in the boot window at the backend's names (`bootView`) returns the keys the backend
was opened with (`π.m0`). True of Go: the file's header. Not provable from the backend's proved model, which
says nothing of what `ReadTx` reads of the hook's keys (`CindexBackend.lean`). Unlike `metaSnap.law`'s view
(`readView`), the boot view survives the commits that store the loaded index again, and its reads hold no
batch-lock token (none is made in the window). -/
abbrev bootstrapBackend.metaBoot.law : Prop :=
  ∀ (cl : Cluster) (γA : ApplyNames) (Rw : TRow GF), inv applyN (consInv (GF := GF) γA Rw) ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P)) b -∗
          bootMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

/-- **The boot window's meta reads, as the restart's callees take them**: from `bootMetaAt` and the apply
thread's half at a window state `s`, the backend reads the pure view of `γ.m0` (so the persistent openers
`pureMeta_open_le`/`pureMeta_open_eq` supply `catchUpWithBackend.spec`'s, `bootstrapWALFromSnapshot.spec`'s and
the proposed `RecoverSnapshotBackend.spec`'s premise) for the reader slot with the apply thread's half (given
back by every `RUnlock`, at `s`). -/
theorem bootMetaAt_gate {Rw : TRow GF} (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) (s : ApplyState) (hs : bootWinSt γ s) :
    inv applyN (consInv γ Rw) ⊢ bootMetaAt γ γB P bl b -∗
      isMetaBackend b (⊤ \ ↑applyN) (pureMeta γ.m0) iprop(metaSlot γB P bl ∗ applyThread γ s)
        iprop(False ∗ applyThread γ s) := by
  iintro #Hinv Hm
  iunfold bootMetaAt at Hm
  icases Hm with ⟨-, #Hmb⟩
  ihave #HL := bootLend γ s hs $$ Hinv
  iapply isMetaBackend_gate $$ HL Hmb

end law

end EtcdGrove
end Perennial
