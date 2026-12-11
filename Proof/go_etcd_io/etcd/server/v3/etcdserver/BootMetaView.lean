/-
**The boot window's meta view, read at a pure view** (bootstrap restart, 2026-12-02): the reads of the stored
consistent index (and term) that a restart makes between `OpenBackend` and the apply loop (`bootstrapBackend`'s
`ci.ConsistentIndex()`, `recoverSnapshot`'s `RecoverSnapshotBackend` (`schema.ReadConsistentIndex`) and
`kvindex`, `bootstrapWALFromSnapshot`'s `catchUpWithBackend`) return exactly the keys the backend was opened
with, even after the background commits' hooks have written the meta keys. Lemmas over the apply protocol
(`InvApply.lean`: the window `bootWinSt`, the view `bootView`, its reads `read_boot_au`/`read_ci_boot_au`) and
the meta reads `bootMetaAt` (`InvServer.lean`), which `bootstrapBackend.metaSnap.law` (`BootBackendLaws.lean`)
concludes of every backend opened at the protocol's names. Lean-first.

**Why a view borrowed from the invariant does not do for the restart's callees.** No view borrowed from the
invariant has a persistent opener (the `□ (|={⊤,E}=> ∃ m, View m ∗ …)` premise of
`bootstrappedWAL.catchUpWithBackend.spec`, `bootstrapWALFromSnapshot.spec` and the proposed
`storage.RecoverSnapshotBackend.spec`): what it borrows holds only at some states. (Until 2026-12-02 the
protocol's view was `readView`, `γ.wr`'s whole `false`, which the first commit after the load destroyed; the
view is now `bootView`, which survives commits and a reset of `ci` to 0, `ci_reset_au`.)

**What is true of Go.** In the boot window the only writers of the two keys are the commits' hooks, which
store `ci`'s pair; `ci` is `0` (store nothing) or the loaded pair `γ.m0` (store it again: `metaAfterSave`
of the same pair is the pair). The invariant records only bounds of the stored index, not this history, so
the fact is a law (`bootstrapBackend.metaSnap.law`): what the real `ReadTx` reads of the hook's keys is not
in the backend's proved model (`CindexBackend.lean`'s header).

**The design.**
- **The gate moves into the token** (`isMetaBackend_gate`, generic): a backend read at a view `V'` that a
  resource `G` lends from a pure view `V` (`metaLend`) is read at `V` with `G` added to the reader's token.
  At the boot window (`bootMetaAt_gate`): `isMetaBackend b (⊤ \ ↑applyN) (pureMeta γ.m0) (metaSlot ∗
  applyThread γ s) ((token γ.pend ∗ metaSlot) ∗ applyThread γ s)`. The view is pure, so the persistent
  openers exist (`pureMeta_open_le`, `pureMeta_open_eq`); the apply thread's half rides in the token, which
  `RLock` takes and `RUnlock` gives back, at the same state `s`.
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

/-- The load (`ConsistentIndex`/`UnsafeConsistentIndex` at `0`) keeps the window. -/
theorem bootWinSt_loaded {γ : ApplyNames} {s : ApplyState} (h : bootWinSt γ s) :
    bootWinSt γ (stLoaded γ s) := by
  unfold stLoaded
  by_cases h0 : s.k = W64 0
  · rw [if_pos h0]; exact ⟨h.1, Or.inr rfl⟩
  · rw [if_neg h0]; exact h

/-! ## The views -/

section views
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The pure view of the meta keys `m0`**: a read returns `m0`. -/
abbrev pureMeta (m0 : MetaCI) (m : MetaCI) : IProp GF := iprop(⌜m = m0⌝)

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
theorem metaReadTx_gate (rt : GoInterfaceOk) (E : CoPset) (V V' : MetaCI → IProp GF) (RT G : IProp GF)
    {ViewR : Option (w64 × w64) → IProp GF} :
    metaLend E V V' G ⊢ metaReadTx rt E V' RT ViewR -∗ metaReadTx rt E V iprop(RT ∗ G) ViewR := by
  iintro #HL Htx
  iunfold metaReadTx at Htx
  icases Htx with #Htx
  iunfold metaReadTx
  iintro !> %Φ !> ⟨HRT, HG⟩ HΦ
  wp_apply Htx $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #Hsv, #HrR, #HRU⟩
  iapply HΦ
  iexists iprop(Tok ∗ G)
  isplitl [HTok HG]
  · iframe HTok HG
  isplitr
  · iapply metaReader_gate $$ HL Hrd
  isplitr
  · iintro !>
    iapply svRangeSpec_frame $$ Hsv
  isplitr
  · iintro !>
    iapply metaRangeSpecR_frame $$ HrR
  iintro !> %Φ' !> ⟨HTok, HG⟩ HΦ'
  wp_apply HRU $$ [$HTok] as HRT
  iapply HΦ'
  iframe HRT HG

/-- **`isMetaBackend` with the gate in the tokens** (generic): a backend whose `ReadTx` reads the lent view
`V'` reads the pure view `V` for the tokens with `G` added. -/
theorem isMetaBackend_gate (b : GoInterface) (E : CoPset) (V V' : MetaCI → IProp GF) (RT BL G : IProp GF)
    {ViewR : Option (w64 × w64) → IProp GF} :
    metaLend E V V' G ⊢ isMetaBackend b E V' RT BL ViewR -∗ isMetaBackend b E V iprop(RT ∗ G) iprop(BL ∗ G) ViewR := by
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

/-- (4(b) G2) **`ReadConsistentIndex` over the pure view at a pair with a non-zero index returns that pair**
(`readCIAU` reads `m0` twice; the zero-index branch is refuted by `h0`): the catch-up kit's `CIf m := ⌜m = m0⌝`. -/
theorem pureMeta_readCIAU_eq (m0 : MetaCI) (h0 : m0.1 ≠ W64 0) (E : CoPset) :
    ⊢ readCIAU (GF := GF) E (pureMeta m0) (fun m => iprop(□ ⌜m = m0⌝)) := by
  unfold readCIAU readAU
  iapply fupd_mask_intro (show E ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)
  iintro Hcl
  iexists m0
  isplitr
  · ipureintro; rfl
  iintro -
  imod Hcl with -
  imodintro
  simp only [h0, ↓reduceIte]
  iapply fupd_mask_intro (show E ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)
  iintro Hcl
  iexists m0
  isplitr
  · ipureintro; rfl
  iintro -
  imod Hcl with -
  imodintro
  imodintro
  ipureintro
  rfl

/-- **The pure view's opener, as `schema.Validate.spec` takes it** (`metaViewOpen`). -/
theorem pureMeta_viewOpen (m0 : MetaCI) (E : CoPset) :
    ⊢ metaViewOpen (GF := GF) E (pureMeta m0) := by
  unfold metaViewOpen
  iintro !>
  iapply fupd_mask_intro (show E ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)
  iintro Hcl
  iexists m0
  isplitr
  · ipureintro; rfl
  iintro -
  imod Hcl with -
  imodintro
  itrivial

/- The protocol's image row: the reads below are generic over it. -/
variable {Rw : TRow GF}

/-- **The apply thread's half at a window state lends the boot view from the pure view of `γ.m0`.** -/
theorem bootLend (γ : ApplyNames) (s : ApplyState) (hs : bootWinSt γ s) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢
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
  iapply read_boot_au (Lk := Lk) γ s hs (fun m => iprop(applyThread γ s ∗ Ψ m)) $$ Hinv Hst
  iintro Hst
  try dsimp only
  iframe Hst HΨ

end views

/-! ## The gate at the boot window -/

section gate
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The boot window's meta reads, as the restart's callees take them**: from `bootMetaAt` (what
`bootstrapBackend.metaSnap.law` gives of the opened backend) and the apply thread's half at a window state
`s`, the backend reads the pure view of `γ.m0` (so the persistent openers `pureMeta_open_le`/`pureMeta_open_eq`
supply `catchUpWithBackend.spec`'s, `bootstrapWALFromSnapshot.spec`'s and the proposed
`RecoverSnapshotBackend.spec`'s premise) for the reader slot with the apply thread's half (given back by
every `RUnlock`, at `s`); the unlocked reads, for the batch lock's token and a slot with it. -/
theorem bootMetaAt_gate {Rw : TRow GF} (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) (s : ApplyState) (hs : bootWinSt γ s) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ bootMetaAt γ γB P bl b -∗
      isMetaBackend b (⊤ \ ↑applyN) (pureMeta γ.m0) iprop(metaSlot γB P bl ∗ applyThread γ s)
        iprop(iprop(token γ.pend ∗ metaSlot γB P bl) ∗ applyThread γ s) := by
  iintro #Hinv Hm
  iunfold bootMetaAt at Hm
  icases Hm with ⟨-, #Hmb⟩
  ihave #HL := bootLend (Lk := Lk) γ s hs $$ Hinv
  iapply isMetaBackend_gate $$ HL Hmb

end gate

end EtcdGrove
end Perennial
