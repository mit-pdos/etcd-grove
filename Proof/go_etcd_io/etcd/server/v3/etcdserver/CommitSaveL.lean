/- Lean-first (no Rocq counterpart).

**I-L finding 3, option A: a commit that reads the apply protocol's link at its commit point** (lead 1's finding 3;
lead 3, 2026-12-12). `commit_save_auR` (`InvApply.lean`) runs its continuation after the invariant closes, with the
image row and `commitOk` only: the link (`consLk γ Lk s`, the counter's half in I-L's `ilLk`) is not seen, so the
batch lock's commit cannot put its stored index's prefix against the lock side's `srvPr` (`il_commit` needs both
halves). `commit_save_auL` is `commit_save_auR` with one more argument, a wand on the link at the state the commit
persists (`commitLkW`: nothing in flight, `commitOk s m`), applied before the invariant closes in the current and
frozen cases, whose result `R m` the continuation gets; in the retired case (an old backend's `Close`) the wand comes
back unapplied. `il_commitW` builds the wand at I-L's link from the lock side's `srvPr` (`il_commit` in the link's
live part; the counter at `0` in its boot part).

A side module (defs tier, imported by nothing): `InvApply.lean` is imported by 3281 modules; once approved
(ledger, I-L finding 3) the variant moves beside `commit_save_auR`. Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILAgree

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {Rw : TRow GF}

/-- (I-L) **What a commit gives the apply protocol's link at its commit point** (one-shot): at the state `s` the
commit persists (nothing in flight, `commitOk s m` of the stored index `m`, which is not below the backend's opened
one), the link is kept and `R m` is produced. -/
def commitLkW (γ : ApplyNames) (Lk : TLink GF) (R : w64 → IProp GF) : IProp GF :=
  iprop(∀ (s : ApplyState) (m : w64), ⌜s.pending = false⌝ -∗ ⌜commitOk s m⌝ -∗
    ⌜uint.Z γ.ph.m0.1 ≤ uint.Z m⌝ -∗ consLk γ Lk s ==∗
    consLk γ Lk s ∗ R m)

/-- **`commit_save_auR` reading the link before the invariant closes** (I-L finding 3, option A; see the module
docstring). -/
theorem commit_save_auL (γ : ApplyNames) (mm : MetaCI) (Ψ : w64 → IProp GF) (Lk : TLink GF)
    (R : w64 → IProp GF) :
    inv applyN (consInv γ Rw Lk) ⊢ ghostVar γ.mt (1 : Qp).half mm.1 -∗ token γ.pend -∗ applyRegd γ -∗
      commitLkW γ Lk R -∗
      (∀ (k : w64) (s : ApplyState),
        ⌜k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k⌝ -∗
        ⌜commitOk s (if k = W64 0 then mm.1 else k)⌝ -∗
        ghostVar γ.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗ token γ.pend -∗
        (□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) -∗
        (⌜k = W64 0⌝ ∨ wrDone γ) -∗
        (R (if k = W64 0 then mm.1 else k) ∨ commitLkW γ Lk R) -∗ Ψ k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  iintro #Hinv Hml Htok #Hreg HW HΨ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hci, Hi, Hr, #Hir, HL⟩
  by_cases hπ : π = γ.ph
  rotate_left
  · -- retired (S7f): the mirror's other half is the registry's entry of `γ.ph`
    iunfold consRest at Hr
    icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
    iunfold applyRegd at Hreg
    icases Hreg with ⟨%i, #Hidx⟩
    icases reg_lookup γ.reg (l ++ [π]) i γ.ph $$ [$Ha $Hidx] with ⟨%Hli, Ha, -⟩
    have hmem : γ.ph ∈ l := by
      have h1 := List.mem_of_getElem? Hli
      rw [List.mem_append, List.mem_singleton] at h1
      exact h1.resolve_right (fun h => hπ h.symm)
    iunfold retiredInv at Hret
    icases (BigSepL.bigSepL_mem_acc hmem) $$ Hret with ⟨⟨%mr, Hmr, %Hmr2, #Hwd⟩, Hret⟩
    obtain ⟨Hmr, Hm0r⟩ := Hmr2
    icombine Hml Hmr gives %Heq
    obtain ⟨_, hmr⟩ := Heq
    subst hmr
    icases consCore_ci (γ.withPh π) s mi w $$ Hi with ⟨Hk, Hi⟩
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists s.k
    iframe Hk
    iintro Hk
    imod Hmask with -
    imod ghostVar_update_halves (if s.k = W64 0 then mm.1 else s.k) $$ Hml Hmr with ⟨Hml, Hmr⟩
    ihave Hi := Hi $$ Hk
    have hbound : uint.Z (if s.k = W64 0 then mm.1 else s.k) ≤
        uint.Z (ciEff (γ.withPh π) s.k) := by
      by_cases hk : s.k = W64 0
      · rw [if_pos hk]; exact Hmr
      · rw [if_neg hk]; unfold ciEff; rw [if_neg hk]; exact Int.le_refl _
    imod Hclose $$ [HL Hci Hi Ha Hret Hmr Hfut Hbr] with -
    · inext
      iunfold consInv
      iexists π, l, s, mi, w
      iframe Hci Hi Hir HL
      iunfold consRest
      iframe Ha Hfut Hbr
      iunfold retiredInv
      iapply Hret
      iexists (if s.k = W64 0 then mm.1 else s.k)
      iframe Hmr Hwd
      ipureintro
      refine ⟨hbound, ?_⟩
      by_cases hk : s.k = W64 0
      · rw [if_pos hk]; exact Hm0r
      · rw [if_neg hk]; unfold ciEff at Hmr; rw [if_neg hk] at Hmr; omega
    imodintro
    have hmono : s.k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z s.k := fun hk => by
      unfold ciEff at Hmr; rw [if_neg hk] at Hmr; exact Hmr
    have hsave : commitOk ⟨W64 0, (if s.k = W64 0 then mm.1 else s.k),
        (if s.k = W64 0 then mm.1 else s.k), false⟩ (if s.k = W64 0 then mm.1 else s.k) :=
      ⟨Int.le_refl _, Int.le_refl _⟩
    ihave #Hrow : iprop(□ Rw.IR (if s.k = W64 0 then mm.1 else s.k) (if s.k = W64 0 then mm.1 else s.k) ∨
        ⌜W64 0 = W64 0 ∧ (if s.k = W64 0 then mm.1 else s.k) = (if s.k = W64 0 then mm.1 else s.k)⌝) $$ []
    · iright; ipureintro; exact ⟨rfl, rfl⟩
    iapply HΨ $$ %s.k %_ %hmono %hsave Hml Htok Hrow [] [HW]
    · iright
      iunfold wrDone
      iexact Hwd
    iright; iexact HW
  subst hπ
  icases consParts_ph γ l s mi w $$ [$Hi $Hr] with ⟨Hi, Hr⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · -- frozen (the stored-index window): `ci` is the stored index, which the commit stores again
    iunfold consFrozen at Hfz
    icases Hfz with ⟨Hk, Hs, Hsq, Hm, Hw, %Hf⟩
    obtain ⟨hmi, hw1, hw2, hps, Hok⟩ := Hf
    icombine Hml Hm gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    ihave Hwd : (⌜s.k = W64 0⌝ ∨ wrDone γ) ∗ wrOwn γ w $$ [Hw]
    · cases w
      · iframe Hw; ileft; ipureintro; exact hw2 rfl
      · rw [wrOwn_true]
        icases Hw with #Hw
        iframe Hw
    icases Hwd with ⟨#Hwd, Hw⟩
    have hif : (if s.k = W64 0 then mm.1 else s.k) = ciEff γ s.k := by
      by_cases hk : s.k = W64 0
      · rw [if_pos hk, hmm, hmi]
      · rw [if_neg hk]; unfold ciEff; rw [if_neg hk]
    have hsave : commitOk s (if s.k = W64 0 then mm.1 else s.k) := by
      rw [hif]; exact Hok
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists s.k
    iframe Hk
    iintro Hk
    imod Hmask with -
    iunfold commitLkW at HW
    have hge : uint.Z γ.ph.m0.1 ≤ uint.Z (if s.k = W64 0 then mm.1 else s.k) := by
      rw [hif, ← hmi]; exact hw1
    imod HW $$ %s %(if s.k = W64 0 then mm.1 else s.k) %hps %hsave %hge HL with ⟨HL, HR⟩
    imod Hclose $$ [HL Hci Hr Hk Hs Hsq Hm Hw] with -
    · inext
      iapply consInv_close (Lk := Lk) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
      iunfold curOwn
      iframe Hci Hr Hir HL
      iright
      iunfold consFrozen
      iframe Hk Hm Hw
      isplitl [Hs]
      · iexact Hs
      isplitl [Hsq]
      · iexact Hsq
      ipureintro
      exact ⟨hmi, hw1, hw2, hps, Hok⟩
    imodintro
    have hmono : s.k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z s.k := fun hk => by
      rw [hmm, hmi]; unfold ciEff; rw [if_neg hk]; exact Int.le_refl _
    ihave Hml : ghostVar γ.mt (1 : Qp).half (if s.k = W64 0 then mm.1 else s.k) $$ [Hml]
    · rw [hif, ← hmi, ← hmm]
      iexact Hml
    ihave #Hrow : iprop(□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) $$ []
    · ileft; iexact Hir
    iapply HΨ $$ %s.k %s %hmono %hsave Hml Htok Hrow [] [HR]
    · iexact Hwd
    ileft; iexact HR
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hml Hm gives %Heq
  obtain ⟨_, hmi⟩ := Heq
  subst hmi
  -- the commit holds `pend`, so no entry's writes are in flight
  iunfold flightInv at Hrel
  cases hps : s.pending
  case true =>
    icases Hrel with ⟨Htok', -⟩
    iexfalso
    iapply token_exclusive $$ Htok Htok'
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves (if s.k = W64 0 then mm.1 else s.k) $$ Hml Hm with ⟨Hml, Hm⟩
  imod wrOwn_or γ w (decide (s.k ≠ W64 0)) $$ Hw with ⟨Hw, #Hwd⟩
  have hsave : commitOk s (if s.k = W64 0 then mm.1 else s.k) := by
    unfold commitOk
    unfold stOk ciEff at Hok
    by_cases hk : s.k = W64 0
    · have := Hk0 hk; simp only [hk, ↓reduceIte] at Hok ⊢; rw [this]; exact Hok
    · simp only [hk, ↓reduceIte] at Hok ⊢; exact Hok
  have hge : uint.Z γ.ph.m0.1 ≤ uint.Z (if s.k = W64 0 then mm.1 else s.k) := by
    by_cases hk : s.k = W64 0
    · rw [ite_eq_left hk]; exact Hw0
    · rw [ite_eq_right (fun h => absurd h hk)]; have := Hmk hk; have h0 : uint.Z γ.ph.m0.1 ≤ uint.Z mm.1 := Hw0
      omega
  iunfold commitLkW at HW
  imod HW $$ %s %(if s.k = W64 0 then mm.1 else s.k) %hps %hsave %hge HL with ⟨HL, HR⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s (if s.k = W64 0 then mm.1 else s.k) (w || decide (s.k ≠ W64 0))
      (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iunfold curOwn
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    rw [hps]
    ipureintro
    refine ⟨fun hk => ?_, fun hk => ?_, ?_, Hok⟩
    · rw [ite_eq_right (fun h => absurd h hk)]; exact Int.le_refl _
    · rw [ite_eq_left hk]; exact Hk0 hk
    · by_cases hk : s.k = W64 0
      · rw [ite_eq_left hk]; exact Hw0
      · rw [ite_eq_right (fun h => absurd h hk)]; have := Hmk hk; omega
  imodintro
  ihave #Hrow : iprop(□ Rw.IR s.eff s.p ∨ ⌜s.k = W64 0 ∧ s.eff = s.p⌝) $$ []
  · ileft; iexact Hir
  iapply HΨ $$ %s.k %s %Hmk %hsave Hml Htok Hrow [] [HR]
  · icases Hwd with (%hd | #Hd)
    · ileft; ipureintro; simpa using hd
    · iright; iexact Hd
  ileft; iexact HR

/-- (I-L) **I-L's certificate at a commit storing `m`**: the lock side's `srvPr` back, and either the committed prefix
`B` ending at `m` with the view as its `restImg`, from the link's live part (`il_commit`), or, in the link's boot part
(the counter at the backend's opened stored index `n0`), the view as `restImg` of the committed prefix of length `n0`,
stored at `n0` (`uint.nat m = n0`: the boot part pins `p` to the opened index, `consLk`). -/
def ilCommitR (γr : ReadNames) (k0 : Nat) (γls : GName) (n0 : Nat) (v : GMap GoString backend.BktData) (m : w64) :
    IProp GF :=
  iprop(srvPr γr k0 γls v ∗
    ((∃ B : List EntryModel, srvRLogLb γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝) ∨
      (∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜A.length = n0 ∧ uint.nat m = n0 ∧ restImg γr k0 A v⌝)))

/-- (I-L, step 5) **I-L's certificate of a view `v` stored at `m`**, persistent: `ilCommitR` without the lock side's
`srvPr`. The live part's committed prefix ending at `m` with `v` its `restImg`, or the boot part's prefix of length
`n0`, stored at `n0`, with `v` its `restImg`. The server's hook certificate (`backend.hooksSpec`'s `Hk`) is this at the view and
stored index of the data the hook leaves. -/
def ilCert (γr : ReadNames) (k0 : Nat) (n0 : Nat) (v : GMap GoString backend.BktData) (m : w64) : IProp GF :=
  iprop((∃ B : List EntryModel, srvRLogLb γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝) ∨
      (∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜A.length = n0 ∧ uint.nat m = n0 ∧ restImg γr k0 A v⌝))

instance ilCert_persistent (γr : ReadNames) (k0 n0 : Nat) (v : GMap GoString backend.BktData) (m : w64) :
    Persistent (ilCert (GF := GF) γr k0 n0 v m) := by
  unfold ilCert; infer_instance

/-- (I-L) **`ilCommitR` splits** into the lock side's `srvPr` and the persistent certificate `ilCert`. -/
theorem ilCommitR_split (γr : ReadNames) (k0 : Nat) (γls : GName) (n0 : Nat) (v : GMap GoString backend.BktData)
    (m : w64) :
    ilCommitR (GF := GF) γr k0 γls n0 v m ⊢ srvPr γr k0 γls v ∗ □ ilCert γr k0 n0 v m := by
  iunfold ilCommitR
  iintro ⟨Hpr, #Hc⟩
  iframe Hpr
  iunfold ilCert
  imodintro
  iexact Hc

/-- **The wand at I-L's link** (`ilTLink`), from the lock side's `srvPr` at the current backend's counter and the view
`v` the commit persists, and the server's raft-log invariant (persistent). -/
theorem il_commitW (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb : GName) (v : GMap GoString backend.BktData) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvPr γr k0 γ.ph.ls v ⊢
      commitLkW γ (ilTLink γr k0 γb) (ilCommitR γr k0 γ.ph.ls (uint.nat γ.ph.m0.1) v) := by
  iintro ⟨#Hinv, Hpr⟩
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  iunfold consLk at HL
  icases HL with (⟨HB, Hls, %Hp⟩ | ⟨#Hbe, Hl⟩)
  · -- the boot part: the counter's half at the opened stored index, so `srvPr`'s prefix is that long
    iunfold lsOwn at Hls
    iunfold srvPr at Hpr
    icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
    icases monoNatAuthOwn_agree γ.ph.ls _ _ _ _ $$ Hls HnA with %hag
    imodintro
    isplitl [HB Hls]
    · iunfold consLk; ileft; iframe HB; iunfold lsOwn; iframe Hls; ipureintro; exact Hp
    iunfold ilCommitR
    isplitl [HnA]
    · iunfold srvPr
      iexists A
      iframe HA HnA
      ipureintro; exact hrA
    have hm : m = γ.ph.m0.1 := by
      unfold commitOk at hok; rw [Hp] at hok; exact uint_Z_inj.mp (by omega)
    iright; iexists A; iframe HA; ipureintro; exact ⟨hag.2.symm, by rw [hm], hrA⟩
  · -- the live part: `il_commit`
    rw [ilTLink_IL]
    icases il_commit γr k0 γ.ph.ls s m hpd hok v $$ [$Hinv $Hpr $Hl] with ⟨Hpr, Hl, Hc⟩
    imodintro
    isplitl [Hl]
    · iunfold consLk; iright; iframe Hbe; rw [ilTLink_IL]; iexact Hl
    iunfold ilCommitR
    iframe Hpr
    ileft; iexact Hc

end defs

end EtcdGrove
end Perennial
