/-
**A reader of an idle unclaimed tracked bucket sees the writer's contents** (prove-ps2-v3alarm,
2026-11-24; the read model's version of `rbOwnIn`'s promise, which its docstring calls option (a)): a
held shared read transaction at the readers' state `rv`, the client's idle part of one tracked bucket
`n` of the table at contents `r` (`rbOwnIn γ (· = n) r`) and the bucket's claim token
(`rbClaimToks γ P (· = n)`): the readers see `bktOf r n` there. The claim invariant's unclaimed branch
links the readers' element to the writer's while the bucket's flag is clear (`rbClaimU`), the idle part's
quarter of the bucket's element says the flag is clear and the contents are `r`'s, and the token refutes
the claimed branch. Nothing changes: every resource is handed back. For `v3alarm.AlarmStore.restore`'s
read of the alarm bucket (`schema.alarmBackend.GetAllAlarms`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClaimedLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
import all Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section idle
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The idle-read law**: a reader holding the shared read transaction at `rv`, with the idle part of
a tracked bucket `n` of the table at `r` and its claim token, sees `bktOf r n` in `n`
(`rvBkt P rv n`); everything is handed back. -/
theorem rtHeldFN_rbOwnIn_idle (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p : Qp)
    (n : GoString) (r : GMap GoString BktData) (hBT : ∃ i, P.BT.lookup n = some i)
    (hRB : P.RB n = true) (E : CoPset) (hE : ↑rbClaimN ⊆ E) :
    iprop(rtHeldFN (GF := GF) γ P b rtx nm rv p ∗ rbOwnIn γ (fun k => k = n) r ∗
      rbClaimToks γ P (fun k => k = n)) ⊢
      |={E}=> iprop(rtHeldFN γ P b rtx nm rv p ∗ rbOwnIn γ (fun k => k = n) r ∗
        rbClaimToks γ P (fun k => k = n) ∗ ⌜rvBkt P rv n = bktOf r n⌝) := by
  iintro ⟨Hh, Hc, Htk⟩
  unfold rbClaimToks
  icases Htk with ⟨#Hinv, Ht⟩
  iinv Hinv with >Hb Hclose
  iunfold rbClaimInv at Hb
  icases Hb with ⟨%Mc, %Cl, Hac, %Hbt, Hm⟩
  have hd : γ.rbD.lookup n ≠ none := by obtain ⟨i, hi⟩ := hBT; exact Hbt n i hi hRB
  unfold rbOwnIn
  ihave Hc := (rbPartF_one γ n r _ hd).1 $$ Hc
  ihave Ht := (mapIf_one γ.rbD (fun k => k = n) n (fun _ => Iff.rfl) hd (fun k =>
    ghostMapElem (GF := GF) γ.rbc k (DFrac.own (1 : Qp).half) (none : Option (Option BktData × Bool)))).2
    $$ Ht
  icases mapAcc γ.rbD (fun k => rbClaimOne (GF := GF) γ k (Cl k))
    (fun k => rbClaimOne (GF := GF) γ k (Cl k)) n hd (fun _ _ => .rfl) $$ Hm with ⟨Hn, Hm⟩
  cases hcl : Cl n
  · ihave Hn := (rbClaimOne_U γ n false rfl).1 $$ Hn
    iunfold rbClaimU at Hn
    icases Hn with ⟨%c, %f, %v, Hk, Hr, Hcn, %HL⟩
    ihave %Hke := ghostMapElem_agree n γ.rbk _ _ _ _ $$ Hk Hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj Hke
    have hv : v = bktOf r n := HL rfl
    -- the bucket's readers' quarter as a claimed bucket's share, for the readers' law
    ihave Hrd : rbRd γ n (1 : Qp).half v $$ [Hr]
    · unfold rbRd
      isplitr
      · ipureintro; exact hd
      iexact Hr
    icases rtHeldFN_rbRd γ P b rtx rv p n (1 : Qp).half v $$ [$Hh $Hrd] with ⟨Hh, Hrd, %Hrv⟩
    unfold rbRd
    icases Hrd with ⟨-, Hr⟩
    imod Hclose $$ [Hac Hm Hk Hr Hcn] with -
    · inext
      iunfold rbClaimInv
      iexists Mc, Cl
      iframe Hac
      isplitr
      · ipureintro; exact Hbt
      iapply Hm
      iapply (rbClaimOne_U γ n false rfl).2
      iunfold rbClaimU
      iexists r.lookup n, false, v
      iframe Hk Hr Hcn
      ipureintro; intro _; exact hv
    imodintro
    iframe Hh
    isplitl [Hc]
    · iapply (rbPartF_one γ n r (fun _ => false) hd).2 $$ Hc
    isplitl [Ht]
    · iframe Hinv
      iapply (mapIf_one γ.rbD (fun k => k = n) n (fun _ => Iff.rfl) hd (fun k =>
        ghostMapElem (GF := GF) γ.rbc k (DFrac.own (1 : Qp).half)
          (none : Option (Option BktData × Bool)))).1 $$ Ht
    ipureintro; rw [Hrv, hv]
  · ihave Hn := (rbClaimOne_C γ n true rfl).1 $$ Hn
    iunfold rbClaimC at Hn
    icases Hn with ⟨%c, %w, -, Hcn, -⟩
    ihave %Hv := ghostMapElem_agree n γ.rbc _ _ _ _ $$ Hcn Ht
    cases Hv

/-- The same of `rtHeldN` (`rtHeldFN` at `readTx`'s own share). -/
theorem rtHeldN_rbOwnIn_idle (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView)
    (n : GoString) (r : GMap GoString BktData) (hBT : ∃ i, P.BT.lookup n = some i)
    (hRB : P.RB n = true) (E : CoPset) (hE : ↑rbClaimN ⊆ E) :
    iprop(rtHeldN (GF := GF) γ P b rtx nm rv ∗ rbOwnIn γ (fun k => k = n) r ∗
      rbClaimToks γ P (fun k => k = n)) ⊢
      |={E}=> iprop(rtHeldN γ P b rtx nm rv ∗ rbOwnIn γ (fun k => k = n) r ∗
        rbClaimToks γ P (fun k => k = n) ∗ ⌜rvBkt P rv n = bktOf r n⌝) := by
  rw [rtHeldN_eq]
  exact rtHeldFN_rbOwnIn_idle γ P b rtx rv _ n r hBT hRB E hE

/-! ### Buckets never claimed (mrm-noax, 2026-12-05, coordinator-E #50 7433436655, option (B)) -/

/-- The namespace of the no-claim invariant (`rbNoClaim`), apart from the claim invariant's. -/
abbrev rbNoClaimN : Namespace := bN.@"rbnoclaim"

open Classical in
/-- **The tracked buckets of `S` are never claimed** (persistent): their claim tokens, put for good in an
invariant of their own (`rbClaimToks_noClaim`), with the claim invariant. A claim (`rbOwnIn_claim`) consumes a
bucket's token, and no one can take a token out of this invariant for good, so **no bucket of `S` can be claimed
after it is made**. A reader holding an idle part of one of them sees its contents (`rtHeldN_rbOwnIn_idleNC`), as
with the token itself, without handing anything over. No Go code needs a claim on these buckets: a claim is a ghost
device of the read model (the auth store's realization claims the auth buckets so that its readers see its writes
without the batch lock); every write to a tracked bucket goes through the batch transaction (`UnsafePut`,
`UnsafeDelete` under the batch lock, with the idle part `rbOwnIn`/`rbPart`), which `rbNoClaim` does not touch.
Made of the membership buckets by their holders (the boot, `NewServer`, `applySnapshot` after `Recover`), for
`MustReadMembersFromBackend`'s read. Sealed (`@[no_expose]`): clients use its laws (`rbNoClaim_persistent`,
`rbClaimToks_noClaim`, `rtHeldN_rbOwnIn_idleNC`). -/
@[no_expose] def rbNoClaim (γ : BNames) (P : BParams) (S : GoString → Prop) : IProp GF :=
  iprop(inv rbClaimN (rbClaimInv γ P) ∗
    inv rbNoClaimN ([∗map] n ↦ _u ∈ γ.rbD, (if S n then ghostMapElem γ.rbc n (DFrac.own (1 : Qp).half)
      (none : Option (Option BktData × Bool)) else iprop(True))))

instance rbNoClaim_persistent (γ : BNames) (P : BParams) (S : GoString → Prop) :
    Persistent (rbNoClaim (GF := GF) γ P S) := by
  unfold rbNoClaim; infer_instance

/-- **The claim tokens of `S`, given up for good**, make `rbNoClaim γ P S`. -/
theorem rbClaimToks_noClaim (γ : BNames) (P : BParams) (S : GoString → Prop) (E : CoPset) :
    rbClaimToks (GF := GF) γ P S ⊢ |={E}=> rbNoClaim γ P S := by
  unfold rbClaimToks rbNoClaim
  iintro ⟨#Hinv, Ht⟩
  imod inv_alloc rbNoClaimN E _ $$ [Ht] with #Hn
  · inext
    iexact Ht
  imodintro
  iframe Hinv Hn

/-- **The idle-read law over `rbNoClaim`**: a reader holding the shared read transaction at `rv`, with the idle
part of a tracked bucket `n` of the table at `r`, `n` among the never-claimed buckets `S`, sees `bktOf r n` in `n`;
the part is handed back. -/
theorem rtHeldN_rbOwnIn_idleNC (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (S : GoString → Prop)
    (n : GoString) (r : GMap GoString BktData) (hS : S n) (hBT : ∃ i, P.BT.lookup n = some i)
    (hRB : P.RB n = true) :
    iprop(rtHeldN (GF := GF) γ P b rtx nm rv ∗ rbOwnIn γ (fun k => k = n) r ∗ rbNoClaim γ P S) ⊢
      |={⊤}=> iprop(rtHeldN γ P b rtx nm rv ∗ rbOwnIn γ (fun k => k = n) r ∗ ⌜rvBkt P rv n = bktOf r n⌝) := by
  have hset : ∀ k, S k ↔ (k = n ∨ (S k ∧ k ≠ n)) := by
    intro k; by_cases hk : k = n
    · subst hk; exact ⟨fun _ => Or.inl rfl, fun _ => hS⟩
    · exact ⟨fun h => Or.inr ⟨h, hk⟩, fun h => h.elim (fun e => absurd e hk) And.left⟩
  have hd : ∀ k, k = n → (S k ∧ k ≠ n) → False := fun k h1 h2 => h2.2 h1
  iintro ⟨Hh, Hc, #Hnc⟩
  unfold rbNoClaim
  icases Hnc with ⟨#Hinv, #Hni⟩
  iinv Hni with >Ht Hclose
  ihave Htk : rbClaimToks γ P S $$ [Ht]
  · unfold rbClaimToks
    iframe Ht
    iexact Hinv
  ihave Htk := (rbClaimToks_set γ P S _ hset).1 $$ Htk
  icases (rbClaimToks_split γ P (fun k => k = n) (fun k => S k ∧ k ≠ n) hd).1 $$ Htk with ⟨Htn, Hto⟩
  imod (rtHeldN_rbOwnIn_idle γ P b rtx rv n r hBT hRB (⊤ \ ↑rbNoClaimN)
      (mask_ndot_ne' bN "rbclaim" "rbnoclaim" (by decide))) $$ [$Hh $Hc $Htn] with ⟨Hh, Hc, Htn, %Hrv⟩
  ihave Htk := (rbClaimToks_split γ P (fun k => k = n) (fun k => S k ∧ k ≠ n) hd).2 $$ [$Htn $Hto]
  ihave Htk := (rbClaimToks_set γ P S _ hset).2 $$ Htk
  unfold rbClaimToks
  icases Htk with ⟨-, Ht⟩
  imod Hclose $$ [Ht] with -
  · inext
    iexact Ht
  imodintro
  iframe Hh Hc
  ipureintro; exact Hrv

/-! ### At the interval's names, whatever they are (#92 landing 1: what a client holds) -/

theorem rtHeldF_rbOwnIn_idle (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (p : Qp)
    (n : GoString) (r : GMap GoString BktData) (hBT : ∃ i, P.BT.lookup n = some i)
    (hRB : P.RB n = true) (E : CoPset) (hE : ↑rbClaimN ⊆ E) :
    iprop(rtHeldF (GF := GF) γ P b rtx rv p ∗ rbOwnIn γ (fun k => k = n) r ∗
      rbClaimToks γ P (fun k => k = n)) ⊢
      |={E}=> iprop(rtHeldF γ P b rtx rv p ∗ rbOwnIn γ (fun k => k = n) r ∗
        rbClaimToks γ P (fun k => k = n) ∗ ⌜rvBkt P rv n = bktOf r n⌝) := by
  unfold rtHeldF
  iintro ⟨⟨%nm, H⟩, Ho, Ht⟩
  imod (rtHeldFN_rbOwnIn_idle γ P b rtx rv p n r hBT hRB E hE (nm := nm)) $$ [$H $Ho $Ht] with ⟨H, Ho, Ht, Hp⟩
  imodintro
  iframe Ho Ht Hp
  iexists nm
  iexact H

theorem rtHeld_rbOwnIn_idle (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView)
    (n : GoString) (r : GMap GoString BktData) (hBT : ∃ i, P.BT.lookup n = some i)
    (hRB : P.RB n = true) (E : CoPset) (hE : ↑rbClaimN ⊆ E) :
    iprop(rtHeld (GF := GF) γ P b rtx rv ∗ rbOwnIn γ (fun k => k = n) r ∗
      rbClaimToks γ P (fun k => k = n)) ⊢
      |={E}=> iprop(rtHeld γ P b rtx rv ∗ rbOwnIn γ (fun k => k = n) r ∗
        rbClaimToks γ P (fun k => k = n) ∗ ⌜rvBkt P rv n = bktOf r n⌝) := by
  rw [rtHeld_eq]
  exact rtHeldF_rbOwnIn_idle γ P b rtx rv _ n r hBT hRB E hE

theorem rtHeld_rbOwnIn_idleNC (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (S : GoString → Prop)
    (n : GoString) (r : GMap GoString BktData) (hS : S n) (hBT : ∃ i, P.BT.lookup n = some i)
    (hRB : P.RB n = true) :
    iprop(rtHeld (GF := GF) γ P b rtx rv ∗ rbOwnIn γ (fun k => k = n) r ∗ rbNoClaim γ P S) ⊢
      |={⊤}=> iprop(rtHeld γ P b rtx rv ∗ rbOwnIn γ (fun k => k = n) r ∗ ⌜rvBkt P rv n = bktOf r n⌝) := by
  unfold rtHeld
  iintro ⟨⟨%nm, H⟩, Ho, Hn⟩
  imod (rtHeldN_rbOwnIn_idleNC γ P b rtx rv S n r hS hBT hRB (nm := nm)) $$ [$H $Ho $Hn] with ⟨H, Ho, Hp⟩
  imodintro
  iframe Ho Hp
  iexists nm
  iexact H

end idle

end backend
end EtcdGrove
end Perennial
