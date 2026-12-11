/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the restart's entry into the born member invariant** (I-B, I-S; design
§2-§3). On a restart (`bootstrap.go:73-76`: `wal.Exist` true and `wal.Unsaved` false) the member starts from the
facade's disk at `.image`. That disk is the data directory at rest with `DataOk`, and the WAL at rest with its newest
valid snapshot `j = walSnapIdx w` available (`recover_image.law`'s premises). The member invariant is allocated
there, in its born arm (K2-boot's arm R; amendments sent to the lead: receipts' authority, `raftHanded`), with the
receipt of `j` for the WAL's live representation.

Raft's durable state is not in the member invariant. It travels in the facade's `proto` to the code, and `Open`'s
return hands it with the WAL to the live representation (`walLiveInv`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.RsComp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Skel

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs Perennial.EtcdGrove.Robust

section entry
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable (K : RsK1) [hK : Pos.Countable K.Dat]

/-- The receipts' initial set at a restart: the WAL's newest valid snapshot alone. -/
theorem mok_entry (d : K.Dat) (j : Nat) (hok : K.DataOk d) (hav : K.SnapAvail d j) :
    K.MOk d (GMap.insert j () (∅ : GMap Nat Unit)) := by
  refine ⟨hok, fun k hk => ?_⟩
  have : (GMap.insert j () (∅ : GMap Nat Unit)).lookup k = if j = k then some () else none := rfl
  rw [this] at hk
  by_cases e : j = k
  · subst e; exact hav
  · simp [e] at hk

/-- **The restart's entry** (I-B, I-S). The member's half of the data directory at `d`, with `DataOk d` and the
WAL's newest valid snapshot `j` available, allocates the born member invariant, its crash token, and the receipt of
`j`. -/
theorem memberInvB_alloc_restart (γd : GName) (d : K.Dat) (j : Nat) (E : CoPset)
    (hok : K.DataOk d) (hav : K.SnapAvail d j) :
    ⊢ dataAbs K γd (1 : Qp).half d ={E}=∗
      ∃ γa γt, memberInvB (L := L) K γd γa γt ∗ token (GF := GF) γt ∗ snapAvailR γa j := by
  iintro Hd
  imod ghost_map_alloc_strong_empty (GF := GF) (K := Nat) (V := Unit) (fun _ => True) PredInfinite.true
    with ⟨%γa, -, HA⟩
  imod ghost_map_insert_persist (GF := GF) (γ := γa) (m := (∅ : GMap Nat Unit)) j () rfl $$ HA with ⟨HA, #Hj⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  imod inv_alloc memberBN E (iprop(memberBodyB K γd γa ∨ crashed ∗ token (GF := GF) γt)) $$ [Hd HA] with #Hinv
  · inext; ileft; iunfold memberBodyB
    iexists d, (GMap.insert j () (∅ : GMap Nat Unit))
    iframe Hd HA
    ipureintro; exact mok_entry K d j hok hav
  imodintro
  iexists γa, γt
  iframe Ht
  isplitr
  · iunfold memberInvB; iexact Hinv
  · iunfold snapAvailR; iexact Hj

end entry

end Skel
end EtcdGrove
end Perennial
