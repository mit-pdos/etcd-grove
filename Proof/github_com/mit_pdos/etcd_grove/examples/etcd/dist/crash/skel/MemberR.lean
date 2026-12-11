/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the born member's arm `R` serves the data directory's run-time and restart
steps, and mints the snapshot receipts** (design §2-§3; I-B, I-S, I-N; risk R1 on the restart and run paths). Arm
`R` of `memberInvU` (`MemberU.lean`, K2-boot's, the shape agreed with the hSC lead) holds `dataAbsU γd ½ d`, the
receipts' authority `A` with every receipt, a committed lower bound `Clb C` and K1's slice `MOk C (αd d) A.domList`.

`armR_serve` is the one accessor: a data step `d ↦ f d` at a precondition `pre` the store knows, given a receipt
(any: it refutes arm `U`, whose authority is empty) and the client's committed lower bound `Clb C1`, is served as the
`osAUncX` the store's spec asks for; its commit mints (or re-issues) the receipt of an index `j`. Its pure premise is
the step's K1 slice law at any longer committed log; the instances below discharge it from `Model/Slices.lean`:
- rafthttp's `SaveDBFrom` (`snap/db.go:39-80`; K1 `receiveSnap`): `MOk_receiveSnap`, then `MOk_addRec` minting `j`;
- `OpenSnapshotBackend`'s rename (`backend.go:70`; install or restart; K1 `installStart`/`bootRecoverSnap`):
  `MOk_renameStart`, its record premise from `MOk`'s `dbOK` and the store's "the snapshot is above every backend held";
- its directory fsync (`backend.go:74-77`; K1 `installDone`/`bootRenameDone`): `MOk_renameDone`;
- `Release` (`server.go:1119-1124`; K1 `release`): `MOk_release`;
- **the refreeze** at the own snapshot's `ForceCommit` and at `Close` (finding S2-c; K1 `commitWrite`+`commitSync`):
  `MOk_commitWrite`, `MOk_commitSync`, then `MOk_addRec` minting the snapshot's index;
- the catch-up's receipts at the restart (`bootstrap.go:751-842`; K1 `bootWalWrite`'s records `≤ D.ci`):
  the identity step, `MOk_addRec`.

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.WalLive

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 Perennial.EtcdGrove.Robust
open Perennial.EtcdGrove.Skel.Model (Params DataAbs Data Img dbOK durOut snapsHas MOk MOk_prefix MOk_sub
  MOk_addRec MOk_receiveSnap MOk_renameStart MOk_renameDone MOk_release MOk_commitWrite MOk_commitSync setSnap
  releaseSnaps renamed)

/-! ## The steps' slice laws (pure; from K1's `Model/Slices.lean`) -/

section pure
variable [GooseExts] {GF : BundledGFunctors} (K : SkelK GF)

/-- **The slice law a served step needs**: at every committed log longer than the client's `C1`, with the client's
receipt `k` among the receipts, the step keeps `MOk` and adds the receipt `j`. -/
def StepLaw (C1 : List K.P.Ent) (f : DA → DA) (pre : DA → Prop) (j k : Nat) : Prop :=
  ∀ C, C1 <+: C → ∀ d (A : List Nat), k ∈ A → MOk C (K.αd d) A → pre d → MOk C (K.αd (f d)) (A ++ [j])

/-- A step that mints nothing re-issues the client's receipt `k`. -/
theorem StepLaw.of_keep (C1 : List K.P.Ent) (f : DA → DA) (pre : DA → Prop) (k : Nat)
    (h : ∀ C, C1 <+: C → ∀ d (A : List Nat), MOk C (K.αd d) A → pre d → MOk C (K.αd (f d)) A) :
    StepLaw K C1 f pre k k := by
  intro C hC d A hk hM hp
  exact MOk_sub (fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact h
    · simp at h; subst h; exact hk) (h C hC d A hM hp)

/-- **rafthttp's `SaveDBFrom` of the leader's image `V` at index `j`** (I-S, I-B; `http.go:279`,
`snap/db.go:39-80`; K1 `receiveSnap`): the store knows the step's effect on K1's state (`αd` commuting, K3) and that
`V` is an image at or above `j` (the leader's I-B, `createMergedSnapshotMessage`). -/
def recvPre (C1 : List K.P.Ent) (j : Nat) (V : Data K.P) (f : DA → DA) (d : DA) : Prop :=
  K.αd (f d) = { K.αd d with snaps := setSnap (K.αd d).snaps j V } ∧ Img K.P C1 V ∧ j ≤ V.ci

theorem recv_law (C1 : List K.P.Ent) (j k : Nat) (V : Data K.P) (f : DA → DA) :
    StepLaw K C1 f (recvPre K C1 j V f) j k := by
  intro C hC d A _ hM ⟨hf, hI, hj⟩
  rw [hf]
  have hM' := MOk_receiveSnap hM (Perennial.EtcdGrove.Skel.Model.Img_prefix hC hI) hj
  have hs : snapsHas ({ K.αd d with snaps := setSnap (K.αd d).snaps j V } : DataAbs K.P) j :=
    ⟨V, by simp [setSnap]⟩
  exact MOk_addRec hM' (.inr hs) (fun _ _ => .inr hs)

/-- **`OpenSnapshotBackend`'s rename of `<j>.snap.db`** (I-S, I-N; `backend.go:70`; K1 `installStart` and
`bootRecoverSnap`): the store knows the effect (`ren := some j`), that `<j>.snap.db` is there, and that `j` is above
every backend held. The last is I-N: a live install's `j` was accepted by raft above its commit index (raft `restore`,
`raft.go:240-255`), which is at least every applied and so every stored consistent index (`RunInv.dle`, `apR`); a
restart's `j` is the WAL's snapshot, above the backend (`backend.go:113`, `D.ci < σ.snapIdx`). The record premise of
`MOk_renameStart` follows from `MOk`'s `dbOK`. The receipt re-issued is `k`, one the client holds. -/
def renStartPre (j : Nat) (f : DA → DA) (d : DA) : Prop :=
  K.αd (f d) = { K.αd d with ren := some j } ∧ snapsHas (K.αd d) j ∧ ∀ D, durOut K.P (K.αd d) D → D.ci < j

theorem renStart_law (C1 : List K.P.Ent) (j k : Nat) (f : DA → DA) :
    StepLaw K C1 f (renStartPre K j f) k k := by
  refine StepLaw.of_keep K C1 f _ k ?_
  intro C hC d A hM ⟨hf, hs, hlt⟩
  rw [hf]
  have hrec : ∀ j' ∈ A, j' ≤ j ∨ snapsHas (K.αd d) j' := by
    intro j' hj'
    obtain ⟨-, -, hdb, hS, -⟩ := hM
    rcases hS j' hj' with hall | hsn
    · obtain ⟨D0, hD0⟩ := Option.ne_none_iff_exists'.mp hdb
      have := hall D0 (.inl hD0); have := hlt D0 (.inl hD0); exact .inl (by omega)
    · exact .inr hsn
  exact MOk_renameStart hM hs hrec

/-- **The rename's directory fsync** (I-S; `backend.go:74-77`; K1 `installDone`/`bootRenameDone`): the store knows the
effect (`renamed`) and the image renamed. -/
def renDonePre (j : Nat) (f : DA → DA) (d : DA) : Prop :=
  ∃ D, (K.αd d).ren = some j ∧ (K.αd d).snaps j = some D ∧ K.αd (f d) = renamed (K.αd d) j D

theorem renDone_law (C1 : List K.P.Ent) (j k : Nat) (f : DA → DA) :
    StepLaw K C1 f (renDonePre K j f) k k := by
  refine StepLaw.of_keep K C1 f _ k ?_
  intro C hC d A hM ⟨D, hr, hD, hf⟩
  rw [hf]
  exact MOk_renameDone hM hr hD

/-- **`Release` at the installed index `j0`** (I-N; `server.go:1119-1124` → `ReleaseSnapDBs`; K1 `release`): the
store knows the effect and that every backend held is at least `j0` (the new backend, opened from `<j0>.snap.db`) and
a rename in flight is at least `j0` (release and install both run on the apply goroutine, in order). -/
def releasePre (j0 : Nat) (f : DA → DA) (d : DA) : Prop :=
  K.αd (f d) = { K.αd d with snaps := releaseSnaps (K.αd d).snaps j0 } ∧
    (∀ D, durOut K.P (K.αd d) D → j0 ≤ D.ci) ∧ ∀ k, (K.αd d).ren = some k → j0 ≤ k

theorem release_law (C1 : List K.P.Ent) (j0 k : Nat) (f : DA → DA) :
    StepLaw K C1 f (releasePre K j0 f) k k := by
  refine StepLaw.of_keep K C1 f _ k ?_
  intro C hC d A hM ⟨hf, hge, hren⟩
  rw [hf]
  exact MOk_release hM hge hren

/-- **The refreeze** (finding S2-c, I-B/I-S): the developer's fact **"Backend's consistent_index is >= index of last
snapshot"** (`server.go:2134-2142`: the own snapshot's `s.KV().Commit()` before `SaveSnap` at the applied index `j`),
and `Close`'s final commit. Under S2 the data directory's abstract state is frozen at the backend's open and the
current data is the backend's payload; at this commit (bbolt's fdatasync, an `os` step) the abstract state moves to
the payload's committed image `V`: an image (the payload's I-L certificate, K1's `RunInv.iL`), at least every backend
held (`RunInv.dle`: the stored index only grows between installs), with no rename in flight (the install and the
snapshot both run on the apply goroutine, `server.go` `applyAll`). The receipt minted is the snapshot's `j ≤ V.ci`. -/
def refreezePre (C1 : List K.P.Ent) (j : Nat) (V : Data K.P) (f : DA → DA) (d : DA) : Prop :=
  K.αd (f d) = { K.αd d with db := some V, pend := none } ∧ Img K.P C1 V ∧
    (∀ D, durOut K.P (K.αd d) D → D.ci ≤ V.ci) ∧ (K.αd d).ren = none ∧ j ≤ V.ci

theorem refreeze_law (C1 : List K.P.Ent) (j k : Nat) (V : Data K.P) (f : DA → DA) :
    StepLaw K C1 f (refreezePre K C1 j V f) j k := by
  intro C hC d A _ hM ⟨hf, hI, hge, hren, hj⟩
  rw [hf]
  have h1 := MOk_commitWrite hM (Perennial.EtcdGrove.Skel.Model.Img_prefix hC hI) hge
  have h2 := MOk_commitSync (D := V) h1 rfl
  refine MOk_addRec h2 (.inl fun D hD => ?_) (fun k hk => by simp [hren] at hk)
  rcases hD with h | h
  · simp at h; subst h; exact hj
  · simp at h

/-- **The catch-up's receipt at the restart** (I-CU, I-S; `bootstrap.go:751-842`: `SaveSnapshot(ci)`; K1
`bootWalWrite`'s records `≤ D.ci`): no change of the directory; the store knows every backend held is at least `j`
(the opened backend's index, `j = ci`) and no rename is in flight. -/
def catchUpPre (j : Nat) (d : DA) : Prop :=
  (∀ D, durOut K.P (K.αd d) D → j ≤ D.ci) ∧ (K.αd d).ren = none

theorem catchUp_law (C1 : List K.P.Ent) (j k : Nat) : StepLaw K C1 id (catchUpPre K j) j k := by
  intro C hC d A _ hM ⟨hge, hren⟩
  exact MOk_addRec hM (.inl hge) (fun k hk => by simp [hren] at hk)

end pure

/-! ## The accessor -/

section serve
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (K : SkelK GF) [hCP : ∀ C, Persistent (K.Clb C)] [hCT : ∀ C, Timeless (K.Clb C)]

/-- A receipt is timeless (a ghost map element), so arm `R`'s receipts leave the invariant's later at once. -/
instance snapAvailR_timelessR (γa : GName) (j : Nat) : Timeless (snapAvailR (GF := GF) γa j) := by
  unfold snapAvailR; infer_instance

/-- **Arm `R` serves a data step and mints a receipt** (I-B, I-S; risk R1). At the opening (`notCrashed` refutes the
crashed arm, the client's receipt `k` the empty authority of arm `U`: `snapAvailR_empty`) the invariant's
`dataAbsU ½ d` goes to the store's update; at the commit, with the store's `pre d`, the longer of the invariant's and
the client's committed bounds carries `MOk` of the new state with `j` added (`hlaw`; K1's `MOk_prefix`, `MOk_sub`),
and `j` is inserted in the authority unless it is there (then its receipt is re-issued from the invariant's □; a step
that mints nothing takes `j := k`, `StepLaw.of_keep`). -/
theorem armR_serve (hcmp : Clb_cmp.law K.P K.Clb) (RH WH : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (f : DA → DA) (pre : DA → Prop) (j k : Nat) (C1 : List K.P.Ent)
    (hlaw : StepLaw K C1 f pre j k) (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH cl id γw γd γc γt γa -∗ snapAvailR γa k -∗ K.Clb C1 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => iprop(⌜pre d⌝ ∗ dataAbsU (GF := GF) γd (1 : Qp).half (f d)))
        (fun _ _ => snapAvailR (GF := GF) γa j) M := by
  iintro #Hmi #Hk #Hc1
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(True) M $$ [] []
  · iintro !> -
    unfold Fs.osAUncXPre
    iintro Hnc
    unfold memberInvU
    imod inv_acc hN $$ Hmi with ⟨Hi, Hclose⟩
    icases Hi with (⟨%w, %d, %C, -, -, -, -, Ha, -⟩ | ⟨%d, %A, %C0, Hd, Ha, Hrs, Hc0, Hm, Hwh, Htk, Hr⟩ | ⟨Hcr, -⟩)
    · imod Ha
      iexfalso; iapply snapAvailR_empty $$ Hk Ha
    rotate_left
    · imod Hcr
      iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    imod Hd
    imod Ha
    imod Hrs with #Hrs
    imod Hc0 with #Hc0
    imod Hm with %hm
    iunfold snapAvailR at Hk
    ihave %hkA := ghost_map_lookup $$ Ha Hk
    have hkA' : k ∈ A.domList := (GMap.mem_dom_list A k).2 (by show (A.lookup k).isSome; rw [hkA]; rfl)
    imod (fupd_mask_subseteq (E1 := M \ ↑memberUN) (E2 := ∅) Std.LawfulSet.empty_subset) with Hmc
    imodintro
    iexists d
    iframe Hd Hnc
    isplit
    · iintro Hd
      imod Hmc with -
      imod Hclose $$ [Hd Ha Hwh Htk Hr] with -
      · inext; iright; ileft; iexists d, A, C0; iframe Hd Ha Hrs Hc0 Hwh Htk Hr; ipureintro; exact hm
      imodintro; itrivial
    · iintro %_ ⟨%hpre, Hd⟩
      imod Hmc with -
      ihave %hpre2 := hcmp C0 C1 $$ Hc0 Hc1
      have hjoin : ∃ C', (C' = C0 ∨ C' = C1) ∧ C1 <+: C' ∧ MOk C' (K.αd d) A.domList := by
        rcases hpre2 with h | h
        · exact ⟨C1, .inr rfl, List.prefix_refl _, MOk_prefix h hm⟩
        · exact ⟨C0, .inl rfl, h, hm⟩
      obtain ⟨C', hC', h1', hm'⟩ := hjoin
      have hnew := hlaw C' h1' d A.domList hkA' hm' hpre
      ihave #Hc' : K.Clb C' $$ []
      · rcases hC' with rfl | rfl
        · iexact Hc0
        · iexact Hc1
      by_cases hj : (A !! j).isSome
      · -- `j` is there: re-issue its receipt
        imod Hclose $$ [Hd Ha Hwh Htk Hr] with -
        · inext; iright; ileft; iexists (f d), A, C'; iframe Hd Ha Hrs Hc' Hwh Htk Hr
          ipureintro
          exact MOk_sub (fun x hx => List.mem_append_left _ hx) hnew
        imodintro
        iapply Hrs; ipureintro; exact (GMap.mem_dom_list A j).2 hj
      · -- mint it
        have hnone : A.lookup j = none := by
          cases h : A.lookup j with
          | none => rfl
          | some u => exact absurd (by show (A !! j).isSome; rw [show (A !! j) = A.lookup j from rfl, h]; rfl) hj
        imod ghost_map_insert_persist (GF := GF) (γ := γa) j () hnone $$ Ha with ⟨Ha, #Hj⟩
        imod Hclose $$ [Hd Ha Hwh Htk Hr] with -
        · inext; iright; ileft; iexists (f d), (A.insert j ()), C'; iframe Hd Ha Hc' Hwh Htk Hr
          isplitr
          · iintro !> %x %hx
            by_cases e : j = x
            · subst e; iunfold snapAvailR; iexact Hj
            · iapply Hrs; ipureintro
              have := (GMap.mem_dom_list _ x).1 hx
              rw [GMap.lookup_insert_eq_iff] at this
              simp [e] at this
              exact (GMap.mem_dom_list A x).2 this
          · ipureintro
            refine MOk_sub (fun x hx => ?_) hnew
            have := (GMap.mem_dom_list _ x).1 hx
            rw [GMap.lookup_insert_eq_iff] at this
            by_cases e : j = x
            · subst e; exact List.mem_append_right _ (by simp)
            · simp [e] at this; exact List.mem_append_left _ ((GMap.mem_dom_list A x).2 this)
        imodintro
        iunfold snapAvailR; iexact Hj
  · itrivial

end serve

end Skel
end etcd_dist
end EtcdGrove
end Perennial
