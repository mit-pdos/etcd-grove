/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the data steps of the restart's snapshot recovery and of the live install,
each served by the born member invariant** (I-S, I-N, I-B; design §2-§3). Each step pairs:
- the operation's spec, a hypothesis (`dataOp.spec` at the step);
- the pure law that the step keeps the member's coupling `MOk`, from K1's laws (named in `Specs/RsK1.lean`);
- the served update (`memberInvB_serves`).

The steps:
1. `OpenSnapshotBackend`'s rename, `snaps[j]` to the backend's path (`storage/backend.go:71`). This is reached from
   the restart's `RecoverSnapshotBackend` (`:113-121`) and from the live install's `applySnapshot`.
2. Its `syncDir` (`:75`).
3. `applySnapshot`'s `Release` at `j0` (`s.r.storage.Release`, after the swap `s.be = newbe`).
4. rafthttp's `SaveDBFrom` of a received image at `j` (I-S's source of receipts).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartServe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Skel

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs Perennial.EtcdGrove.Robust

section pure
variable [GooseExts] (K : RsK1)

/-- The rename's precondition, which the store knows: `snaps[j]` is durable. -/
def renamePre (j : Nat) (d : K.Dat) : Prop := K.snapIn d j

/-- The `syncDir`'s precondition, which the store knows: the state is the rename's at `j` of a `d0` with `snaps[j]`,
whose frozen backend is at most `j`. That bound is I-N: `applySnapshot` panics at `Index ≤ appliedi`
(`server.go:1059-1066`), and on the restart `RecoverSnapshotBackend` renames only above the stored index
(`backend.go:113`). -/
def syncPre (j : Nat) (d : K.Dat) : Prop :=
  ∃ d0, d = K.renamed d0 j ∧ K.snapIn d0 j ∧ ∀ D, (K.frozenDb d0).1 = some D → K.ci D ≤ j

/-- `syncDir`'s step: from the renamed state to the installed one. Outside the precondition it is the identity;
there it is never taken. -/
def syncStep (j : Nat) (d : K.Dat) : K.Dat :=
  open Classical in
  if h : syncPre K j d then K.installed d j else d

/-- `Release`'s precondition, which the store knows: the frozen backend (the new one, opened from `snaps[j0]`) is at
least `j0`. -/
def releasePre (j0 : Nat) (d : K.Dat) : Prop :=
  (∀ D, (K.frozenDb d).1 = some D → j0 ≤ K.ci D) ∧ ∃ D, (K.frozenDb d).1 = some D

/-- (step 1) The rename keeps the coupling. Uses K1's `dataOk_renamed`, `snapAvail_renamed`. -/
theorem mok_renamed (h1 : (RsK1.dataOk_renamed.law K)) (h2 : (RsK1.snapAvail_renamed.law K)) (j : Nat) :
    ∀ d A, K.MOk d A → renamePre K j d → K.MOk (K.renamed d j) A := by
  intro d A ⟨hok, hav⟩ hpre
  exact ⟨h1 d j hok hpre, fun k hk => h2 d j k hpre (hav k hk)⟩

/-- (step 2) The `syncDir` keeps the coupling. It uses K1's `snapAvail_installed_all`, and `dataOk_installed`
restated at the renamed state. **K1 gap:** `dataOk_installed` is stated from the pre-rename `d0` with `DataOk d0`,
but the member only knows `DataOk (renamed d0 j)`. K1 must give `DataOk (renamed d0 j) → DataOk (installed
(renamed d0 j) j)`. This is `dataOk_installedR.law`, taken here; it holds when `installed` only drops the old
backend from the range. -/
abbrev RsK1.dataOk_installedR.law : Prop :=
  ∀ d0 j, K.snapIn d0 j → K.DataOk (K.renamed d0 j) → K.DataOk (K.installed (K.renamed d0 j) j)

theorem mok_sync (h1 : (RsK1.dataOk_installedR.law K)) (h2 : (RsK1.snapAvail_installed_all.law K)) (j : Nat) :
    ∀ d A, K.MOk d A → syncPre K j d → K.MOk (syncStep K j d) A := by
  intro d A ⟨hok, hav⟩ hpre
  have hs : syncStep K j d = K.installed d j := by unfold syncStep; rw [dif_pos hpre]
  obtain ⟨d0, rfl, hin, hci⟩ := hpre
  rw [hs]
  exact ⟨h1 d0 j hin hok, fun k hk => h2 d0 j k hin hci (hav k hk)⟩

/-- (step 3) `Release` keeps the coupling. Uses K1's `dataOk_released`, `snapAvail_released`. -/
theorem mok_released (h1 : (RsK1.dataOk_released.law K)) (h2 : (RsK1.snapAvail_released.law K)) (j0 : Nat) :
    ∀ d A, K.MOk d A → releasePre K j0 d → K.MOk (K.released d j0) A := by
  intro d A ⟨hok, hav⟩ ⟨hge, hex⟩
  exact ⟨h1 d j0 hok, fun k hk => h2 d j0 k hge hex (hav k hk)⟩

/-- (step 4) `SaveDBFrom` keeps the coupling. Uses K1's `dataOk_withSnap`, `snapAvail_withSnap`. -/
theorem mok_withSnap (h1 : (RsK1.dataOk_withSnap.law K)) (h2 : (RsK1.snapAvail_withSnap.law K)) (j : Nat) (D : backend.Data) :
    ∀ d A, K.MOk d A → K.Img D → K.MOk (K.withSnap d j D) A := by
  intro d A ⟨hok, hav⟩ hD
  exact ⟨h1 d j D hok hD, fun k hk => (h2 d j D k (hav k hk)).1⟩

end pure

section serve
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable (K : RsK1) [hK : Pos.Countable K.Dat]

/-- **`OpenSnapshotBackend`'s rename** (K3: `os.Rename` at `storage/backend.go:71`, inside the data store; I-S). -/
abbrev OpenSnapshotBackend_rename.spec (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tokD : IProp GF)
    (j : Nat) (P : IProp GF) : Prop :=
  dataOp.spec (L := L) K Nd γd RepD tokD (fun d => K.renamed d j) (renamePre K j) P

/-- **`OpenSnapshotBackend`'s `syncDir`** (K3: `syncDir` at `storage/backend.go:75`; I-S). -/
abbrev OpenSnapshotBackend_sync.spec (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tokD : IProp GF)
    (j : Nat) (P : IProp GF) : Prop :=
  dataOp.spec (L := L) K Nd γd RepD tokD (syncStep K j) (syncPre K j) P

/-- **`applySnapshot`'s `Release`** (K3: `storage.Release` → `snapshotter.ReleaseSnapDBs`; I-N). -/
abbrev Release.spec (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tokD : IProp GF)
    (j0 : Nat) (P : IProp GF) : Prop :=
  dataOp.spec (L := L) K Nd γd RepD tokD (fun d => K.released d j0) (releasePre K j0) P

/-- **rafthttp's `SaveDBFrom`** (K3: `snap.Snapshotter.SaveDBFrom`, its rename of `.snap.db`; I-S). -/
abbrev SaveDBFrom.spec (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tokD : IProp GF)
    (j : Nat) (D : backend.Data) (P : IProp GF) : Prop :=
  dataOp.spec (L := L) K Nd γd RepD tokD (fun d => K.withSnap d j D) (fun _ => K.Img D) P

/-- (steps 1-4 served) The member invariant serves each step's update. -/
theorem memberInvB_serves_rename (h1 : (RsK1.dataOk_renamed.law K)) (h2 : (RsK1.snapAvail_renamed.law K))
    (γd γa γt : GName) (j : Nat) (M : CoPset) (hN : (↑memberBN : CoPset) ⊆ M) :
    ⊢ memberInvB (L := L) K γd γa γt -∗
      dataStepAU (L := L) K γd (fun d => K.renamed d j) (renamePre K j) (fun _ _ => iprop(True)) M :=
  memberInvB_serves K γd γa γt _ _ M hN (mok_renamed K h1 h2 j)

theorem memberInvB_serves_sync (h1 : (RsK1.dataOk_installedR.law K)) (h2 : (RsK1.snapAvail_installed_all.law K))
    (γd γa γt : GName) (j : Nat) (M : CoPset) (hN : (↑memberBN : CoPset) ⊆ M) :
    ⊢ memberInvB (L := L) K γd γa γt -∗
      dataStepAU (L := L) K γd (syncStep K j) (syncPre K j) (fun _ _ => iprop(True)) M :=
  memberInvB_serves K γd γa γt _ _ M hN (mok_sync K h1 h2 j)

theorem memberInvB_serves_release (h1 : (RsK1.dataOk_released.law K)) (h2 : (RsK1.snapAvail_released.law K))
    (γd γa γt : GName) (j0 : Nat) (M : CoPset) (hN : (↑memberBN : CoPset) ⊆ M) :
    ⊢ memberInvB (L := L) K γd γa γt -∗
      dataStepAU (L := L) K γd (fun d => K.released d j0) (releasePre K j0) (fun _ _ => iprop(True)) M :=
  memberInvB_serves K γd γa γt _ _ M hN (mok_released K h1 h2 j0)

theorem memberInvB_serves_withSnap (h1 : (RsK1.dataOk_withSnap.law K)) (h2 : (RsK1.snapAvail_withSnap.law K))
    (γd γa γt : GName) (j : Nat) (D : backend.Data) (M : CoPset) (hN : (↑memberBN : CoPset) ⊆ M) :
    ⊢ memberInvB (L := L) K γd γa γt -∗
      dataStepAU (L := L) K γd (fun d => K.withSnap d j D) (fun _ => K.Img D) (fun _ _ => iprop(True)) M :=
  memberInvB_serves K γd γa γt _ _ M hN (mok_withSnap K h1 h2 j D)

end serve

end Skel
end EtcdGrove
end Perennial
