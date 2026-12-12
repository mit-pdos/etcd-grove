/- Lean-first (no Rocq counterpart).

**K1: `NodeInv` cut into the slices K2 owns separately (skeleton, d4 hSC, 2026-12-11).** K2 keeps the WAL's live
representation, the member/data store and the run threads in separate invariants, so it cannot apply `step_inv` once per
operation. This module restates the durable half of `NodeInv` (`Model/Node.lean`) as two slices that share a list `A` of
snapshot-record indices:
- `MOk C d A` is the member/data slice: I-B, I-S over `A`, and the in-flight rename's own conditions.
- `WOk C w A` is the WAL slice: I-W, and every snapshot record of the WAL is in `A`.
- `WDOk w d` is the joint data/WAL slice (I-S): a received image is renamed into place only below the WAL's
  durable commit, read off `d`'s provenance `prov` (ledger 2026-12-11, "K1 joint slice `WDOk`", its route (i)
  amendment 7eba5dbb8d and amendment 3, 417e3883d6).

Each per-operation lemma names the `step_inv` case it slices. `NodeInv_of_slices` and `NodeInv_of_slices_crash`
reassemble the slices into `NodeInv` at a stopped node, where `recover_ok` applies.

The run's bookkeeping (`RunInv`: `rRec`, `rPend`, `dle`, `lid`) is not a slice. Where a slice lemma needs it, it is
the lemma's premise, under the name of the `RunInv` field that gives it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Recover
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalDurCommit

@[expose] public section

set_option autoImplicit false

namespace Perennial.EtcdGrove.Skel.Model

section slices
variable {P : Params}

/-- **The member/data slice** (I-B, I-S, and the in-flight rename; `NodeInv`'s `iB`, `iBs`, `iS` restricted to the
records `A`, `renI`, and `born`'s conclusion):
- every backend and received image held is an `Img`, and each received image is at least the index it is named by;
- a backend exists;
- every record in `A` is available;
- a rename in flight has its image, and every record in `A` is at most the rename's index or has its own image. -/
def MOk (C : List P.Ent) (d : DataAbs P) (A : List Nat) : Prop :=
  DataOk C d ∧ (∀ j D, d.snaps j = some D → j ≤ D.ci) ∧ d.db ≠ none ∧ (∀ j ∈ A, dbOK P d j) ∧
    ∀ k, d.ren = some k → snapsHas d k ∧ ∀ j ∈ A, j ≤ k ∨ snapsHas d j

/-- **The WAL slice** (I-R/I-W; `NodeInv`'s `wf` and `iW`): the sync mark is within the history, every read-back
state is committed up to its commit index, and its snapshot records are in `A`. -/
def WOk (C : List P.Ent) (w : WalAbsG P.Md (RS P)) (A : List Nat) : Prop :=
  (∀ md H m, w = .made md H m → m ≤ H.length) ∧ ∀ σ ∈ hist w, walOk P C σ ∧ ∀ j ∈ σ.recs, j ∈ A

/-! ## The committed log only grows (the pure side of the lower-bound law) -/

/-- Two lower bounds of one committed log are comparable: one is a prefix of the other. -/
theorem committed_comparable {C1 C2 C : List P.Ent} (h1 : C1 <+: C) (h2 : C2 <+: C) : C1 <+: C2 ∨ C2 <+: C1 := by
  rcases Nat.le_total C1.length C2.length with h | h
  · exact .inl (List.prefix_of_prefix_length_le h1 h2 h)
  · exact .inr (List.prefix_of_prefix_length_le h2 h1 h)

theorem Img_prefix {C1 C2 : List P.Ent} (h : C1 <+: C2) {D : Data P} (hI : Img P C1 D) : Img P C2 D := by
  obtain ⟨es, rfl⟩ := h; exact Img_mono es hI

theorem walOk_prefix {C1 C2 : List P.Ent} (h : C1 <+: C2) {σ : RS P} (hσ : walOk P C1 σ) : walOk P C2 σ := by
  obtain ⟨es, rfl⟩ := h; exact walOk_mono es hσ

theorem IF_prefix {C1 C2 : List P.Ent} (h : C1 <+: C2) {w : WalAbsG P.Md (RS P)} {d : DataAbs P}
    (hF : IF P C1 w d) : IF P C2 w d := by
  obtain ⟨es, rfl⟩ := h; exact IF_mono es hF

/-- `MOk` over a longer committed log (`step_inv`'s `clusterCommit` case). -/
theorem MOk_prefix {C1 C2 : List P.Ent} (h : C1 <+: C2) {d : DataAbs P} {A : List Nat} (hM : MOk C1 d A) :
    MOk C2 d A := by
  obtain ⟨⟨hB, hBs⟩, hc, hdb, hS, hR⟩ := hM
  exact ⟨⟨fun D hD => Img_prefix h (hB D hD), fun j D hD => Img_prefix h (hBs j D hD)⟩, hc, hdb, hS, hR⟩

/-- `WOk` over a longer committed log (`step_inv`'s `clusterCommit` case). -/
theorem WOk_prefix {C1 C2 : List P.Ent} (h : C1 <+: C2) {w : WalAbsG P.Md (RS P)} {A : List Nat}
    (hW : WOk C1 w A) : WOk C2 w A :=
  ⟨hW.1, fun σ hσ => ⟨walOk_prefix h (hW.2 σ hσ).1, (hW.2 σ hσ).2⟩⟩

/-- A slice over fewer records. -/
theorem MOk_sub {C : List P.Ent} {d : DataAbs P} {A A' : List Nat} (hs : ∀ j ∈ A', j ∈ A) (hM : MOk C d A) :
    MOk C d A' := by
  obtain ⟨hB, hc, hdb, hS, hR⟩ := hM
  exact ⟨hB, hc, hdb, fun j hj => hS j (hs j hj),
    fun k hk => ⟨(hR k hk).1, fun j hj => (hR k hk).2 j (hs j hj)⟩⟩

theorem WOk_sup {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {A A' : List Nat} (hs : ∀ j ∈ A, j ∈ A')
    (hW : WOk C w A) : WOk C w A' :=
  ⟨hW.1, fun σ hσ => ⟨(hW.2 σ hσ).1, fun j hj => hs j ((hW.2 σ hσ).2 j hj)⟩⟩

/-! ## The member/data slice, per operation -/

/-- **A new snapshot record** (`step_inv`'s `saveSnapOwn` and `saveSnapRecv` cases, the data side): `j` joins `A` when
it is available and, if a rename is in flight, at most its index or with its own image. The premise holds as follows:
- own snapshot: every backend held is at least `j` (`KV().Commit()`), and `j ≤ appliedi <` the rename's index
  (`RunInv.pOK`);
- received snapshot: its image is there (`RunInv.pOK`);
- catch-up: `j ≤ ci` of the only backend. -/
theorem MOk_addRec {C : List P.Ent} {d : DataAbs P} {A : List Nat} {j : Nat} (hM : MOk C d A) (hj : dbOK P d j)
    (hren : ∀ k, d.ren = some k → j ≤ k ∨ snapsHas d j) : MOk C d (A ++ [j]) := by
  obtain ⟨hB, hc, hdb, hS, hR⟩ := hM
  refine ⟨hB, hc, hdb, fun j' hj' => ?_, fun k hk => ⟨(hR k hk).1, fun j' hj' => ?_⟩⟩
  · simp only [List.mem_append, List.mem_singleton] at hj'
    rcases hj' with h | rfl
    · exact hS j' h
    · exact hj
  · simp only [List.mem_append, List.mem_singleton] at hj'
    rcases hj' with h | rfl
    · exact (hR k hk).2 j' h
    · exact hren k hk

/-- **Receive snapshot** (`SaveDBFrom`, `http.go:279`; `step_inv`'s `receiveSnap` case). -/
theorem MOk_receiveSnap {C : List P.Ent} {d : DataAbs P} {A : List Nat} {j : Nat} {D : Data P} (hM : MOk C d A)
    (hI : Img P C D) (hj : j ≤ D.ci) :
    MOk C { d with snaps := setSnap d.snaps j D } A := by
  obtain ⟨⟨hB, hBs⟩, hc, hdb, hS, hR⟩ := hM
  have hmono : ∀ k, snapsHas d k → snapsHas { d with snaps := setSnap d.snaps j D } k := by
    intro k ⟨D', hD'⟩
    by_cases hk : k = j
    · exact ⟨D, by simp [setSnap, hk]⟩
    · exact ⟨D', by simp [setSnap, hk, hD']⟩
  have hget : ∀ k D', (setSnap d.snaps j D) k = some D' → (k = j ∧ D' = D) ∨ d.snaps k = some D' := by
    intro k D' h; simp only [setSnap] at h; split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    · exact .inr h
  refine ⟨⟨hB, fun k D' hD' => ?_⟩, fun k D' hD' => ?_, hdb, fun k hk => ?_, fun k hk => ?_⟩
  · rcases hget k D' hD' with ⟨-, rfl⟩ | h
    · exact hI
    · exact hBs k D' h
  · rcases hget k D' hD' with ⟨rfl, rfl⟩ | h
    · exact hj
    · exact hc k D' h
  · rcases hS k hk with h | h
    · exact .inl h
    · exact .inr (hmono k h)
  · obtain ⟨a, b⟩ := hR k hk
    exact ⟨hmono k a, fun j' hj' => (b j' hj').imp id (hmono j')⟩

/-- **Release** (`server.go:1119-1124`; `step_inv`'s `release` case). The premises:
- every backend held is at least `j0` (`RunInv.lid`);
- a rename in flight is above `j0` (`RunInv.renP` with `RunInv.pOK`). -/
theorem MOk_release {C : List P.Ent} {d : DataAbs P} {A : List Nat} {j0 : Nat} (hM : MOk C d A)
    (hge : ∀ D, durOut P d D → j0 ≤ D.ci) (hrenj : ∀ k, d.ren = some k → j0 ≤ k) :
    MOk C { d with snaps := releaseSnaps d.snaps j0 } A := by
  obtain ⟨⟨hB, hBs⟩, hc, hdb, hS, hR⟩ := hM
  have hsn : ∀ k D, (releaseSnaps d.snaps j0) k = some D → d.snaps k = some D := by
    intro k D hD; simp only [releaseSnaps] at hD; split at hD
    · cases hD
    · exact hD
  have hkeep : ∀ k, j0 ≤ k → snapsHas d k → snapsHas { d with snaps := releaseSnaps d.snaps j0 } k := by
    intro k hk ⟨D, hD⟩
    have hk' : ¬ k < j0 := by omega
    exact ⟨D, by simp [releaseSnaps, hk', hD]⟩
  refine ⟨⟨hB, fun k D hD => hBs k D (hsn k D hD)⟩, fun k D hD => hc k D (hsn k D hD), hdb,
    fun k hk => dbOK_release hge (hS k hk), fun k hk => ?_⟩
  obtain ⟨a, b⟩ := hR k hk
  have := hrenj k hk
  refine ⟨hkeep k this a, fun j' hj' => ?_⟩
  rcases b j' hj' with h | h
  · exact .inl h
  · by_cases hlt : j' < j0
    · left; omega
    · exact .inr (hkeep j' (by omega) h)

/-- **Install, the rename** (`backend.go:70`; `step_inv`'s `installStart` and `bootRecoverSnap` cases). The premise
`hrec` holds as follows:
- at a live install: `RunInv.rPend` of the accepted snapshot;
- at a restart: from `dbOK`, since the backend is below the record. -/
theorem MOk_renameStart {C : List P.Ent} {d : DataAbs P} {A : List Nat} {j : Nat} (hM : MOk C d A)
    (hs : snapsHas d j) (hrec : ∀ j' ∈ A, j' ≤ j ∨ snapsHas d j') :
    MOk C { d with ren := some j } A := by
  obtain ⟨hB, hc, hdb, hS, -⟩ := hM
  exact ⟨hB, hc, hdb, hS, fun k hk => by cases hk; exact ⟨hs, hrec⟩⟩

/-- **Install, the directory fsync** (`backend.go:74-77`; `step_inv`'s `installDone` and `bootRenameDone` cases). -/
theorem MOk_renameDone {C : List P.Ent} {d : DataAbs P} {A : List Nat} {j : Nat} {D : Data P} (hM : MOk C d A)
    (hren : d.ren = some j) (hD : d.snaps j = some D) : MOk C (renamed d j D) A := by
  obtain ⟨⟨hB, hBs⟩, hc, -, -, hR⟩ := hM
  have hrec := (hR j hren).2
  refine ⟨⟨fun D' hD' => by rw [durOut_renamed hD']; exact hBs j D hD,
      fun k D' hD' => hBs k D' (snaps_renamed hD')⟩, fun k D' hD' => hc k D' (snaps_renamed hD'),
    by simp [renamed], fun k hk => dbOK_renamed hD (hc j D hD) (hrec k hk), fun k hk => by simp [renamed] at hk⟩

/-- **A backend commit's write** (`batch_tx.go:381-384`; `step_inv`'s `commitWrite` case). The premises:
- the view `V` is an image (I-L);
- it is at least every backend held (`RunInv.dle`). -/
theorem MOk_commitWrite {C : List P.Ent} {d : DataAbs P} {A : List Nat} {V : Data P} (hM : MOk C d A)
    (hV : Img P C V) (hge : ∀ D, durOut P d D → D.ci ≤ V.ci) :
    MOk C { d with pend := some V } A := by
  obtain ⟨⟨hB, hBs⟩, hc, hdb, hS, hR⟩ := hM
  obtain ⟨D0, hD0⟩ := Option.ne_none_iff_exists'.mp hdb
  refine ⟨⟨fun D hD => ?_, hBs⟩, hc, by simpa using hdb, fun k hk => ?_, hR⟩
  · rcases durOut_set hD with h | rfl
    · exact hB D h
    · exact hV
  · rcases hS k hk with h | h
    · left; intro D hD; rcases durOut_set hD with h' | rfl
      · exact h D h'
      · have := h D0 (.inl hD0); have := hge D0 (.inl hD0); omega
    · exact .inr h

/-- **A backend commit's sync** (`tx.go:615-624`; `step_inv`'s `commitSync` case). -/
theorem MOk_commitSync {C : List P.Ent} {d : DataAbs P} {A : List Nat} {D : Data P} (hM : MOk C d A)
    (hp : d.pend = some D) : MOk C { d with db := some D, pend := none } A := by
  obtain ⟨⟨hB, hBs⟩, hc, -, hS, hR⟩ := hM
  refine ⟨⟨fun D' hD' => hB D' (durOut_sync hp hD'), hBs⟩, hc, by simp, fun k hk => ?_, hR⟩
  rcases hS k hk with h | h
  · exact .inl fun D' hD' => h D' (durOut_sync hp hD')
  · exact .inr h

/-- **Crash, the data side** (`step_inv`'s `crash` case). -/
theorem MOk_crash {C : List P.Ent} {d d' : DataAbs P} {A : List Nat} (hM : MOk C d A) (hd : dataAbsCrash P d d') :
    MOk C d' A := by
  obtain ⟨⟨hB, hBs⟩, hc, hdb, hS, hR⟩ := hM
  obtain ⟨D0, hD0⟩ := Option.ne_none_iff_exists'.mp hdb
  have hren' : d'.ren = none := by
    rcases hd with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  refine ⟨⟨fun D hD => ?_, fun j D hD => hBs j D (snaps_crash hd hD)⟩, fun j D hD => hc j D (snaps_crash hd hD),
    ?_, fun j hj => dbOK_crash hd hc (fun k hk => (hR k hk).2 j hj) (hS j hj), fun k hk => by simp [hren'] at hk⟩
  · rcases durOut_crash hd hD with h | ⟨k, -, hk⟩
    · exact hB D h
    · exact hBs k D hk
  · rcases hd with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [hD0]

/-! ## The WAL slice, per operation -/

/-- **A WAL write** (`step_inv`'s `saveReady`, `saveSnapOwn`, `saveSnapRecv` and `bootWalWrite` cases): a read-back
state that is committed up to its commit (I-W) and whose records are in `A`. -/
theorem WOk_write {C : List P.Ent} {md : P.Md} {H : List (RS P)} {m m' : Nat} {A : List Nat} {σ : RS P}
    (hW : WOk C (.made md H m) A) (hσ : walOk P C σ) (hrecs : ∀ j ∈ σ.recs, j ∈ A) (hm : m' ≤ H.length + 1) :
    WOk C (.made md (H ++ [σ]) m') A := by
  refine ⟨fun md' H' m'' h => by cases h; simp; omega, fun τ hτ => ?_⟩
  rcases mem_hist_append hτ with hτ | rfl
  · exact hW.2 τ hτ
  · exact ⟨hσ, hrecs⟩

/-- **Sync** (`wal.Sync`; `step_inv`'s `walSync` case). -/
theorem WOk_sync {C : List P.Ent} {md : P.Md} {H : List (RS P)} {m : Nat} {A : List Nat}
    (hW : WOk C (.made md H m) A) : WOk C (.made md H H.length) A :=
  ⟨fun md' H' m' h => by cases h; exact Nat.le_refl _, hW.2⟩

/-- **Crash, the WAL side** (`step_inv`'s `crash` case). -/
theorem WOk_crash {C : List P.Ent} {w w' : WalAbsG P.Md (RS P)} {A : List Nat} (hW : WOk C w A)
    (hw : walAbsCrashG w w') : WOk C w' A := by
  rcases w with _ | ⟨md, H, m⟩
  · cases hw; exact hW
  · obtain ⟨j, -, hj, rfl⟩ := hw
    exact ⟨fun md' H' m' h => by cases h; simp; omega, fun σ hσ => hW.2 σ (List.mem_of_mem_take hσ)⟩

/-! ## Reassembly -/

/-- **The slices make `NodeInv` at a stopped node** (`run := none`), where `recover_ok` applies. The extra premises
are I-F and the rename's boot condition (`NodeInv.renBoot`). -/
theorem NodeInv_of_slices {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {A : List Nat}
    (hM : MOk C d A) (hW : WOk C w A) (hF : IF P C w d) (hrb : ∀ k, d.ren = some k → ¬ allBlank P (hist w)) :
    NodeInv P ⟨C, w, d, none⟩ := by
  obtain ⟨⟨hB, hBs⟩, hc, hdb, hS, hR⟩ := hM
  exact {
    wf := hW.1
    iW := fun σ hσ => (hW.2 σ hσ).1
    iB := hB
    iBs := fun j D hD => ⟨hBs j D hD, hc j D hD⟩
    iS := fun σ hσ j hj => hS j ((hW.2 σ hσ).2 j hj)
    iF := hF
    born := fun _ => hdb
    renI := fun k hk => ⟨(hR k hk).1, fun σ hσ j hj => (hR k hk).2 j ((hW.2 σ hσ).2 j hj)⟩
    renBoot := fun _ => hrb
    runI := fun r hr => by cases hr }

/-- **The slices at a crash** reassemble into `NodeInv` of the crashed node; then `recover_ok` gives theorem (2) for
it. I-F before the crash comes with its condition that no rename is in flight at a WAL with nothing in it. -/
theorem NodeInv_of_slices_crash {C : List P.Ent} {w w' : WalAbsG P.Md (RS P)} {d d' : DataAbs P} {A : List Nat}
    (hM : MOk C d A) (hW : WOk C w A) (hF : IF P C w d) (hnone : w = .none → d.ren = none)
    (hw : walAbsCrashG w w') (hd : dataAbsCrash P d d') : NodeInv P ⟨C, w', d', none⟩ := by
  have hren' : d'.ren = none := by
    rcases hd with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  exact NodeInv_of_slices (MOk_crash hM hd) (WOk_crash hW hw)
    (IF_crash hw hd hF hM.1.1 hM.1.2 hnone) (fun k hk => by simp [hren'] at hk)

/-- **A stopped unborn member** (no WAL, or a created WAL whose every read-back state is blank, its sync mark within
it: `wal.Create`'s state, blank `Save`s after it, and every crash of them; ledger 2026-12-11, "K1 reads an all-blank WAL
history as fresh") **satisfies `NodeInv` and recovers fresh** (`bootstrap.go:76-101`). The premises are I-F, I-B of the
received images (at least their index), and no rename in flight. That last one cannot be derived: `NodeInv.renBoot`
forbids a rename at a stopped node with an all-blank WAL, and a crash clears it (`crash_rest`). Used to reconcile the
fresh facade with the image facade. -/
theorem armU_nodeInv {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P}
    (hw : w = .none ∨ ∃ md H m, w = .made md H m ∧ m ≤ H.length ∧ allBlank P H) (hF : IF P C w d)
    (hs : ∀ j D, d.snaps j = some D → Img P C D ∧ j ≤ D.ci) (hren : d.ren = none) :
    NodeInv P ⟨C, w, d, none⟩ ∧ recover P w d = some .fresh := by
  have hH : allBlank P (hist w) := by
    rcases hw with rfl | ⟨md, H, m, rfl, -, hb⟩
    · exact allBlank_nil
    · exact hb
  have hB : ∀ D, durOut P d D → Img P C D := by
    rcases hw with rfl | ⟨md, H, m, rfl, -, hb⟩
    · intro D hD; exact bootStage_img C (preCreate_bootStage (hF D hD))
    · exact hF hb
  refine ⟨{
    wf := fun md' H' m' h => by
      rcases hw with rfl | ⟨md, H, m, rfl, hm, -⟩
      · cases h
      · cases h; exact hm
    iW := fun σ hσ => walOk_blank C (hH σ hσ)
    iB := hB
    iBs := hs
    iS := fun σ hσ j hj => by
      have : j = 0 := (hH σ hσ).2.2.2.1 j hj
      subst this; exact dbOK_zero d
    iF := hF
    born := fun h => absurd hH h
    renI := fun k hk => by simp [hren] at hk
    renBoot := fun _ k hk => by simp [hren] at hk
    runI := fun r hr => by cases hr }, ?_⟩
  rcases hw with rfl | ⟨md, H, m, rfl, -, hb⟩
  · rfl
  · simp [recover, hb]

/-! ## The joint data/WAL slice: received images below the WAL's durable commit (I-S) -/

/-- **The WAL has a synced record** (I-W; ledger 2026-12-11, route (i), 7eba5dbb8d): its sync mark is at least 1. D13
renames after the durable read (`bootstrap.go:527`), D14 after `notifyc` (raft's Ready synced, `raft.go:291`). -/
def walSyncedPos (w : WalAbsG P.Md (RS P)) : Prop := ∃ md H m, w = .made md H m ∧ 1 ≤ m

/-- **The data/WAL joint slice** (I-S; ledgers 2026-12-11 "K1 joint slice `WDOk`", its route (i) amendment 7eba5dbb8d
and amendment 3's G2, 417e3883d6): a received image is renamed into place only once the WAL's durable commit covers it. At a
restart, `RecoverSnapshotBackend` renames the WAL's snapshot `k`, chosen by `wal.ValidSnapshotEntries` among those at
most the last durable hard state's commit (`bootstrap.go:527`, `wal.go:1122-1130`); at a live install, `applySnapshot`
renames only after `<-apply.notifyc`, once raft's Ready carrying the snapshot and a commit `≥ k` is synced
(`raft.go:291`). So:
- a rename in flight (`ren = some k`) is of an image whose index is `k` (the sender's certificate pins its
  `consistent_index` to the message's index, `snapshot_merge.go:38-41`), `k` is at most the WAL's durable commit, and
  the WAL has a synced record if `k > 0`;
- when `d.prov = some j`, `db` holds the received image renamed at `j`, not committed over since: its index is `j`,
  `j` is at most the WAL's durable commit, and the WAL has a synced record if `j > 0` (a commit lower bound `j > 0` is
  issued only after a `Sync`; at `0` `walDurCommitGe` is trivial; ledger amendment 3, 417e3883d6).

Nothing is said of a `db` the payload committed (`prov = none`): etcd's apply runs concurrently with the WAL's `Save`
(`raft.go` sends on `applyc` before `storage.Save`), so its index can exceed the durable commit; the restart reads the
raft-term key for it. -/
def WDOk (w : WalAbsG P.Md (RS P)) (d : DataAbs P) : Prop :=
  (∀ k, d.ren = some k → walDurCommitGe w k ∧ (0 < k → walSyncedPos w) ∧ ∀ D, d.snaps k = some D → D.ci = k) ∧
  ∀ j, d.prov = some j → walDurCommitGe w j ∧ (0 < j → walSyncedPos w) ∧ ∃ D, d.db = some D ∧ D.ci = j

/-- A crash keeps the WAL's durable commit lower bounds (a prefix at least the synced one survives). -/
theorem walDurCommitGe_crashK {w w' : WalAbsG P.Md (RS P)} {j : Nat} (h : walDurCommitGe w j)
    (hw : walAbsCrashG w w') : walDurCommitGe w' j := by
  rcases w with _ | ⟨md, H, m⟩
  · cases hw; intro md H m h; cases h
  · obtain ⟨n, hmn, hn, rfl⟩ := hw
    intro md' H' m' he i hi hle
    cases he
    have hi' : i < H.length := by simp at hi; omega
    have := h md H m rfl i hi' (by omega)
    simpa [List.getElem_take] using this

/-- A crash keeps a synced record (the kept prefix is at least the synced one, and synced). -/
theorem walSyncedPos_crash {w w' : WalAbsG P.Md (RS P)} (h : walSyncedPos w) (hw : walAbsCrashG w w') :
    walSyncedPos w' := by
  obtain ⟨md, H, m, rfl, hm⟩ := h
  obtain ⟨n, hmn, -, rfl⟩ := hw
  exact ⟨md, _, n, rfl, by omega⟩

/-- No synced record in a WAL with no record (`NodeInv.wf`'s `m ≤ |H|`). -/
theorem not_walSyncedPos_of_nil {w : WalAbsG P.Md (RS P)} (hwf : ∀ md H m, w = .made md H m → m ≤ H.length)
    (hH : hist w = []) : ¬ walSyncedPos w := by
  rintro ⟨md, H, m, rfl, hm⟩
  have := hwf md H m rfl
  simp [hist] at hH; subst hH; simp at this; omega

/-- **An append after the last read keeps the durable commit's lower bounds** (amendment 3's G1: the appended read's
commit is at least the last one's; raft never lowers its commit), at a synced mark `m ≥ 1` within the history when
`j > 0`. -/
theorem walDurCommitGe_append {md : P.Md} {H : List (RS P)} {m m' : Nat} {σ : RS P} {j : Nat}
    (h : walDurCommitGe (.made md H m) j) (h1 : 0 < j → 1 ≤ m) (hmH : m ≤ H.length) (hm' : m ≤ m')
    (hmono : ∀ τ, H.getLast? = some τ → τ.commit ≤ σ.commit) : walDurCommitGe (.made md (H ++ [σ]) m') j := by
  intro md' H' m'' he i hi hle
  cases he
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Nat.zero_le _
  have h1 := h1 hj0
  by_cases hiH : i < H.length
  · rw [List.getElem_append_left hiH]; exact h md H m rfl i hiH (by omega)
  · have hi' : i = H.length := by simp at hi; omega
    subst hi'
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have hlt : H.length - 1 < H.length := by omega
    have hj := h md H m rfl (H.length - 1) hlt (by omega)
    have hl : H.getLast? = some (H[H.length - 1]'hlt) := by
      rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem hlt
    exact Nat.le_trans hj (hmono _ hl)

/-- `wal.Sync` keeps the durable commit's lower bounds (only the last read is constrained now, and it was). -/
theorem walDurCommitGe_sync {md : P.Md} {H : List (RS P)} {m : Nat} {j : Nat}
    (h : walDurCommitGe (.made md H m) j) (hmH : m ≤ H.length) : walDurCommitGe (.made md H H.length) j := by
  intro md' H' m' he i hi hle
  cases he
  exact h md H m rfl i hi (by omega)

/-- **Crash, the joint slice** (`step_inv`'s `crash` case): the provenance is the crash's own choice
(`dataAbsCrash`): kept with `db`, `none` for the pending commit's data, `some k` for the renamed image. -/
theorem WDOk_crash {w w' : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (h : WDOk w d)
    (hw : walAbsCrashG w w') (hd : dataAbsCrash P d d') : WDOk w' d' := by
  obtain ⟨hR, hr⟩ := h
  rcases hd with rfl | ⟨D, -, rfl⟩ | ⟨k, D, hk, hD, rfl⟩
  · refine ⟨fun k hk => by simp at hk, fun j hj => ?_⟩
    obtain ⟨a, b, c⟩ := hr j hj
    exact ⟨walDurCommitGe_crashK a hw, fun h0 => walSyncedPos_crash (b h0) hw, c⟩
  · exact ⟨fun k hk => by simp at hk, fun j hj => by simp at hj⟩
  · refine ⟨fun k' hk' => by simp at hk', fun j hj => ?_⟩
    simp only [Option.some.injEq] at hj; subst hj
    obtain ⟨a, b, c⟩ := hR k hk
    exact ⟨walDurCommitGe_crashK a hw, fun h0 => walSyncedPos_crash (b h0) hw, D, rfl, c D hD⟩

/-- **Install, the rename** (`step_inv`'s `installStart` and `bootRecoverSnap` cases): the renamed image is at its
index, the WAL's durable commit covers it and the WAL has a synced record (D14: the Ready synced at `notifyc`; D13:
`ValidSnapshotEntries`; amendments 2 and 3). -/
theorem WDOk_renameStart {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {k : Nat} (h : WDOk w d)
    (hk : walDurCommitGe w k) (hsy : 0 < k → walSyncedPos w) (hD : ∀ D, d.snaps k = some D → D.ci = k) :
    WDOk w { d with ren := some k } :=
  ⟨fun k' hk' => by cases hk'; exact ⟨hk, hsy, hD⟩, h.2⟩

/-- **Install, the directory fsync** (`step_inv`'s `installDone` and `bootRenameDone` cases): `db` is now the received
image renamed at `j` (`renamed`'s `prov := some j`). -/
theorem WDOk_renameDone {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {j : Nat} {D : Data P}
    (h : WDOk w d) (hren : d.ren = some j) (hD : d.snaps j = some D) : WDOk w (renamed d j D) := by
  obtain ⟨a, b, c⟩ := h.1 j hren
  refine ⟨fun k hk => by simp [renamed] at hk, fun j' hj' => ?_⟩
  simp only [renamed, Option.some.injEq] at hj'; subst hj'
  exact ⟨a, b, D, rfl, c D hD⟩

/-- **A step that replaces `db` by the payload's or removes it** (`step_inv`'s `commitSync` and `removeBackend` cases):
`prov := none`. The rename's row is kept when `ren` and `snaps` are. -/
theorem WDOk_payload {w : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (h : WDOk w d)
    (hren : d'.ren = d.ren) (hs : d'.snaps = d.snaps) (hp : d'.prov = none) : WDOk w d' :=
  ⟨fun k hk => by rw [hren] at hk; rw [hs]; exact h.1 k hk, fun j hj => by rw [hp] at hj; cases hj⟩

/-- **A step that leaves `db`, its provenance, `ren` and the renamed image alone** (`step_inv`'s `commitWrite`,
`bootCommit`, `receiveSnap` at another index, `release` of another index, the WAL's steps), with the WAL's lower bounds
and its synced record kept. -/
theorem WDOk_frame {w w' : WalAbsG P.Md (RS P)} {d d' : DataAbs P} (h : WDOk w d)
    (hwk : ∀ j, walDurCommitGe w j → (0 < j → walSyncedPos w) → walDurCommitGe w' j)
    (hws : walSyncedPos w → walSyncedPos w') (hdb : d'.db = d.db) (hp : d'.prov = d.prov) (hren : d'.ren = d.ren)
    (hs : ∀ k, d.ren = some k → d'.snaps k = d.snaps k) : WDOk w' d' := by
  refine ⟨fun k hk => ?_, fun j hj => ?_⟩
  · rw [hren] at hk
    obtain ⟨a, b, c⟩ := h.1 k hk
    exact ⟨hwk k a b, fun h0 => hws (b h0), fun D hD => c D (by rw [← hs k hk]; exact hD)⟩
  · rw [hp] at hj
    obtain ⟨a, b, c⟩ := h.2 j hj
    exact ⟨hwk j a b, fun h0 => hws (b h0), by rw [hdb]; exact c⟩

end slices

end Perennial.EtcdGrove.Skel.Model
