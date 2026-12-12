/-
**Snapshot-track data-store transitions (D62, D63, D64, D80) and live removal gate** (I-S, I-B, I-N;
v6 snapshot track, #92 7656194727, 7656423597, 7658242303). Lean-first side module (no existing spec edited).

Connects `SnapDirEntryDir` (`snapDirBodyE`), `DataBorn` (`bornFloor`, `dsKBF`), and `MemberR`
(`armR_serve`, `refreeze_law`, `renStart_law`, `renDone_law`, `recv_law`, `release_law`):
1. **Concrete `DA` transitions and `dataAOfR` (`αd`) commutation lemmas**:
   - D62 (`daRefreeze`): `ForceCommit` / own-snapshot `KV().Commit()` / `Close` refreeze (`refreezePre_of_da`),
     plus `bornFloor_refreeze` advancing `γf` to `metaIdx V` and minting `monoNatLbOwn γf j`.
   - D63 (`daRenStart`, `daRenDone`): `OpenSnapshotBackend` rename start and directory fsync
     (`renStartPre_of_da`, `renDonePre_of_da`), plus `bornFloor_renDone` advancing `γf` to `metaIdx Ds`.
   - D64 (`daRecv`, `daRelease`): `SaveDBFrom` receive (`recvPre_of_da`) and `ReleaseSnapDBs` release
     (`releasePre_of_da`).
2. **Live removal gate `bornRmLive`** (replaces `DataBorn:967-1044`'s zero-half refutation):
   `bornRmLive γf WLb k := ⌜0 < uint.nat k⌝ ∗ □ WLb (uint.nat k) ∗ monoNatLbOwn γf (uint.nat k)`.
   - `bornRmLive_to_bornRmD`: against `bornFloor γf Dl Dn`, proves `bornRmD { d with db := some D' } k`
     for either crash outcome `D' ∈ {Dl, Dn}` without forbidding `Release`.
   - `bornRmLive_to_srvSnapSd`: right disjunct of `bkImage.srvSnapSd c.γsd γf k` for `Release` racing `fsyncDir`.
3. **End-to-end `armR_serve` wrappers** (`serve_refreeze`, `serve_renStart`, `serve_renDone`,
   `serve_recv`, `serve_release`) instantiating `MemberR.armR_serve` directly on `DA`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirEntryDir

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend snapEntry
open Perennial.EtcdGrove.Skel.Model (Img durOut snapsHas setSnap releaseSnaps renamed eraseSnap)

/-! ### Part 1: Concrete `DA` transitions and K1 `αd` (`dataAOfR`) commutation -/

section pure
variable [GooseExts]

/-- **Concrete `DA` refreeze** (I-B, I-S, D62): sets `db := some V, pend := none`, keeping `snaps`,
`ren`, `prov`. Used at own-snapshot `KV().Commit()` / `ForceCommit` and `Close`. -/
def daRefreeze (V : backend.Data) (d : DA) : DA :=
  { d with db := some V, pend := none }

/-- **Concrete `DA` rename start** (I-S, I-N, D63): sets `ren := some j` at `os.Rename(<j>.snap.db, db)`. -/
def daRenStart (j : Nat) (d : DA) : DA :=
  { d with ren := some j }

/-- **Concrete `DA` rename done** (I-S, D63): sets `db := some Ds, pend := none, snaps := d.snaps.delete j,
ren := none, prov := some j` at `syncDir` after `os.Rename`. -/
def daRenDone (j : Nat) (Ds : backend.Data) (d : DA) : DA :=
  { db := some Ds, pend := none, snaps := d.snaps.delete j, ren := none, prov := some j }

/-- **Concrete `DA` receive** (I-S, D64): records received snapshot `(j, V)` in `d.snaps`. -/
def daRecv (j : Nat) (V : backend.Data) (d : DA) : DA :=
  { d with snaps := d.snaps.insert j V }

/-- **Concrete `DA` release filter** (I-S, I-N, D64): drops all snapshot entries with key `< j0`. -/
def daReleaseSnaps (m : GMap Nat backend.Data) (j0 : Nat) : GMap Nat backend.Data :=
  GMap.filter (fun k _ => decide (j0 ≤ k)) m

theorem daReleaseSnaps_lookup (m : GMap Nat backend.Data) (j0 k : Nat) :
    (daReleaseSnaps m j0).lookup k = if k < j0 then none else m.lookup k := by
  unfold daReleaseSnaps
  change (GMap.filter (fun k _ => decide (j0 ≤ k)) m) !! k = _
  rw [GMap.lookup_filter]
  cases hm : m !! k with
  | none =>
    simp
  | some v =>
    have hm' : m.lookup k = some v := hm
    by_cases hlt : k < j0
    · have hge : ¬ (j0 ≤ k) := by omega
      simp [hlt, hge]
    · have hge : j0 ≤ k := by omega
      simp [hlt, hge]

/-- **Concrete `DA` release** (I-S, I-N, D64): removes all `<k>.snap.db` entries with `k < j0`. -/
def daRelease (j0 : Nat) (d : DA) : DA :=
  { d with snaps := daReleaseSnaps d.snaps j0 }

variable {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)

/-- **D62 commutation**: `dataAOfR` commutes with `daRefreeze`. -/
theorem dataAOfR_refreeze (V : backend.Data) (d : DA) :
    dataAOfR (confAt := confAt) confOf (daRefreeze V d) =
      { dataAOfR (confAt := confAt) confOf d with db := some (dataOfR confOf V), pend := none } := rfl

/-- **D63 start commutation**: `dataAOfR` commutes with `daRenStart`. -/
theorem dataAOfR_renStart (j : Nat) (d : DA) :
    dataAOfR (confAt := confAt) confOf (daRenStart j d) =
      { dataAOfR (confAt := confAt) confOf d with ren := some j } := rfl

/-- **D63 done commutation**: `dataAOfR` commutes with `daRenDone`. -/
theorem dataAOfR_renDone (j : Nat) (Ds : backend.Data) (d : DA) :
    dataAOfR (confAt := confAt) confOf (daRenDone j Ds d) =
      Skel.Model.renamed (dataAOfR (confAt := confAt) confOf d) j (dataOfR confOf Ds) := by
  unfold dataAOfR daRenDone Skel.Model.renamed eraseSnap
  simp only [Option.map_some, Option.map_none]
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Ne.symm hkj]

/-- **D64 receive commutation**: `dataAOfR` commutes with `daRecv`. -/
theorem dataAOfR_recv (j : Nat) (V : backend.Data) (d : DA) :
    dataAOfR (confAt := confAt) confOf (daRecv j V d) =
      { dataAOfR (confAt := confAt) confOf d with
        snaps := setSnap (dataAOfR (confAt := confAt) confOf d).snaps j (dataOfR confOf V) } := by
  unfold dataAOfR daRecv setSnap
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [GMap.lookup_insert_eq_iff]
  · simp [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkj), hkj]

/-- **D64 release commutation**: `dataAOfR` commutes with `daRelease`. -/
theorem dataAOfR_release (j0 : Nat) (d : DA) :
    dataAOfR (confAt := confAt) confOf (daRelease j0 d) =
      { dataAOfR (confAt := confAt) confOf d with
        snaps := releaseSnaps (dataAOfR (confAt := confAt) confOf d).snaps j0 } := by
  unfold dataAOfR daRelease releaseSnaps
  congr 1
  funext k
  rw [daReleaseSnaps_lookup]
  by_cases hlt : k < j0
  · simp [hlt]
  · simp [hlt]

/-- **D62 precondition helper**: discharges `MemberR.refreezePre` from concrete `DA` facts. -/
theorem refreezePre_of_da {GF : BundledGFunctors} (K : SkelK GF)
    (hP : K.P = skelPB Conf confAt) (hα : ∀ d, K.αd d = hP ▸ dataAOfR (confAt := confAt) confOf d)
    (C1 : List K.P.Ent) (j : Nat) (V : backend.Data) (d : DA)
    (hImg : Img K.P C1 (hP ▸ dataOfR confOf V))
    (hdb : ∀ D0, d.db = some D0 → uint.nat (metaIdx D0) ≤ uint.nat (metaIdx V))
    (hp : d.pend = none) (hren : d.ren = none) (hj : j ≤ uint.nat (metaIdx V)) :
    refreezePre K C1 j (hP ▸ dataOfR confOf V) (daRefreeze V) d := by
  rcases K with ⟨P, αw, αd, Clb, hClb, hClbT⟩
  dsimp only at hP hα C1 hImg ⊢
  subst hP
  unfold refreezePre; dsimp only at hα hImg ⊢
  refine ⟨by rw [hα, hα, dataAOfR_refreeze], hImg, ?_, by rw [hα]; exact hren, hj⟩
  intro D0 hD0
  rw [hα] at hD0
  rcases hD0 with h | h
  · simp only [dataAOfR_db, Option.map_eq_some_iff] at h
    obtain ⟨D1, hD1, rfl⟩ := h
    exact hdb D1 hD1
  · simp only [dataAOfR_pend, hp, Option.map_none] at h
    cases h

/-- **D63 rename-start precondition helper**: discharges `MemberR.renStartPre` from concrete `DA` facts. -/
theorem renStartPre_of_da {GF : BundledGFunctors} (K : SkelK GF)
    (hP : K.P = skelPB Conf confAt) (hα : ∀ d, K.αd d = hP ▸ dataAOfR (confAt := confAt) confOf d)
    (j : Nat) (Ds : backend.Data) (d : DA)
    (hsn : d.snaps.lookup j = some Ds)
    (hdb : ∀ D0, d.db = some D0 → uint.nat (metaIdx D0) < j)
    (hp : d.pend = none) :
    renStartPre K j (daRenStart j) d := by
  rcases K with ⟨P, αw, αd, Clb, hClb, hClbT⟩
  dsimp only at hP hα ⊢
  subst hP
  unfold renStartPre; dsimp only at hα ⊢
  refine ⟨by rw [hα, hα, dataAOfR_renStart], ⟨dataOfR confOf Ds, by rw [hα]; simp [hsn]⟩, ?_⟩
  intro D0 hD0
  rw [hα] at hD0
  rcases hD0 with h | h
  · simp only [dataAOfR_db, Option.map_eq_some_iff] at h
    obtain ⟨D1, hD1, rfl⟩ := h
    exact hdb D1 hD1
  · simp only [dataAOfR_pend, hp, Option.map_none] at h
    cases h

/-- **D63 rename-done precondition helper**: discharges `MemberR.renDonePre` from concrete `DA` facts. -/
theorem renDonePre_of_da {GF : BundledGFunctors} (K : SkelK GF)
    (hP : K.P = skelPB Conf confAt) (hα : ∀ d, K.αd d = hP ▸ dataAOfR (confAt := confAt) confOf d)
    (j : Nat) (Ds : backend.Data) (d : DA)
    (hren : d.ren = some j) (hsn : d.snaps.lookup j = some Ds) :
    renDonePre K j (daRenDone j Ds) d := by
  rcases K with ⟨P, αw, αd, Clb, hClb, hClbT⟩
  dsimp only at hP hα ⊢
  subst hP
  unfold renDonePre; dsimp only at hα ⊢
  exact ⟨dataOfR confOf Ds, by rw [hα]; exact hren, by rw [hα]; simp [hsn],
    by rw [hα, hα, dataAOfR_renDone]⟩

/-- **D64 receive precondition helper**: discharges `MemberR.recvPre` from concrete `DA` facts. -/
theorem recvPre_of_da {GF : BundledGFunctors} (K : SkelK GF)
    (hP : K.P = skelPB Conf confAt) (hα : ∀ d, K.αd d = hP ▸ dataAOfR (confAt := confAt) confOf d)
    (C1 : List K.P.Ent) (j : Nat) (V : backend.Data) (d : DA)
    (hImg : Img K.P C1 (hP ▸ dataOfR confOf V)) (hj : j ≤ uint.nat (metaIdx V)) :
    recvPre K C1 j (hP ▸ dataOfR confOf V) (daRecv j V) d := by
  rcases K with ⟨P, αw, αd, Clb, hClb, hClbT⟩
  dsimp only at hP hα C1 hImg ⊢
  subst hP
  unfold recvPre; dsimp only at hα hImg ⊢
  exact ⟨by rw [hα, hα, dataAOfR_recv], hImg, hj⟩

/-- **D64 release precondition helper**: discharges `MemberR.releasePre` from concrete `DA` facts. -/
theorem releasePre_of_da {GF : BundledGFunctors} (K : SkelK GF)
    (hP : K.P = skelPB Conf confAt) (hα : ∀ d, K.αd d = hP ▸ dataAOfR (confAt := confAt) confOf d)
    (j0 : Nat) (d : DA)
    (hdb : ∀ D0, d.db = some D0 → j0 ≤ uint.nat (metaIdx D0))
    (hp : d.pend = none) (hren : ∀ k, d.ren = some k → j0 ≤ k) :
    releasePre K j0 (daRelease j0) d := by
  rcases K with ⟨P, αw, αd, Clb, hClb, hClbT⟩
  dsimp only at hP hα ⊢
  subst hP
  unfold releasePre; dsimp only at hα ⊢
  refine ⟨by rw [hα, hα, dataAOfR_release], ?_, by intro k hk; rw [hα] at hk; exact hren k hk⟩
  intro D0 hD0
  rw [hα] at hD0
  rcases hD0 with h | h
  · simp only [dataAOfR_db, Option.map_eq_some_iff] at h
    obtain ⟨D1, hD1, rfl⟩ := h
    exact hdb D1 hD1
  · simp only [dataAOfR_pend, hp, Option.map_none] at h
    cases h

end pure

/-! ### Part 2: Floor transitions (D62, D63) and Live Removal Gate `bornRmLive` (D64, replaces DataBorn:967-1044) -/

section floorAndRm
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Live removal gate** (I-S, I-N, D64; replaces `DataBorn:967-1044`'s zero-half refutation):
a snapshot file `<k>.snap.db` may be unlinked in a live run once `0 < k`, the WAL commits cover `k`
(`□ WLb k`), and the backend's durable floor covers `k` (`monoNatLbOwn γf k`). -/
def bornRmLive (γf : GName) (WLb : Nat → IProp GF) (k : w64) : IProp GF :=
  iprop(⌜0 < uint.nat k⌝ ∗ □ WLb (uint.nat k) ∗ monoNatLbOwn γf (uint.nat k))

instance bornRmLive_persistent (γf : GName) (WLb : Nat → IProp GF) (k : w64) :
    Persistent (bornRmLive (GF := GF) γf WLb k) := by
  unfold bornRmLive; infer_instance

instance bornRmLive_timeless (γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (k : w64) :
    Timeless (bornRmLive (GF := GF) γf WLb k) := by
  unfold bornRmLive; infer_instance

/-- **`bornRmLive` discharges `bornRmD` at crash** (I-S, D64; replaces `DataBorn:967-1044`):
against `bornFloor γf Dl Dn`, any crash outcome `D' ∈ {Dl, Dn}` has `uint.nat k ≤ uint.nat (metaIdx D')`,
yielding `bornRmD { d with db := some D' } k` with zero refutation of `Release`. -/
theorem bornRmLive_to_bornRmD (γf : GName) (WLb : Nat → IProp GF) (d : DA)
    (Dl Dn D' : backend.Data) (k : w64) (hD' : D' = Dl ∨ D' = Dn) :
    bornFloor (GF := GF) γf Dl Dn ∗ bornRmLive γf WLb k ⊢
      bornFloor γf Dl Dn ∗ bornRmD { d with db := some D' } k ∗ □ WLb (uint.nat k) := by
  iintro ⟨Hfl, Hrm⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Hauth, %hf⟩
  iunfold bornRmLive at Hrm
  icases Hrm with ⟨%hk0, #Hwlb, #Hlb⟩
  ihave %hle := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Hauth Hlb
  have hkd : uint.nat k ≤ uint.nat (metaIdx D') := by
    have hkf : uint.nat k ≤ f := hle.2
    rcases hD' with rfl | rfl <;> omega
  iframe Hwlb
  isplitl [Hauth]
  · iunfold bornFloor; iexists f; iframe Hauth; ipureintro; exact hf
  · iunfold bornRmD; ipureintro; intro D0 hD0; simp at hD0; subst hD0; exact hkd

/-- **`bornRmLive` implies `bkImage.srvSnapSd`'s floor disjunct** (I-S, D64):
when a racing `ReleaseSnapDBs` unlinks `<k>.snap.db` before `SaveDBFrom`'s `fsyncDir(sd)`,
`bornRmLive` directly produces `bkImage.srvSnapSd γd γf k`. -/
theorem bornRmLive_to_srvSnapSd (γd γf : GName) (WLb : Nat → IProp GF) (k : w64) :
    bornRmLive (GF := GF) γf WLb k ⊢ bkImage.srvSnapSd γd γf k := by
  unfold bornRmLive bkImage.srvSnapSd
  iintro ⟨-, -, Hlb⟩
  iright; iexact Hlb

/-- **D62 floor raise at refreeze (`ForceCommit` / own-snapshot `KV().Commit()` / `Close`)** (I-S, I-B):
once the committed data `V` is durable (`Dl = Dn = V`), advances `bornFloor γf` to `uint.nat (metaIdx V)`
and mints `monoNatLbOwn γf j` for every `j ≤ uint.nat (metaIdx V)`. -/
theorem bornFloor_refreeze (γf : GName) (V : backend.Data) (j : Nat)
    (hj : j ≤ uint.nat (metaIdx V)) :
    bornFloor (GF := GF) γf V V ⊢ |==> (bornFloor γf V V ∗ monoNatLbOwn γf j) := by
  unfold bornFloor
  iintro ⟨%f, Hauth, %hf⟩
  imod mono_nat_own_update (uint.nat (metaIdx V)) hf.1 $$ Hauth with ⟨Hauth, #Hlb⟩
  imodintro
  isplitl [Hauth]
  · iexists uint.nat (metaIdx V); iframe Hauth; ipureintro; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · iapply monoNatLbOwn_le j hj $$ Hlb

/-- **D63 floor advance at `OpenSnapshotBackend`'s `syncDir` (`renDone`)** (I-S, I-B):
once `<j>.snap.db` (data `Ds`, with `metaIdx Dn ≤ metaIdx Ds`) is durably renamed over `db`,
advances `bornFloor γf Dl Dn` to `bornFloor γf Ds Ds` and mints `monoNatLbOwn γf (uint.nat (metaIdx Ds))`. -/
theorem bornFloor_renDone (γf : GName) (Dl Dn Ds : backend.Data)
    (hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx Ds)) :
    bornFloor (GF := GF) γf Dl Dn ⊢ |==> (bornFloor γf Ds Ds ∗ monoNatLbOwn γf (uint.nat (metaIdx Ds))) := by
  unfold bornFloor
  iintro ⟨%f, Hauth, %hf⟩
  have hfs : f ≤ uint.nat (metaIdx Ds) := Nat.le_trans hf.2 hle
  imod mono_nat_own_update (uint.nat (metaIdx Ds)) hfs $$ Hauth with ⟨Hauth, #Hlb⟩
  imodintro
  iframe Hlb
  iexists uint.nat (metaIdx Ds)
  iframe Hauth
  ipureintro; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **D64 live `Release` gate constructor** (I-S, I-N): from `0 < uint.nat k`, `□ WLb (uint.nat k)`,
and a floor lower bound `monoNatLbOwn γf j0` with `uint.nat k ≤ j0` (as after `bornFloor_refreeze`
or `bornFloor_renDone`), produces `bornRmLive γf WLb k`. -/
theorem bornRmLive_of_floor (γf : GName) (WLb : Nat → IProp GF) (j0 : Nat) (k : w64)
    (hk0 : 0 < uint.nat k) (hle : uint.nat k ≤ j0) :
    □ WLb (uint.nat k) ∗ monoNatLbOwn (GF := GF) γf j0 ⊢ bornRmLive γf WLb k := by
  unfold bornRmLive
  iintro ⟨#Hw, #Hlb⟩
  iframe Hw
  isplitr; · ipureintro; exact hk0
  iapply monoNatLbOwn_le (uint.nat k) hle $$ Hlb

end floorAndRm

/-! ### Part 3: End-to-end `armR_serve` wrappers for D62, D63, D64 -/

section serveOps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (K : SkelK GF) [hCP : ∀ C, Persistent (K.Clb C)] [hCT : ∀ C, Timeless (K.Clb C)]

/-- **D62 served step (`refreeze`)**: wraps `MemberR.armR_serve` with `refreeze_law` on `daRefreeze V`. -/
theorem serve_refreeze (hcmp : Clb_cmp.law K.P K.Clb) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (j k : Nat) (V : backend.Data) (Vm : Skel.Model.Data K.P)
    (C1 : List K.P.Ent) (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ snapAvailR γa k -∗ K.Clb C1 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => iprop(⌜refreezePre K C1 j Vm (daRefreeze V) d⌝ ∗
          dataAbsU (GF := GF) γd (1 : Qp).half (daRefreeze V d)))
        (fun _ _ => snapAvailR (GF := GF) γa j) M :=
  armR_serve K hcmp RH WH RU FU cl id γw γd γc γt γa (daRefreeze V)
    (refreezePre K C1 j Vm (daRefreeze V)) j k C1 (refreeze_law K C1 j k Vm (daRefreeze V)) M hN

/-- **D63 served step (`renStart`)**: wraps `MemberR.armR_serve` with `renStart_law` on `daRenStart j`. -/
theorem serve_renStart (hcmp : Clb_cmp.law K.P K.Clb) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (j k : Nat) (C1 : List K.P.Ent) (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ snapAvailR γa k -∗ K.Clb C1 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => iprop(⌜renStartPre K j (daRenStart j) d⌝ ∗
          dataAbsU (GF := GF) γd (1 : Qp).half (daRenStart j d)))
        (fun _ _ => snapAvailR (GF := GF) γa k) M :=
  armR_serve K hcmp RH WH RU FU cl id γw γd γc γt γa (daRenStart j)
    (renStartPre K j (daRenStart j)) k k C1 (renStart_law K C1 j k (daRenStart j)) M hN

/-- **D63 served step (`renDone`)**: wraps `MemberR.armR_serve` with `renDone_law` on `daRenDone j Ds`. -/
theorem serve_renDone (hcmp : Clb_cmp.law K.P K.Clb) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (j k : Nat) (Ds : backend.Data) (C1 : List K.P.Ent)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ snapAvailR γa k -∗ K.Clb C1 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => iprop(⌜renDonePre K j (daRenDone j Ds) d⌝ ∗
          dataAbsU (GF := GF) γd (1 : Qp).half (daRenDone j Ds d)))
        (fun _ _ => snapAvailR (GF := GF) γa k) M :=
  armR_serve K hcmp RH WH RU FU cl id γw γd γc γt γa (daRenDone j Ds)
    (renDonePre K j (daRenDone j Ds)) k k C1 (renDone_law K C1 j k (daRenDone j Ds)) M hN

/-- **D64 served step (`recv`)**: wraps `MemberR.armR_serve` with `recv_law` on `daRecv j V`. -/
theorem serve_recv (hcmp : Clb_cmp.law K.P K.Clb) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (j k : Nat) (V : backend.Data) (Vm : Skel.Model.Data K.P)
    (C1 : List K.P.Ent) (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ snapAvailR γa k -∗ K.Clb C1 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => iprop(⌜recvPre K C1 j Vm (daRecv j V) d⌝ ∗
          dataAbsU (GF := GF) γd (1 : Qp).half (daRecv j V d)))
        (fun _ _ => snapAvailR (GF := GF) γa j) M :=
  armR_serve K hcmp RH WH RU FU cl id γw γd γc γt γa (daRecv j V)
    (recvPre K C1 j Vm (daRecv j V)) j k C1 (recv_law K C1 j k Vm (daRecv j V)) M hN

/-- **D64 served step (`release`)**: wraps `MemberR.armR_serve` with `release_law` on `daRelease j0`. -/
theorem serve_release (hcmp : Clb_cmp.law K.P K.Clb) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (j0 k : Nat) (C1 : List K.P.Ent) (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ snapAvailR γa k -∗ K.Clb C1 -∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d : DA => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => iprop(⌜releasePre K j0 (daRelease j0) d⌝ ∗
          dataAbsU (GF := GF) γd (1 : Qp).half (daRelease j0 d)))
        (fun _ _ => snapAvailR (GF := GF) γa k) M :=
  armR_serve K hcmp RH WH RU FU cl id γw γd γc γt γa (daRelease j0)
    (releasePre K j0 (daRelease j0)) k k C1 (release_law K C1 j0 k (daRelease j0)) M hN

end serveOps

end Skel
end etcd_dist
end EtcdGrove
end Perennial
