/-
**Snapshot-track data-store transitions (D62, D63, D64, D80) and live removal gate** (I-S, I-B, I-N;
v6 snapshot track, #92 7656194727, 7656423597, 7658242303). Lean-first side module (no existing spec edited).

Connects `SnapDirEntryDir` (`snapDirBodyE`), `DataBorn` (`bornFloor`, `dsKBF`), and `MemberR`
(`armR_serve`, `refreeze_law`, `renStart_law`, `renDone_law`, `recv_law`, `release_law`):
1. **Concrete `DA` transitions and `dataAOf` (`αd`, `skel/Maps.lean`) commutation lemmas** (integrator round 4: ported
   from the retired `MapsR.dataAOfR` to the skeleton's view `skelK cl`):
   - D62 (`daRefreeze`): `ForceCommit` / own-snapshot `KV().Commit()` / `Close` refreeze (`refreezePre_of_da`),
     plus `bornFloor_refreeze` advancing `γf` to `metaIdx V` and minting `monoNatLbOwn γf j`.
   - D63 (`daRenStart`, `daRenDone`): `OpenSnapshotBackend` rename start and directory fsync
     (`renStartPre_of_da`, `renDonePre_of_da`), plus `bornFloor_renDone` advancing `γf` to `metaIdx Ds`.
   - D64 (`daRecv`, `daRelease`): `SaveDBFrom` receive (`recvPre_of_da`) and `ReleaseSnapDBs` release
     (`releasePre_of_da`).
2. **The live removal law and the receipt row** (integrator round 4: one owner each, the data store's `rmLiveB`
   (`DataURestW`) and `recRowB` (`DataBorn`, ledger 87151a29347), replacing this module's `bornRmLive`/`bornRmD`):
   - `rmLiveB_floor_le`: against `bornFloor γf Dl Dn`, either crash outcome's stored index covers the removed `k`.
   - `rmLiveB_to_srvSnapSd`, `srvSnapSd_of_rec`: `srvSnapSd`'s two disjuncts (below the floor; recorded and saved).
   - `recRowB_da*`: the receipt row across each transition (`recRowB_record` at the receive,
     `recRowB_release` at the rename's completion and the release).
3. **End-to-end `armR_serve` wrappers** (`serve_refreeze`, `serve_renStart`, `serve_renDone`,
   `serve_recv`, `serve_release`) instantiating `MemberR.armR_serve` directly on `DA`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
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

/-! ### Part 1: Concrete `DA` transitions and K1 `αd` (`dataAOf`) commutation -/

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

/-- **D62 commutation**: `dataAOf` commutes with `daRefreeze`. -/
theorem dataAOf_refreeze (V : backend.Data) (d : DA) :
    dataAOf (daRefreeze V d) = { dataAOf d with db := some (dataOf V), pend := none } := rfl

/-- **D63 start commutation**: `dataAOf` commutes with `daRenStart`. -/
theorem dataAOf_renStart (j : Nat) (d : DA) :
    dataAOf (daRenStart j d) = { dataAOf d with ren := some j } := rfl

/-- **D63 done commutation**: `dataAOf` commutes with `daRenDone`. -/
theorem dataAOf_renDone (j : Nat) (Ds : backend.Data) (d : DA) :
    dataAOf (daRenDone j Ds d) = Skel.Model.renamed (dataAOf d) j (dataOf Ds) := by
  unfold dataAOf daRenDone Skel.Model.renamed eraseSnap
  simp only [Option.map_some, Option.map_none]
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Ne.symm hkj]

/-- **D64 receive commutation**: `dataAOf` commutes with `daRecv`. -/
theorem dataAOf_recv (j : Nat) (V : backend.Data) (d : DA) :
    dataAOf (daRecv j V d) = { dataAOf d with snaps := setSnap (dataAOf d).snaps j (dataOf V) } := by
  unfold dataAOf daRecv setSnap
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [GMap.lookup_insert_eq_iff]
  · simp [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm hkj), hkj]

/-- **D64 release commutation**: `dataAOf` commutes with `daRelease`. -/
theorem dataAOf_release (j0 : Nat) (d : DA) :
    dataAOf (daRelease j0 d) = { dataAOf d with snaps := releaseSnaps (dataAOf d).snaps j0 } := by
  unfold dataAOf daRelease releaseSnaps
  congr 1
  funext k
  rw [daReleaseSnaps_lookup]
  by_cases hlt : k < j0
  · simp [hlt]
  · simp [hlt]

/-- The backends `dataAOf` holds, by their stored index (`durOut_dataAOf`). -/
theorem durOut_dataAOf_ci {d : DA} {D : Skel.Model.Data skelP} (h : Skel.Model.durOut skelP (dataAOf d) D) :
    ∃ D0, (d.db = some D0 ∨ d.pend = some D0) ∧ D.ci = uint.nat (metaIdx D0) := by
  obtain ⟨D0, h0, rfl⟩ := durOut_dataAOf.mp h
  exact ⟨D0, h0, rfl⟩

end pure

/-! ### Part 1b: the `MemberR` preconditions at the skeleton's view `skelK cl` -/

section preK
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **D62 precondition helper**: discharges `MemberR.refreezePre` at `skelK cl` from concrete `DA` facts. -/
theorem refreezePre_of_da (cl : Cluster) (C1 : List LogEntry) (j : Nat) (V : backend.Data) (d : DA)
    (hImg : Img skelP C1 (dataOf V))
    (hdb : ∀ D0, d.db = some D0 → uint.nat (metaIdx D0) ≤ uint.nat (metaIdx V))
    (hp : d.pend = none) (hren : d.ren = none) (hj : j ≤ uint.nat (metaIdx V)) :
    refreezePre (skelK (GF := GF) cl) C1 j (dataOf V) (daRefreeze V) d := by
  refine ⟨dataAOf_refreeze V d, hImg, ?_, hren, hj⟩
  intro D hD
  obtain ⟨D0, h0, hci⟩ := durOut_dataAOf_ci hD
  rw [hci]
  rcases h0 with h | h
  · exact hdb D0 h
  · rw [hp] at h; cases h

/-- **D63 rename-start precondition helper**: discharges `MemberR.renStartPre` at `skelK cl`. -/
theorem renStartPre_of_da (cl : Cluster) (j : Nat) (Ds : backend.Data) (d : DA)
    (hsn : d.snaps.lookup j = some Ds)
    (hdb : ∀ D0, d.db = some D0 → uint.nat (metaIdx D0) < j)
    (hp : d.pend = none) :
    renStartPre (skelK (GF := GF) cl) j (daRenStart j) d := by
  refine ⟨dataAOf_renStart j d, ⟨dataOf Ds, by simp [skelK_αd, hsn]⟩, ?_⟩
  intro D hD
  obtain ⟨D0, h0, hci⟩ := durOut_dataAOf_ci hD
  rw [hci]
  rcases h0 with h | h
  · exact hdb D0 h
  · rw [hp] at h; cases h

/-- **D63 rename-done precondition helper**: discharges `MemberR.renDonePre` at `skelK cl`. -/
theorem renDonePre_of_da (cl : Cluster) (j : Nat) (Ds : backend.Data) (d : DA)
    (hren : d.ren = some j) (hsn : d.snaps.lookup j = some Ds) :
    renDonePre (skelK (GF := GF) cl) j (daRenDone j Ds) d :=
  ⟨dataOf Ds, hren, by simp [skelK_αd, hsn], dataAOf_renDone j Ds d⟩

/-- **D64 receive precondition helper**: discharges `MemberR.recvPre` at `skelK cl`. -/
theorem recvPre_of_da (cl : Cluster) (C1 : List LogEntry) (j : Nat) (V : backend.Data) (d : DA)
    (hImg : Img skelP C1 (dataOf V)) (hj : j ≤ uint.nat (metaIdx V)) :
    recvPre (skelK (GF := GF) cl) C1 j (dataOf V) (daRecv j V) d :=
  ⟨dataAOf_recv j V d, hImg, hj⟩

/-- **D64 release precondition helper**: discharges `MemberR.releasePre` at `skelK cl`. -/
theorem releasePre_of_da (cl : Cluster) (j0 : Nat) (d : DA)
    (hdb : ∀ D0, d.db = some D0 → j0 ≤ uint.nat (metaIdx D0))
    (hp : d.pend = none) (hren : ∀ k, d.ren = some k → j0 ≤ k) :
    releasePre (skelK (GF := GF) cl) j0 (daRelease j0) d := by
  refine ⟨dataAOf_release j0 d, ?_, hren⟩
  intro D hD
  obtain ⟨D0, h0, hci⟩ := durOut_dataAOf_ci hD
  rw [hci]
  rcases h0 with h | h
  · exact hdb D0 h
  · rw [hp] at h; cases h

end preK

/-! ### Part 2: Floor transitions (D62, D63), the live removal law `rmLiveB` (D64) and the receipt row `recRowB` -/

section floorAndRm
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The live removal law bounds the index by either crash outcome** (I-S, D64): against `bornFloor γf Dl Dn`,
`rmLiveB γf WLb k` (`DataURestW`, the one owner of the live form) gives `uint.nat k ≤ uint.nat (metaIdx D')` for
either outcome `D' ∈ {Dl, Dn}`, without forbidding `Release`. -/
theorem rmLiveB_floor_le (γf : GName) (WLb : Nat → IProp GF) (Dl Dn D' : backend.Data) (k : w64)
    (hD' : D' = Dl ∨ D' = Dn) :
    bornFloor (GF := GF) γf Dl Dn ∗ rmLiveB γf WLb k ⊢
      bornFloor γf Dl Dn ∗ ⌜uint.nat k ≤ uint.nat (metaIdx D')⌝ ∗ □ WLb (rmAt k) := by
  iintro ⟨Hfl, Hrm⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Hauth, %hf⟩
  iunfold rmLiveB at Hrm
  icases Hrm with ⟨#Hwlb, #Hlb⟩
  ihave %hle := floorAuth_lb_valid γf f (uint.nat k) $$ Hauth Hlb
  have hkd : uint.nat k ≤ uint.nat (metaIdx D') := by
    have hkf : uint.nat k ≤ f := hle
    rcases hD' with rfl | rfl <;> omega
  iframe Hwlb
  isplitl [Hauth]
  · iunfold bornFloor; iexists f; iframe Hauth; ipureintro; exact hf
  · ipureintro; exact hkd

/-- **The live removal law gives `srvSnapSd`'s floor disjunct** (I-S, D64; ledger 87151a29347's shape): a released
index (`Release` racing `SaveDBFrom`'s `fsyncDir`) needs no receipt. -/
theorem rmLiveB_to_srvSnapSd (γd γf : GName) (WLb : Nat → IProp GF) (k : w64) :
    rmLiveB (GF := GF) γf WLb k ⊢ bkImage.srvSnapSd γd γf k := by
  iintro H
  ihave #Hlb := rmLiveB_lb γf WLb k $$ H
  unfold bkImage.srvSnapSd
  iright; iexact Hlb

/-- **A recorded and saved index is `srvSnapSd`'s first disjunct** (I-S; ledger 87151a29347). -/
theorem srvSnapSd_of_rec (γd γf : GName) (k : w64) :
    bkImage.snapRecF (GF := GF) γf k ∗ snapSaved γd k ⊢ bkImage.srvSnapSd γd γf k := by
  iintro ⟨Hr, Hs⟩
  unfold bkImage.srvSnapSd
  ileft; iframe Hr Hs

/-- **D62 floor raise at refreeze (`ForceCommit` / own-snapshot `KV().Commit()` / `Close`)** (I-S, I-B):
once the committed data `V` is durable (`Dl = Dn = V`), advances `bornFloor γf` to `uint.nat (metaIdx V)`
and mints `monoNatLbOwn γf j` for every `j ≤ uint.nat (metaIdx V)`. -/
theorem bornFloor_refreeze (γf : GName) (V : backend.Data) (j : Nat)
    (hj : j ≤ uint.nat (metaIdx V)) :
    bornFloor (GF := GF) γf V V ∗ □ (⌜0 < uint.nat (metaIdx V)⌝ → floorNz γf) ⊢
      |==> (bornFloor γf V V ∗ monoNatLbOwn γf j) := by
  unfold bornFloor
  iintro ⟨⟨%f, Hauth, %hf⟩, #Hnz⟩
  imod floorAuth_raise γf f (uint.nat (metaIdx V)) hf.1 $$ Hauth Hnz with ⟨Hauth, #Hlb⟩
  imodintro
  isplitl [Hauth]
  · iexists uint.nat (metaIdx V); iframe Hauth; ipureintro; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · iapply monoNatLbOwn_le j hj $$ Hlb

/-- **D63 floor advance at `OpenSnapshotBackend`'s `syncDir` (`renDone`)** (I-S, I-B):
once `<j>.snap.db` (data `Ds`, with `metaIdx Dn ≤ metaIdx Ds`) is durably renamed over `db`,
advances `bornFloor γf Dl Dn` to `bornFloor γf Ds Ds` and mints `monoNatLbOwn γf (uint.nat (metaIdx Ds))`. -/
theorem bornFloor_renDone (γf : GName) (Dl Dn Ds : backend.Data)
    (hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx Ds)) :
    bornFloor (GF := GF) γf Dl Dn ∗ □ (⌜0 < uint.nat (metaIdx Ds)⌝ → floorNz γf) ⊢
      |==> (bornFloor γf Ds Ds ∗ monoNatLbOwn γf (uint.nat (metaIdx Ds))) := by
  unfold bornFloor
  iintro ⟨⟨%f, Hauth, %hf⟩, #Hnz⟩
  have hfs : f ≤ uint.nat (metaIdx Ds) := Nat.le_trans hf.2 hle
  imod floorAuth_raise γf f (uint.nat (metaIdx Ds)) hfs $$ Hauth Hnz with ⟨Hauth, #Hlb⟩
  imodintro
  iframe Hlb
  iexists uint.nat (metaIdx Ds)
  iframe Hauth
  ipureintro; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **D64 live `Release` gate constructor** (I-S, I-N): from `□ WLb (rmAt k)` (`rmAt k = k` at a positive `k`) and a
floor lower bound `monoNatLbOwn γf j0` with `uint.nat k ≤ j0` (as after `bornFloor_refreeze` or `bornFloor_renDone`),
produces the live removal law `rmLiveB γf WLb k`. -/
theorem rmLiveB_of_floor (γf : GName) (WLb : Nat → IProp GF) (j0 : Nat) (k : w64)
    (hle : uint.nat k ≤ j0) :
    □ WLb (rmAt k) ∗ monoNatLbOwn (GF := GF) γf j0 ⊢ rmLiveB γf WLb k := by
  unfold rmLiveB
  iintro ⟨#Hw, #Hlb⟩
  iframe Hw
  iapply monoNatLbOwn_le (uint.nat k) hle $$ Hlb

end floorAndRm

section receipts
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-! The receipt row `recRowB` (I-S; ledger 87151a29347; its producers `recRowB_record`/`recRowB_release`, the data
store's) across the snapshot track's transitions: refreeze and rename start keep the held images; a rename's
completion and a release owe the live removal law for the recorded indices they drop; a receive records its index. -/

/-- **D62/D63 start**: refreeze and rename start keep the held images. -/
theorem recRowB_daRefreeze (γrc γf : GName) (WLb : Nat → IProp GF) (V : backend.Data) (d : DA) :
    recRowB (GF := GF) γrc γf WLb d ⊢ recRowB γrc γf WLb (daRefreeze V d) :=
  recRowB_snaps γrc γf WLb rfl

theorem recRowB_daRenStart (γrc γf : GName) (WLb : Nat → IProp GF) (j : Nat) (d : DA) :
    recRowB (GF := GF) γrc γf WLb d ⊢ recRowB γrc γf WLb (daRenStart j d) :=
  recRowB_snaps γrc γf WLb rfl

/-- **D63 done**: the renamed image leaves the held set; its recorded index is owed the live removal law (the
floor reached it at the rename's fsync, `bornFloor_renDone`). -/
theorem recRowB_daRenDone (γrc γf : GName) (WLb : Nat → IProp GF) (j : Nat) (Ds : backend.Data) (d : DA) :
    recRowB (GF := GF) γrc γf WLb d ∗ □ (∀ k : w64, ⌜uint.nat k = j⌝ -∗ rmLiveB γf WLb k) ⊢
      recRowB γrc γf WLb (daRenDone j Ds d) := by
  iintro ⟨H, #Hj⟩
  iapply recRowB_release γrc γf WLb d (daRenDone j Ds d) $$ H
  iintro !> %k %hs %hn
  by_cases hkj : uint.nat k = j
  · iapply Hj $$ %k %hkj
  · exfalso
    have : (d.snaps.delete j) !! uint.nat k = none := hn
    rw [GMap.lookup_delete_iff, if_neg (Ne.symm hkj)] at this
    exact hs this

/-- **D64 release**: the released images leave the held set; each recorded one is owed the live removal law. -/
theorem recRowB_daRelease (γrc γf : GName) (WLb : Nat → IProp GF) (j0 : Nat) (d : DA) :
    recRowB (GF := GF) γrc γf WLb d ∗
      □ (∀ k : w64, ⌜uint.nat k < j0⌝ -∗ ⌜d.snaps !! uint.nat k ≠ none⌝ -∗ rmLiveB γf WLb k) ⊢
      recRowB γrc γf WLb (daRelease j0 d) := by
  iintro ⟨H, #Hrel⟩
  iapply recRowB_release γrc γf WLb d (daRelease j0 d) $$ H
  iintro !> %k %hs %hn
  by_cases hlt : uint.nat k < j0
  · iapply Hrel $$ %k %hlt %hs
  · exfalso
    have : (daReleaseSnaps d.snaps j0).lookup (uint.nat k) = none := hn
    rw [daReleaseSnaps_lookup, if_neg hlt] at this
    exact hs this

/-- **D64 receive**: the received image `V` at `uint.nat k` joins the held set and the store records `k`: its
receipt at `γf` (`snapRecF`), which with `SaveDBFrom`'s `snapSaved` is `srvSnapSd` (`srvSnapSd_of_rec`). -/
theorem recRowB_daRecv (γrc γf : GName) (WLb : Nat → IProp GF) (k : w64) (V : backend.Data) (d : DA)
    (hrc : rcAtF γf γrc) :
    recRowB (GF := GF) γrc γf WLb d ⊢ |==>
      (recRowB γrc γf WLb (daRecv (uint.nat k) V d) ∗ bkImage.snapRecF γf k) := by
  have hgrow : ∀ j : Nat, d.snaps !! j ≠ none → (daRecv (uint.nat k) V d).snaps !! j ≠ none := by
    intro j hj
    show (d.snaps.insert (uint.nat k) V) !! j ≠ none
    rw [GMap.lookup_insert_eq_iff]
    split
    · simp
    · exact hj
  have hnew : (daRecv (uint.nat k) V d).snaps !! uint.nat k ≠ none := by
    show (d.snaps.insert (uint.nat k) V) !! uint.nat k ≠ none
    rw [GMap.lookup_insert_eq_iff]; simp
  iintro H
  iapply recRowB_record γrc γf WLb d (daRecv (uint.nat k) V d) k hrc hgrow hnew $$ H

end receipts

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
