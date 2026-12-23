/-
**`Finalize`'s restart arm: the cluster rows it leaves, and the version slot after `Recover`** (bootstrap
restart S4-B, 2026-12-02; GitHub #34's restart plan). Lean-first. A defs module: the vocabulary of
`bootstrappedCluster.Finalize.spec`'s restart case and lemmas of its proof.

- `bootClusterDoneR c be cid mem U`: the rows of `bootOkR` (`InvRestart.lean`) that `Finalize` makes of the
  cluster on a restart: `Hcl Hrc Hcid Hclg Hvcn HclBe Hmem` (the members `mem` those `Recover` read from
  the backend). Not `Hmembers` (`srvMembersDir`) nor `Hisc` (`clusterApplyRest`): at a first start
  `Finalize` takes them from the law `bootClusterRows.spec`, over the boot members; a restart's needs its
  own law over the recovered members, which `bootstrap`'s restart (S5) applies to these rows;
- `bootGo.withMemBkts_of_present`: `Finalize`'s data `bootGo.withMemBkts D` is `D` when its three
  membership buckets are present (a restart's image);
- `membership.rcVerSlot_recovered`: the lock's version slot of a version `Recover` loaded (nil, or a
  read-only version whose rendering parses), at a fresh counter.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- **Creating the membership's buckets changes nothing when they are present** (a restart's image):
`MustCreateBackendBuckets` keeps a present bucket (`bootGo.withMemBkts`), so `Finalize`'s post over
`bootGo.withMemBkts D` is over `D`. -/
theorem bootGo.withMemBkts_of_present [GooseExts] (D : backend.Data)
    (hc : D.lookup go!"cluster" ≠ none) (hr : D.lookup go!"members_removed" ≠ none)
    (hm : D.lookup go!"members" ≠ none) : bootGo.withMemBkts D = D := by
  apply GMap.ext
  intro n
  rw [bootGo.withMemBkts_lookup]
  split
  · rename_i h
    unfold backend.bktOf
    rcases h with rfl | rfl | rfl
    · cases h' : D.lookup go!"cluster" with
      | none => exact absurd h' hc
      | some b => rfl
    · cases h' : D.lookup go!"members_removed" with
      | none => exact absurd h' hr
      | some b => rfl
    · cases h' : D.lookup go!"members" with
      | none => exact absurd h' hm
      | some b => rfl
  · rfl

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cluster `c` after a restart's `Finalize`, as `bootOkR` names it** (see the file header): its
rows `Hcl Hrc Hcid Hclg Hvcn HclBe Hmem Hclnn`, at the cluster id `cid`, on the backend at `be`, its in-memory
members `mem`; (2026-12-22) with the apply thread's half of the version field, tied to the buckets `bk` (the image's:
`Recover` loads a version only from its `cluster` bucket). -/
def bootClusterDoneR (c be : Loc) (cid : w64) (mem : GMap w64 apply.MemberM)
    (U : w64 → Option (List GoString)) (bk : GMap GoString backend.BktData) : IProp GF :=
  iprop("#Hcl" ∷ rnClusterOk c ∗ "#Hrc" ∷ membership.isRaftCluster c ∗
    -- (lease 7(b), 2026-12-09) at the members' peer URLs (the lock invariant's `U`); (F12 F-1, 2026-12-10,
    -- ledger) at the restart's URL map `U` (`Finalize`'s `Ur`; until then `membership.memUrls mem`)
    "#Hrcu" ∷ membership.isRaftClusterU c U ∗
    "#Hcid" ∷ membership.clusterCid c cid ∗
    "#Hclg" ∷ (∃ lgc : Loc, membership.rcLgAddr c ↦□ lgc ∗ zapLoggerOk lgc) ∗
    "Hvcn" ∷ (∃ v : Loc, membership.rcVersionChangedAddr c ↦ v) ∗
    "HclBe" ∷ clusterBeOnU c be U ∗
    "Hmem" ∷ (membership.clusterMem c mem ∗ membership.clusterVerTie c bk) ∗
    -- (2026-12-11, ledger "`bootClusterRows.spec` …": until then from the law `bootClusterRowsR.spec`) the cluster
    -- not nil (`clusterBuiltR`'s, `NewCluster`'s allocation)
    "%Hclnn" ∷ ⌜c ≠ null⌝)

/-- `bootClusterDoneR` at other buckets that hold a cluster version when `bk` does (the rest model's, the image's). -/
theorem bootClusterDoneR_bk {c be : Loc} {cid : w64} {mem : GMap w64 apply.MemberM}
    {U : w64 → Option (List GoString)} {bk bk' : GMap GoString backend.BktData}
    (h : apply.clusterVerIn bk → apply.clusterVerIn bk') :
    bootClusterDoneR (GF := GF) c be cid mem U bk ⊢ bootClusterDoneR c be cid mem U bk' := by
  unfold bootClusterDoneR
  iintro ⟨#H1, #H2, #H3, #H4, #H5, H6, H7, ⟨H8, H9⟩, %H10⟩
  ihave H9 := membership.clusterVerTie_mono c h $$ H9
  icombine H8 H9 as H8
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  ipureintro; exact H10

/-- (bootstrap restart S5, 2026-12-03, sixth session) **The constructor's post with the tracked buckets idle**
(`backend.newPostK` with `rbOwnIn` of every bucket in place of `rbOwn`): what `Finalize` leaves (its `SetBackend`
and `Recover` hand the idle part back), so that a restart's `bootstrap` can read the membership buckets after it
(`buildConfStateFromV3store`, whose read takes them idle). `bootNewPostIn_newPostK` forgets the idleness. (mrm-noax,
2026-12-05, coordinator-E #50 7433436655) The claim tokens but the members buckets': `Finalize` gives those apart
(the first start's, or the restart's made permanent, `rbNoClaim`, for `Recover`'s and `buildConfStateFromV3store`'s
reads). (hNS H7, N7) At the backend's mode tag `tg` (`newPostKM`'s; the plain constructor's `none`). (T3-open
lead 4, task 4, 2026-12-13) At the batch lock's client resource `Pr` and the hook's certificate `Hk` (`newPostKM`'s,
default `True`). -/
def bootNewPostIn (γ : backend.BNames) (P : backend.BParams) (W Pk K : backend.BNames → IProp GF) (b : Loc)
    (D : backend.Data) (tg : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  -- (D11 (b) layer 2, ledger 2026-12-11) the backend at its hooks' held resources (`newPostKM`'s)
  iprop(backend.isBackendS γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) ∗
    backend.isStopChansM γ P (W γ) (Pk γ) b tg (Pr γ) ∗ K γ ∗
    backend.bViewC γ 1 (backend.vData P (D, ⟨∅, W64 0⟩)) true ∗ backend.plHook γ func.nil ∗
    backend.rbOwnIn γ (fun _ => True) (backend.rbData P D) ∗
    ([∗list] _x ∈ List.replicate backend.rdSlotsN (), backend.rdTok γ P b) ∗
    backend.dlInit γ ∗ backend.fkCl γ P D ∗ backend.srSlot γ b ∗
    backend.rbClaimToks γ P (fun n => ¬ membership.memberBkts n) ∗
    -- (claim tie step 4, G1(a) part 2, ledger 2026-12-08) the client's half of the open-value keys' flag
    backend.okCl γ P D)

theorem bootNewPostIn_newPostK (γ : backend.BNames) (P : backend.BParams) (W Pk K : backend.BNames → IProp GF)
    (b : Loc) (D : backend.Data) (tg : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    bootNewPostIn (GF := GF) γ P W Pk K b D tg Pr Hk ∗ backend.rbClaimToks γ P membership.memberBkts ⊢
      backend.newPostKM γ P W Pk K b D tg Pr Hk := by
  iunfold bootNewPostIn
  iunfold backend.newPostKM
  iintro ⟨⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12⟩, HM⟩
  ihave H11 := (backend.rbClaimToks_split γ P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).2 $$ [HM H11]
  · iframe HM H11
  ihave H11 := (backend.rbClaimToks_set γ P (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun _ => True) (fun n => ⟨fun _ => trivial, fun _ => Classical.em _⟩)).1 $$ H11
  iframe H1 H2 H3 H4 H5 H7 H8 H9 H10 H11 H12
  iunfold backend.rbOwn
  iapply backend.rbOwnIn_part
  iexact H6

/-- (I-B, W06) Inverse of `bootNewPostIn_newPostK` when idle tracked-bucket ownership is preserved (`newPostKMIn`):
splits `rbClaimToks (fun _ => True)` into `memberBkts` and `¬ memberBkts`. -/
theorem newPostKMIn_to_bootNewPostIn (γ : backend.BNames) (P : backend.BParams) (W Pk K : backend.BNames → IProp GF)
    (b : Loc) (D : backend.Data) (tg : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    backend.newPostKMIn (GF := GF) γ P W Pk K b D tg Pr Hk ⊢
      bootNewPostIn γ P W Pk K b D tg Pr Hk ∗ backend.rbClaimToks γ P membership.memberBkts := by
  iunfold backend.newPostKMIn
  iunfold bootNewPostIn
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12⟩
  ihave H11 := (backend.rbClaimToks_set γ P (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun _ => True) (fun n => ⟨fun _ => trivial, fun _ => Classical.em _⟩)).2 $$ H11
  icases (backend.rbClaimToks_split γ P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ H11 with ⟨HM, HNM⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 HNM H12 HM

/-- **The version slot of a loaded version**: `c.version` nil (the ghost variable at `false`) or a
read-only version whose rendering is `clusterStrOk` (at `true`), at a fresh ghost variable; (AR-8) with the apply
thread's share of it at the same value and (2026-12-22) its half of the field. -/
theorem membership.rcVerSlot_recovered (c vp : Loc) :
    membership.rcVersionAddr c ↦ vp ∗
      (⌜vp = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version,
        vp ↦□ x ∗ ⌜apply.clusterStrOk (semver.render x)⌝) ⊢
    |==> ∃ (γcv : GName) (b : Bool),
      membership.rcVerSlot (GF := GF) c γcv ∗ membership.rcVerSh γcv b ∗
      membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp := by
  iintro ⟨Hv, Hor⟩
  icases Hor with (%Hn | Hx)
  · subst Hn
    imod membership.rcVerSlot_boot c $$ Hv with ⟨%γcv, Hslot, Ha, Hv⟩
    imodintro
    iexists γcv, false
    iframe Hslot Ha Hv
  · imod membership.rcVerSh_alloc (GF := GF) true with ⟨%γcv, Ha, Ha'⟩
    icases membership.rcVersion_halve c vp $$ Hv with ⟨Hv, Hv'⟩
    imodintro
    iexists γcv, true
    iframe Ha' Hv'
    unfold membership.rcVerSlot
    iexists vp, true
    iframe Hv Ha
    iright
    isplitr
    · ipureintro; rfl
    iexact Hx

end defs

end EtcdGrove
end Perennial
