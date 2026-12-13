/- Lean-first (no Rocq counterpart).

**W45 P1's gate** (ledger 2026-12-13, W45 Addendum 4; codex-1's stage-1 WAL review,
`/shared/tmp/zeldovich-codex-1/stage1-wal-review.md`, "First integration test"; I-W, I-R). A typecheck of the single
WAL owner's hardest point, before any port: a first boot's `Create` → `StartNode` → `Start` → a crash halfway through
the first `Save`, at a zero-write (torn or blank) cut and at a retained nonempty cut, over the planned P1 interface.

* **The one fact** (`walP1Fact`, every phase from `Create` on): the metadata is the member's, the synced mark is in the
  history, a positive boot bound has a written synced prefix, and every prefix a crash may keep that holds a write reads
  at least the boot commit, or reads `walFresh` (G2, ledger W45 Addendum 6: a received snapshot's record synced before the
  first `Save`, `raft.go:255-264`, which `walRead` drops at commit 0). `Create` makes it (`walP1Fact_create`); a crash at a
  cut splits on the cut's writes (`walP1Fact_cut`): no write, the state is blank and the boot bound is 0; a write, the
  state is saved, with `savedBootR` (W33's input) or reading `walFresh` (the snapshot-only image, Go's real restart at
  commit 0; `nonissues/etcd-first-ready-snapshot-only-wal-restarts-empty.md`).
* **The rest representation P1 needs** (`walRestRepP1`): `WalU.walRestRep` with `walRepC`'s second blank arm, the
  closed files at a history that wrote nothing (`walFilesZ`, not clean). A torn first `Save` leaves exactly that;
  `WalU.walRestRep`'s blank arm demands `walCleanI`, which no torn cut has (finding G1). `walRestRepP1` includes
  `walRestRep` and agrees with it on a saved state (`walRestWP1_saved`).
* **The crash at a cut** (`walP1_cutRest`, proved): the files a crash keeps at the cut and the one fact give the
  next generation's P1 representation, with the blank or saved endpoint.
* **The bind's bound conversion** (`walLbF_conv_fresh`, proved): the shot pin `walPinF γf (γw, γb)`, the original boot
  pin at an unsynced WAL and `rnCommitLb γb 0` convert every `walLbF γf j` to `rnCommitLb γb j` (the boot branch only at
  `j = 0`). `walLbF_set` is not needed.
* **The interface** (`P1Iface`): the step laws whose producers do not exist yet, each with its producer, and the gate
  (`walP1_gate`, proved over them): from the first boot's rest to the crash's endpoint, for both cuts, at the real hook
  `sdOf γf` and the commit name `γb = νk.γc` the bind pinned.

Defs tier: definitions, lemmas and a composition over stated laws; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalP1Gate

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz)
open WalKeepR (savedBootR walSavedAbs savedMetaR)

/-! ## The one fact (I-W) -/

section fact
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **P1's one fact** (I-W; ledger W45 Addendum 4, "Invariant first"), the same in every phase of the member's WAL store
from `Create` on (created, lent, live, at the crash's cut), at the history `H`, its synced mark `m` and the boot bound
`b` the store has handed out (`rnCommitLb`; 0 at a first boot until a written prefix is synced): the metadata is the
member's (`walMetaEnc id _`, `wal.go:102-283`); `m ≤ |H|`; a positive bound has a written synced prefix (the WLb law's
`walSyncedPos`); every prefix a crash may keep (from `m` on) that holds a write reads at least the boot commit
(`savedBootR` at that cut), or reads `walFresh` (G2, ledger W45 Addendum 6: the snapshot-only cut, a received snapshot's
record synced before the first `Save`, dropped by `walRead` at commit 0). -/
def walP1Fact (cl : Cluster) (id : w64) (md : Robust.WalMeta) (H : WalHist) (m b : Nat) : Prop :=
  (∃ cid, md = walMetaEnc id cid) ∧ m ≤ H.length ∧ (0 < b → walNz (H.take m) ≠ []) ∧
    ∀ j σ, m ≤ j → j ≤ H.length → walNz (H.take j) ≠ [] → walRead (H.take j) = some σ →
      cl.bootLen ≤ σ.commit ∨ σ = walFresh

/-- `Create`'s history (`wal.go:279-283`: the WAL open at no `Save`) has the fact at mark and bound 0. -/
theorem walP1Fact_create (cl : Cluster) (id : w64) (md : Robust.WalMeta) (hmd : ∃ cid, md = walMetaEnc id cid) :
    walP1Fact cl id md [] 0 0 := by
  refine ⟨hmd, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
  intro j σ _ _ hne _
  exact (hne (by simp [Robust.walNz_nil])).elim

/-- A blank cut has no positive boot bound: a positive bound's written synced prefix is in every cut from the mark on. -/
theorem walP1Fact_blank_b0 {cl : Cluster} {id : w64} {md : Robust.WalMeta} {H : WalHist} {m b j : Nat}
    (hf : walP1Fact cl id md H m b) (hj : m ≤ j) (hz : walNz (H.take j) = []) : b = 0 := by
  rcases Nat.eq_zero_or_pos b with h | h
  · exact h
  · exfalso
    have hne := hf.2.2.1 h
    have hp : H.take m <+: H.take j := by
      have e : H.take m = (H.take j).take m := by rw [List.take_take]; congr 1; omega
      rw [e]; exact List.take_prefix _ _
    have hl := (Robust.walNz_prefix hp).length_le
    rw [hz] at hl
    have h0 : (walNz (H.take m)).length = 0 := by simp only [List.length_nil] at hl; omega
    exact hne (List.eq_nil_of_length_eq_zero h0)

/-- **The crash's cut, split on its writes** (I-W; codex-1's review, blocker 4): a cut `j` from the synced mark on, reading
`σ`, leaves either a blank state (no write kept; the boot bound is then 0) or a saved state (`walSavedAbs`, its
contents `σ`) that W33's allocation takes (`savedBootR`) or that reads `walFresh` (G2's snapshot-only image). -/
theorem walP1Fact_cut {cl : Cluster} {id : w64} {md : Robust.WalMeta} {H : WalHist} {m b j : Nat} {σ : StorContents}
    (hf : walP1Fact cl id md H m b) (hj : m ≤ j) (hjl : j ≤ H.length) (hσ : walRead (H.take j) = some σ) :
    (walNz (H.take j) = [] ∧ walAbsOfHist md (H.take j) j = .made md [] 0 ∧ b = 0) ∨
      (walNz (H.take j) ≠ [] ∧ walSavedAbs (walAbsOfHist md (H.take j) j) ∧
        (walAbsOfHist md (H.take j) j).contents? = some σ ∧
        (savedBootR cl id (walAbsOfHist md (H.take j) j) ∨ σ = walFresh)) := by
  by_cases hz : walNz (H.take j) = []
  · exact .inl ⟨hz, Robust.walAbsOfHist_nz_nil md j hz, walP1Fact_blank_b0 hf hj hz⟩
  · refine .inr ⟨hz, ?_, Robust.walAbsOfHist_contents md j hz hσ, ?_⟩
    · obtain ⟨c, H', he⟩ := Robust.walAbsOfHist_cons md j hz
      rw [he]; trivial
    · rcases hf.2.2.2 j σ hj hjl hz hσ with hb | hfr
      · refine .inl fun σ' hσ' => ?_
        rw [Robust.walAbsOfHist_contents md j hz hσ] at hσ'
        cases hσ'
        refine ⟨?_, hb⟩
        obtain ⟨cid, hcid⟩ := hf.1
        exact ⟨cid, by rw [WalKeepR.savedMetaR_hist]; exact hcid⟩
      · exact .inr hfr

end fact

/-! ## The rest representation P1 needs (I-W, I-F) -/

section reps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL at rest, P1** (I-W, I-F; finding G1): `WalU.walRestRep`, with the blank state's second arm of `walRepC`:
the closed files at a history that wrote nothing (`walFilesZ`: named, synced to their history, **not clean**), which a
torn first `Save` leaves (`wal.go:1489`, frames written, the sync at `:1540` not reached). Go's next boot finds it with
`Exist` `true` and handles it on `Unsaved`'s hard/error branch (`bootFirstG.haveWAL_hard`), never on the discard path's
clean assumption. -/
def walRestRepP1 (a : WalA GF) : WalAbs → IProp GF
  | .none => WalU.walRestRep a .none
  | .made md [] m => iprop(WalU.walRestRep a (.made md [] m) ∨
      (⌜m = 0⌝ ∗ ∃ (i : Nat) (σ : StorContents) (id cid : w64), Robust.walFilesZ a id cid i σ ∗
        ⌜md = walMetaEnc id cid⌝))
  | .made md (c :: H) m => WalU.walRestRep a (.made md (c :: H) m)

/-- **The WAL at rest in generation `L`, P1** (`WalU.walRestW` over `walRestRepP1`). -/
def walRestWP1 (ℓ : WalU.WalLoc) (w : WalAbs) : IProp GF :=
  iprop(∃ a : WalA GF, WalU.walAreaRest a ℓ ∗ walRestRepP1 a w)

omit package_sem in
/-- The present representation is P1's (P1 only adds an arm). -/
theorem walRestRep_p1 (a : WalA GF) (w : WalAbs) : WalU.walRestRep a w ⊢ walRestRepP1 a w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepP1]; iintro H; iexact H
  · simp only [walRestRepP1]; iintro H; ileft; iexact H
  · simp only [walRestRepP1]; iintro H; iexact H

omit package_sem in
/-- On a saved state P1's rest is the present one: W33's allocation (`storeR_allocW33`) takes it unchanged. -/
theorem walRestWP1_saved (ℓ : WalU.WalLoc) (w : WalAbs) (hs : walSavedAbs w) :
    walRestWP1 (GF := GF) ℓ w ⊢ WalU.walRestW ℓ w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · cases hs
  · cases hs
  · iintro H
    iunfold walRestWP1 at H
    icases H with ⟨%a, Ha, Hr⟩
    iunfold WalU.walRestW
    iexists a
    iframe Ha
    simp only [walRestRepP1]
    iexact Hr

/-- **The crash at a cut** (I-W, I-F; codex-1's review, blocker 4, at the representation): the files a crash keeps at
the cut `j` (`walHistH_crashK`'s output at the new generation's incarnation 0) and the one fact give P1's rest
representation at the cut's state, and its endpoint: blank (and the boot bound 0), or saved (with W33's premises, or G2's `walFresh` read). -/
theorem walP1_cutRest (a : WalA GF) (cl : Cluster) (id cid : w64) (md : Robust.WalMeta) (hmd : md = walMetaEnc id cid)
    (Hs : WalHist) (n b j : Nat) (σ : StorContents) (hf : walP1Fact cl id md Hs n b) (hnj : n ≤ j)
    (hj : j ≤ Hs.length) (hσ : walRead (Hs.take j) = some σ) :
    walFilesK a id cid 0 σ (Hs.take j) false ⊢
      walRestRepP1 a (walAbsOfHist md (Hs.take j) j) ∗
        ⌜(walAbsOfHist md (Hs.take j) j = .made md [] 0 ∧ b = 0) ∨
          (walSavedAbs (walAbsOfHist md (Hs.take j) j) ∧ (walAbsOfHist md (Hs.take j) j).contents? = some σ ∧
            (savedBootR cl id (walAbsOfHist md (Hs.take j) j) ∨ σ = walFresh))⌝ := by
  iintro HF
  rcases walP1Fact_cut hf hnj hj hσ with ⟨hz, he, hb⟩ | ⟨hz, hs, hc, hsb⟩
  · rw [he]
    isplitl
    · simp only [walRestRepP1]
      iright
      isplitr
      · ipureintro; trivial
      iexists 0, σ, id, cid
      isplitl
      · iunfold Robust.walFilesZ
        iexists Hs.take j
        iframe HF
        ipureintro; exact hz
      · ipureintro; exact hmd
    · ipureintro; exact .inl ⟨rfl, hb⟩
  · obtain ⟨c, H', he⟩ := Robust.walAbsOfHist_cons md j hz
    have hr : c :: H' = Robust.walReadsOf (Hs.take j) := by
      simp only [walAbsOfHist] at he
      injection he with _ h2 _
      exact h2.symm
    isplitl
    · rw [he]
      simp only [walRestRepP1, WalU.walRestRep]
      iexists 0, σ, id, cid, Hs.take j
      iframe HF
      ipureintro
      exact ⟨hmd, by rw [List.take_take, Nat.min_self], hr⟩
    · ipureintro; exact .inr ⟨hs, hc, hsb⟩

end reps

/-! ## The bind's bound conversion (I-W; P1.d') -/

section bind
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The bind's conversion at a first boot** (I-W; P1.d', `DataBornCrashR:132-150`'s pattern): once `Start` shot the
generation's slot at the store and commit names (`walPinPend_set`), the data store's bound `walLbF γf j` is the keep's
`rnCommitLb γb j`: through the slot, by agreement; through the original boot pin, only at `j = 0` (the WAL `dataOpen`
found has no synced record), which the lend's `rnCommitLb γb 0` covers. -/
theorem walLbF_conv_fresh (γf γw γb : GName) (w0 : WalAbs)
    (hns : ¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)) :
    ⊢ walPinF (GF := GF) γf (γw, γb) -∗ walBootPin γf w0 -∗ rnCommitLb γb 0 -∗
      □ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j := by
  iintro #Hp #Hb #H0
  imodintro
  iintro %j Hl
  iunfold walLbF at Hl
  icases Hl with (⟨%κ, #Hp', #Hk⟩ | ⟨%w0', #Hb', %hw⟩)
  · ihave %he := walPinF_agree γf (γw, γb) κ $$ Hp Hp'
    subst he
    iexact Hk
  · ihave %he := walBootPin_agree γf w0 w0' $$ Hb Hb'
    subst he
    have hj : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact h
      · exact absurd (hw.2 h) hns
    subst hj
    iexact H0

end bind

/-! ## The interface and the gate (P1.b'-d') -/

section gate
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **P1's step laws along a first boot** (I-W, I-R; ledger W45 Addendum 4), stated where their producers do not exist
yet. The phases' resources are abstract (`Unborn`, `Created`, `Lent`): what the gate checks is how the names flow
(`γd`, `γf`, the hook `sdOf γf`, `γw`, the boot pin, the slot, `νk`, `γb = νk.γc`) and which halves and facts each law
takes and gives. The next generation's resources are at the section's `hG` (the crash's own `crashed` is `Crashed`).
Producers: `alloc` data + T1 (P1.b'), `create` T1, `lend` codex-1 + T1 (P1.c'), `crash` T1 (P1.d') over codex-1's
fresh-kit crash law, `floor` codex-1 (finding G2). -/
structure P1Iface (ℓ : WalU.WalLoc) (cl : Cluster) (id : w64) (E : CoPset) where
  /-- The first boot's at-rest input (the member's WAL and data at rest). -/
  Boot : IProp GF
  /-- The data store's snapshot certificates at the generation `γf` (the real hook,
  `srvSnapSd (memberDataNU …).γsd γf`). -/
  sdOf : GName → w64 → IProp GF
  Unborn : GName → GName → IProp GF
  Created : GName → GName → Robust.WalMeta → IProp GF
  Lent : GName → GName → WalNamesK GF → IProp GF
  /-- The vacancy's crash token at `x` (realization: `nodeCrashTok cl id x`, from the armed vacancy). -/
  VacTok : CrashNames → IProp GF
  /-- The crash's inputs and leftover (`walKeep_crash.spec`'s `tokW`, `CW`, `CD`) and the old generation's `crashed`. -/
  TokW : IProp GF
  CW : IProp GF
  CD : IProp GF
  Crashed : IProp GF
  /-- What raft's durability knows of the fresh kit's history at a crash, at the synced mark. -/
  FreshHist : WalHist → Nat → Prop
  /-- **Allocation** (P1.b'; data + T1): the data store first; its `γf` and original boot pin, at a WAL with no synced
  record, exposed; the slot pending; the store at the real hook from the start. -/
  alloc : ⊢ Boot ={E}=∗ ∃ (γd γf γw : GName) (w0 : WalAbs), bornPinD γd γf ∗ walBootPin γf w0 ∗
    ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ ∗ walPinPend γf ∗ Unborn γw γf
  /-- **`Create`** (T1): the member's metadata; the code's half of the abstract state at `Create`'s state (the store
  keeps the other in `Created`). -/
  create : ∀ γw γf, ⊢ Unborn γw γf ={E}=∗ ∃ md : Robust.WalMeta, ⌜∃ cid, md = walMetaEnc id cid⌝ ∗
    Created γw γf md ∗ walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0)
  /-- **`StartNode`'s lend** (P1.c'; codex-1 + T1): takes the code's half (the second and last use of `γw`'s halves:
  the store's goes to `walHistInvK`'s `walAbsPartK`, this one to `walSlotK`) and the vacancy's token at its `x`; the
  handed kit at the real hook, `rk = 0`, the vacancy's `x`; `rnCommitLb νk.γc 0`; the persistent deposit receipt. -/
  lend : ∀ γw γf md x, ⊢ Created γw γf md -∗ walAbsU (GF := GF) γw (1 : Qp).half (.made md [] 0) -∗ VacTok x
    ={E}=∗ ∃ νk : WalNamesK GF, ⌜νk.sd = (fun j => sdOf γf j) ∧ νk.rk = 0 ∧ νk.x = x⌝ ∗
      walHandedK νk γw md ∗ rnCommitLb νk.γc 0 ∗ WalKeepR.allocatedR γw ∗ Lent γw γf νk
  /-- **The crash halfway through the first `Save`** (P1.d'; T1 over codex-1's fresh-kit crash law): the live store
  after `Start`'s bind (the shot slot), the crash's inputs and `crashed` give the leftover, the next generation's area
  rows, and the files the crash keeps at a cut `j` from the synced mark `n`, with the kit's history `FreshHist`. The
  area's closing at any representation is `WalU.walU_crashAreaR`'s (G3: the area's rows, not `walRestRep`). The lend's
  discarded slot `walHandedK νk γw md` names `md` (codex-1, #92 7667180217: without it nothing ties `md` to the store, and
  the promised `md = walMetaEnc id cid` is false); the producer agrees it with the store slot's `h.md`. -/
  crash : ∀ γw γf (νk : WalNamesK GF) md, ⊢ Lent γw γf νk -∗ walHandedK νk γw md -∗ walPinF γf (γw, νk.γc) -∗ TokW -∗
      CW -∗ Crashed
    ={⊤}=∗ CD ∗ ∃ (a' : WalA GF) (cid : w64) (Hs : WalHist) (n j : Nat) (σ : StorContents),
      ⌜md = walMetaEnc id cid ∧ FreshHist Hs n ∧ n ≤ j ∧ j ≤ Hs.length ∧ walRead (Hs.take j) = some σ⌝ ∗
      WalU.walAreaRest a' ℓ ∗ walFilesK a' id cid 0 σ (Hs.take j) false
  /-- **The first-write floor** (finding G2; codex-1, raft's durability at the fresh kit: a founder's first `Ready`
  commits the bootstrap entries, `raft.StartNode`, and commits only grow): every prefix of the kit's history from the
  synced mark on that holds a write reads at least the boot commit. No present invariant states it: the kit's boot
  authority is 0 until a written prefix is synced, so `rnCommitLb νk.γc cl.bootLen` (W33's source of `savedBootR`) is
  not available at a crash inside the first `Save`. **Or the prefix reads `walFresh`** (G2, ledger W45 Addenda 5-6):
  `raft.go:255-264` syncs a received snapshot's record before the first `Save`, and `walRead` drops it at commit 0; Go
  then restarts the member at commit 0 with no voters (codex-1's runs, #92 7667180217;
  `nonissues/etcd-first-ready-snapshot-only-wal-restarts-empty.md`). Not proved unreachable (the model's leader step
  omits `RecentActive`): the image goes to the real restart. -/
  floor : ∀ Hs n, FreshHist Hs n → n ≤ Hs.length ∧
    ∀ j σ, n ≤ j → j ≤ Hs.length → walNz (Hs.take j) ≠ [] → walRead (Hs.take j) = some σ →
      cl.bootLen ≤ σ.commit ∨ σ = walFresh

/-- **The gate** (W45 P1; codex-1's first integration test): `Create` → `StartNode` → `Start` → a crash halfway through
the first `Save`. From the first boot's rest, the vacancy's token, the crash's inputs and `crashed`: the names fixed at
allocation (`γf`, the boot pin) and at the lend (`νk` at the real hook `sdOf γf`, `γb = νk.γc`, the slot shot at
`(γw, γb)` with the data bound's conversion), the crash's leftover, and the next generation's WAL at the cut's state
`w'`, at one of the two endpoints:
- a **zero-write cut** (torn or blank first `Save`): `w' = made md [] 0`, P1's rest (`walFilesZ` allowed, no clean
  assumption), the fresh boot's input (`walU_alloc`'s `hu`);
- a **retained nonempty cut**: `WalU.walRestW ℓ w'` with `walSavedAbs w'`, its contents and `savedBootR cl id w'`:
  W33's `storeR_allocW33` premises, the restart path's input (with the new generation's boot authority);
- a **snapshot-only cut** (G2, ledger W45 Addendum 6): `WalU.walRestW ℓ w'` with `walSavedAbs w'` reading `walFresh`, Go's
  real restart at commit 0 and no voters. No present restart law takes it (Addendum 6 names them). -/
theorem walP1_gate (ℓ : WalU.WalLoc) (cl : Cluster) (id : w64) (E : CoPset) (I : P1Iface (GF := GF) ℓ cl id E)
    (x : CrashNames) :
    ⊢ I.Boot -∗ I.VacTok x -∗ I.TokW -∗ I.CW -∗ I.Crashed ={E}=∗ |={⊤}=>
      ∃ (γd γf γw : GName) (νk : WalNamesK GF) (md : Robust.WalMeta) (w' : WalAbs),
        bornPinD γd γf ∗ ⌜νk.sd = (fun j => I.sdOf γf j) ∧ νk.rk = 0 ∧ νk.x = x⌝ ∗ walHandedK νk γw md ∗
        walPinF γf (γw, νk.γc) ∗ (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb νk.γc j) ∗ I.CD ∗
        ((⌜w' = .made md [] 0⌝ ∗ walRestWP1 ℓ w') ∨
          (∃ σ : StorContents, ⌜walSavedAbs w' ∧ w'.contents? = some σ ∧ savedBootR cl id w'⌝ ∗ WalU.walRestW ℓ w') ∨
          (⌜walSavedAbs w' ∧ w'.contents? = some walFresh⌝ ∗ WalU.walRestW ℓ w')) := by
  iintro HB Hv Ht Hcw Hcr
  imod I.alloc $$ HB with ⟨%γd, %γf, %γw, %w0, #Hbd, #Hbp, %hns, Hpend, Hu⟩
  imod I.create γw γf $$ Hu with ⟨%md, %hmd, Hc, Hhalf⟩
  imod I.lend γw γf md x $$ Hc Hhalf Hv with ⟨%νk, %hνk, #Hh, #H0, #Hrc, Hl⟩
  -- `Start`'s bind: the slot shot at the store and the kit's commit names (`walPinPend_set`), zero boot bound
  imod walPinPend_set γf (γw, νk.γc) $$ Hpend with #Hpin
  ihave #Hconv := walLbF_conv_fresh γf γw νk.γc w0 hns $$ Hpin Hbp H0
  imodintro
  imod I.crash γw γf νk md $$ Hl Hh Hpin Ht Hcw Hcr with ⟨HCD, %a', %cid, %Hs, %n, %j, %σ, %hc, Har, HF⟩
  obtain ⟨hmd', hfh, hnj, hj, hσ⟩ := hc
  obtain ⟨hnl, hfl⟩ := I.floor Hs n hfh
  have hf : walP1Fact cl id md Hs n 0 := ⟨hmd, hnl, fun h => absurd h (Nat.lt_irrefl 0), hfl⟩
  icases walP1_cutRest a' cl id cid md hmd' Hs n 0 j σ hf hnj hj hσ $$ HF with ⟨Hrep, %hend⟩
  imodintro
  iexists γd, γf, γw, νk, md, walAbsOfHist md (Hs.take j) j
  iframe Hbd Hh Hpin Hconv HCD
  isplitr
  · ipureintro; exact hνk
  rcases hend with ⟨he, -⟩ | ⟨hs, hcs, hsb | hfr⟩
  · ileft
    isplitr
    · ipureintro; exact he
    iunfold walRestWP1
    iexists a'
    iframe Har Hrep
  · iright; ileft
    iexists σ
    isplitr
    · ipureintro; exact ⟨hs, hcs, hsb⟩
    iapply walRestWP1_saved ℓ _ hs
    iunfold walRestWP1
    iexists a'
    iframe Har Hrep
  · iright; iright
    subst hfr
    isplitr
    · ipureintro; exact ⟨hs, hcs⟩
    iapply walRestWP1_saved ℓ _ hs
    iunfold walRestWP1
    iexists a'
    iframe Har Hrep

#print axioms walP1_gate

end gate

end WalP1Gate
end Skel
end etcd_dist
end EtcdGrove
end Perennial
