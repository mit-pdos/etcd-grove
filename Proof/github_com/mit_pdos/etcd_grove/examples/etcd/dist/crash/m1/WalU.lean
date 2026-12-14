/- Lean-first (no Rocq counterpart).

**The unborn WAL store's realization** (milestone 1, row C1 of `notes/crash-dev/obligations.md`; d4 hSC, 2026-12-11;
design `notes/crash-dev/design.md` §3 "the unborn representation", Task 1's findings F1-F5,
`/shared/tmp/etcd-grove-d4/hsc/m1-walu-handoff.md`). The skeleton's `WalUI` (`skel/Specs/BootOps.lean`), the WAL at rest
`RestW`, and the pre-handover part `PreW` (`skel/FacadeImage.lean`), for the member whose WAL directory is `dir`.

* **At rest** (`walRestW dir L w`, I-W/I-F; `wal.go:102-283`, `unsaved.go:105-120`): an area `a` of generation `L` at
  `dir` (the file system does not fail on it, F3: `FsNoErr`, the deployment's `etcdFsNoErr`), its exclusive rows
  (`walAreaFreshAK`), its persistent invariants (`walAreaInv`), its crash token, and the WAL's closed representation
  `walRestRep a w`: at `none` no WAL, or a blank one, named or not, **clean** (F1: `Discard`'s rename and `Create`'s
  rename may be lost or kept by a crash, `unsaved.go:114-117`, `wal.go:227-269`); at `made md [] 0` a blank WAL, clean,
  of metadata `md`; at `made md (c :: H) m` (raftcrash piece 2) a WAL with `Save`s, closed and at rest (`walFilesK`:
  named, synced to its history's end), which a crash past `StartNode` leaves and `ImgR.Specs.walOpen` opens. (G1, ledger
  W45 Addendum 9) The torn blank WAL (area D, `walFilesZ`, not clean) at `made md [] 0`, and at `none` the unnamed one a
  `Discard` of it leaves (`Robust.walNoneT`). The fresh store never runs on a saved WAL (`walRunRep`'s saved arm is
  `False`); on a torn one `Unsaved` may answer other than `(true, nil)`, and the store is then `walHardU` (crash-safe:
  the files stay in the invariant).
* **Running** (`storeInv`): the invariant `walStoreUN` holds the store's half of `walAbsU γw`, the WAL's representation
  `walRunRep` (the rest one, or after `Create`'s commit the WAL open as `h`, `walHistH h [] true`), the area's crash token,
  and two phase bits: `seen` (half `γs`: `Exist` answered `true`, so a WAL is there, `bootstrap.go:75-89`) and `handed`
  (half `γc`: `Create` committed and handed the client the mark `walHandedU`, `wal.go:279-283`); after a crash, the crash
  token `token γt` (`PreW`) closes it.
* **Auxiliary names from `γw`** (a realization choice, no statement change): `WalUI` indexes everything by `γw`, the name
  of `walAbsU`'s ghost variable; the store's other names `γt`, `γs`, `γc` are read off it (`auxOf γw`, through
  `Nat.unpair`), and the allocation (`walU_alloc`) picks `γw` among the infinitely many names that encode them
  (`ghostVar_alloc_strong`).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK
public import GooseLang.Ext.Fs.TreeSharedRoots
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateFree
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv
public import Perennial.Ghost.DGhostVar
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PreLone

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs
open Perennial.EtcdGrove.Robust (WalAbs walRepC walAreaInv walAbsCrash walReadsOf walReadsOf_length walNz)

/-! ## Auxiliary names

(ledger 2026-12-13, W45 decision P1, item P1.a; I-W.) A store's name `γw` encodes two families of auxiliary names:
- `auxOf γw : Aux`, **the store's names in every phase**, W33's layout (`real/WalKeepR.lean`): the crash token `.1`, the
  pin `.2.1 : Nat × HandV` (W33's `PinR`), the handed bit `.2.2.1 : HandV`, the bind record `.2.2.2.1` and the history
  record `.2.2.2.2` (`dghostVar`s, W33's `storeBindR`/`histRecR`). The unborn store (`walU_alloc`) allocates them at these
  types, the pin and the two records owned in its body (`w33SlotsU`), so that one store, W33's, can hold them from the
  allocation on.
- `auxUOf γw : AuxU`, **the unborn phase's own names**: its pin `.1 : Nat × Bool × Bool × Option (List w8)`, the lend
  record `.2.1 : GName × GName × GName × List GName` (whole: `walUnlentU`; discarded at the lend at the deposit's names,
  `storeKitU`, ledger W45 Addendum 11), the not-lent token `.2.2.1` (`lendArm`) and the release token `.2.2.2` (`relArm`,
  WAL lead 26: `preW` holds it until the handover, which swaps it into the kit for the loop's view). -/

/-- The store's auxiliary names in every phase (W33's layout): the crash token's, the pin's, the handed bit's, the bind
record's, the history record's. -/
abbrev Aux : Type := GName × GName × GName × GName × GName

/-- The unborn phase's own auxiliary names: its pin's, the lend token's, the not-lent token's, the release token's. -/
abbrev AuxU : Type := GName × GName × GName × GName

/-- The code of the auxiliary names `x` at the index `k` (an injective map into the names). -/
def auxCode (x : Aux × AuxU) (k : Nat) : GName := (Pos.Countable.encode (x, k)).toNat

theorem auxCode_inj {x y : Aux × AuxU} {k l : Nat} (h : auxCode x k = auxCode y l) : x = y ∧ k = l := by
  have h1 : (x, k) = (y, l) := Pos.encode_inj (Pos.Pos_toNat_inj h)
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- The names that encode both families `x`: infinitely many (`encodesU_infinite`). -/
def encodesU (x : Aux × AuxU) (γw : GName) : Prop := ∃ k, γw = auxCode x k

/-- The names that encode the every-phase names `x`, with any unborn names. -/
def encodes (x : Aux) (γw : GName) : Prop := ∃ y, encodesU (x, y) γw

open Classical in
/-- Both families of auxiliary names a store's name `γw` encodes. -/
def auxAll (γw : GName) : Aux × AuxU :=
  if h : ∃ x, encodesU x γw then Classical.choose h else ((0, 0, 0, 0, 0), (0, 0, 0, 0))

/-- The store's every-phase auxiliary names (W33's layout). -/
def auxOf (γw : GName) : Aux := (auxAll γw).1

/-- The unborn phase's own auxiliary names. -/
def auxUOf (γw : GName) : AuxU := (auxAll γw).2

theorem auxAll_of_encodesU {x : Aux × AuxU} {γw : GName} (h : encodesU x γw) : auxAll γw = x := by
  have he : ∃ x, encodesU x γw := ⟨x, h⟩
  unfold auxAll
  rw [dite_eq_left_of_eq_true (eq_true he)]
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := Classical.choose_spec he
  exact (auxCode_inj (hl.symm.trans hk)).1

theorem auxOf_of_encodes {x : Aux} {γw : GName} (h : encodes x γw) : auxOf γw = x := by
  obtain ⟨y, hy⟩ := h
  unfold auxOf; rw [auxAll_of_encodesU hy]

theorem auxUOf_of_encodesU {x : Aux} {y : AuxU} {γw : GName} (h : encodesU (x, y) γw) : auxUOf γw = y := by
  unfold auxUOf; rw [auxAll_of_encodesU h]

theorem encodesU_infinite (x : Aux × AuxU) : PredInfinite (encodesU x) := by
  intro xs
  refine Classical.byContradiction fun hne => ?_
  have hsub : ((List.range (xs.length + 1)).map (auxCode x)) ⊆ xs := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact Classical.byContradiction fun hn => hne ⟨_, ⟨k, rfl⟩, hn⟩
  have hnd : ((List.range (xs.length + 1)).map (auxCode x)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.nodup_range.imp fun {a b} hab e => hab (auxCode_inj e).2
  have := List.Nodup.length_le_of_subset hnd hsub
  simp at this
  omega

theorem encodes_infinite (x : Aux) : PredInfinite (encodes x) := by
  intro xs
  obtain ⟨γ, hγ, hn⟩ := encodesU_infinite (x, ((0, 0, 0, 0) : AuxU)) xs
  exact ⟨γ, ⟨_, hγ⟩, hn⟩

/-! ## The member's WAL location -/

/-- **The member's WAL location** (fixed for the member's life: its WAL directory, `srvWalDirOf cfg.DataDir`,
`server/config/config.go:300-352`). The area's roots, root and root inode are the generation's
(`memberAreasFresh0`'s existential area; a crash keeps them, `walInv_crash`'s `W'.roots = R`), recorded only as the
root's membership. -/
structure WalLoc where
  dir : GoString
  /-- The member's data directory (`cfg.DataDir`; the WAL directory is `dd/member/wal`, `config.go:300-352`), a
  root of the machine, outside the WAL's area (the crash splits the tree between them, `walU_crashGlue`). -/
  dd : GoString
  dd_ne : ∀ r, WalFs.InArea r dir go!"wal" → dd ≠ r

/-- The area `a` is at the location `ℓ`, its root one of its roots, the data directory another. -/
def WalLoc.ok [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {GF : BundledGFunctors} (ℓ : WalLoc)
    (a : WalA GF) : Prop :=
  a.dir = ℓ.dir ∧ (a.r, a.jr) ∈ a.R ∧ ∃ jd, (ℓ.dd, jd) ∈ a.R

/-! ## The representations -/

section reps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The handed bit's value** (I-W; `wal.go:279-283`): `none` before `Create`'s commit; after it, the open WAL's
incarnation, history authority and metadata (`walHistLendU` reads them, `bootstrap.go:677-681`). -/
abbrev HandV : Type := Option (Nat × GName × List w8)

/-- **The WAL at rest over the area `a`** (I-W, I-F; see the file header): at `none` no WAL, a blank clean one, or
(G1, ledger W45 Addendum 9) an unnamed one that wrote nothing, not known clean (`Robust.walNoneT`: what a crash of a
`Discard` of torn content leaves, `walUnn_crash_none`); at `made md [] 0` a blank clean WAL of metadata `md`, named
durably (`walNamed`: a crash keeps it, `walNamed_crash_keep`; its view named once the pin's `x` is set, `Exist`'s probe),
or (G1) the closed files of a history that wrote nothing (`walFilesZ`: named, synced, **not clean**), which a crash in
the middle of the first `Save` leaves (`wal.go:1489`, frames written, the sync at `:1540` not reached); at
`made md (c :: H) m` (raftcrash piece 2, 2026-12-11: a WAL with `Save`s, what a crash of a member past `StartNode`
leaves, `wal.go:1521-1533`) `walRepC`'s saved arm without its code-held part `walFilesH` (the lock token and the WAL
directory's half call permission, which `walAreaFreshAK`'s unlocked token and root call permission hold: the WAL
directory's call key is the root's, `memberCrash.walDir_callKey`): its closed files `walFilesK` at a history `Hs` the
abstract one describes (`walReadsOf`), synced to `|Hs|`, so at rest (`walRestRep_rest`). -/
def walNoneL (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoWriteD d⌝ ∗
    (⌜o = none⌝ ∨ (WalFs.walCleanI a.dir i ∗ ⌜∀ d, o = some d → walNoSaveD d⌝) ∨
      (⌜∀ d, o = some d → d.named = false⌝ ∗ WalFs.walPreLone a.W a.dir)))

instance walNoneL_timeless (a : WalA GF) : Timeless (walNoneL a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walNoneL; infer_instance

/-- `walNoneL` is `Robust.walNoneT` with the pre-crash histories' shape (`WalFs.walPreLone`) in its unnamed arm. -/
theorem walNoneL_T (a : WalA GF) : walNoneL a ⊢ Robust.walNoneT a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walNoneL Robust.walNoneT
  iintro ⟨%i, %o, Hd, %ho, Hc⟩
  iexists i, o
  iframe Hd
  isplitr
  · ipureintro; exact ho
  icases Hc with (%hn | ⟨#Hcl, %hs⟩ | ⟨%hu, -⟩)
  · ileft; ipureintro; exact hn
  · iright; ileft; iframe Hcl; ipureintro; exact hs
  · iright; iright; ipureintro; exact hu

/-- `Robust.walRepC .none` (absent, or clean) is a `walNoneL` (its first two disjuncts). -/
theorem walRepC_noneL (a : WalA GF) : Robust.walRepC a .none ⊢ walNoneL a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [Robust.walRepC]
  unfold walNoneL
  iintro ⟨%i, %o, Hd, %ho, (%hn | #Hcl)⟩
  · iexists i, o; iframe Hd; isplitr; · ipureintro; exact fun d hd => (ho d hd).toW
    ileft; ipureintro; exact hn
  · iexists i, o; iframe Hd; isplitr; · ipureintro; exact fun d hd => (ho d hd).toW
    iright; ileft; iframe Hcl; ipureintro; exact ho

/-- (W02 `hVseTorn`, #92; ledger 2026-12-14 "I-W · W02") The torn blank arm and the unnamed arm (`walNoneL`) carry
`WalFs.walPreLone a.W a.dir`: every pre-crash history element of the WAL's directory this generation is `snapLone`, so
`ValidSnapshotEntries`' torn disjunct reads `(0, 0)` (`walHardU_vse`). -/
def walRestRep (a : WalA GF) : WalAbs → IProp GF
  | .none => let _ := hG; walNoneL a
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
          WalFs.walNamed a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
        (∃ (i : Nat) (σ : StorContents) (id cid : w64), Robust.walFilesZ a id cid i σ ∗ ⌜md = walMetaEnc id cid⌝ ∗
          WalFs.walPreLone a.W a.dir)))
  | .made md (c :: H) m =>
      iprop(∃ (i : Nat) (σ : StorContents) (id cid : w64) (Hs : WalHist), walFilesK a id cid i σ Hs false ∗
        ⌜md = walMetaEnc id cid ∧ m = (walNz Hs).length ∧ c :: H = walReadsOf Hs⌝)

/-- **The torn blank WAL, running** (G1, ledger W45 Addendum 9; I-W, I-F): `walRestRep`'s torn arm at the pinned
incarnation `i`, the files `walFilesZ`, or, once `Exist`'s probe set the pin's `x`, with the view raised to named
(`walFilesKN`, `walFilesK_raise`). -/
def walTornRun (a : WalA GF) (i : Nat) (x : Option (List w8)) (md : List w8) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (σ : StorContents) (id cid : w64), ⌜md = walMetaEnc id cid⌝ ∗
    ((⌜x = none⌝ ∗ Robust.walFilesZ a id cid i σ) ∨ Robust.walFilesKN a id cid i σ) ∗ WalFs.walPreLone a.W a.dir)

instance walTornRun_timeless (a : WalA GF) (i : Nat) (x : Option (List w8)) (md : List w8) :
    Timeless (walTornRun a i x md) := by
  unfold walTornRun; infer_instance

/-- **The running store's representation** (I-W, I-F): the rest one, or, at `made md [] 0`, the WAL open as `h` at
`Create`'s empty history (`wal.go:279-283`: `walHistH h [] true`, clean). At the pin `(i, p)`: the incarnation `i` of
`dir` (`Exist`'s and `Unsaved`'s updates name it before the call, `wal/Exist.lean`) and whether a WAL is there (`p`:
`Exist`'s `true` under F3 says so, `bootstrap.go:75-89`); the open arm only once `Create` committed (the handed bit
`c`). (WAL lead 49, option (A)'s carry) A clean WAL the rename created this generation (the pin's `x` set) carries
`walPreZ` (`Create`'s commit mints it), and so does the open arm: the lent residue's crash needs it. A WAL with `Save`s is never the fresh store's (`False`): the fresh path runs only on a WAL with none (`SkelK.armU`,
`ImgR.bootOnly`'s `RestW`); a saved WAL is opened by `ImgR.Specs.walOpen`. -/
def walRunRep (a : WalA GF) (i : Nat) (p : Bool) (c : HandV) (x : Option (List w8)) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗ ⌜(∀ d, o = some d → walNoWriteD d) ∧ o.isSome = p ∧
        ∀ md, x = some md → ∃ d, o = some d ∧ d.metadata = md⌝ ∗
        (⌜o = none⌝ ∨ (WalFs.walCleanI a.dir i ∗ (⌜x = none⌝ ∨ WalFs.walPreZ a.dir) ∗ ⌜∀ d, o = some d → walNoSaveD d⌝) ∨
          (⌜x = none ∧ ∀ d, o = some d → d.named = false⌝ ∗ WalFs.walPreLone a.W a.dir)))
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0 ∧ p = true⌝ ∗ ((⌜c = none⌝ ∗ ((∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
          WalFs.walNamed a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md ∧ (x.isSome = true → d.named = true)⌝) ∨
          walTornRun a i x md)) ∨
        (∃ h : WalH GF, ⌜c = some (h.γ.inc, h.γh, h.md)⌝ ∗ walHistH h [] true ∗ WalFs.walCleanI a.dir h.γ.inc ∗
          WalFs.walPreZ a.dir ∗ ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = md ∧ ∃ id cid : w64, md = walMetaEnc id cid⌝)))
  | .made _ (_ :: _) _ => iprop(False)

instance walRestRep_timeless (a : WalA GF) (w : WalAbs) : Timeless (walRestRep a w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestRep] <;> infer_instance

instance walRunRep_timeless (a : WalA GF) (i : Nat) (p : Bool) (c : HandV) (x : Option (List w8)) (w : WalAbs) :
    Timeless (walRunRep a i p c x w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRunRep] <;> infer_instance

omit sem wal_sem in
/-- The rest representation with no `Save` (`hu`: K1's `hist (αw w) = []`, `walOf_hist_nil`) is a running one, at some
pin, not handed. -/
theorem walRunRep_of_rest (a : WalA GF) (w : WalAbs) (hu : w = .none ∨ ∃ md m, w = .made md [] m) :
    walRestRep a w ⊢ ∃ i p, walRunRep a i p (none : HandV) none w := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRep, walRunRep, walNoneL]
    iintro ⟨%i, %o, Hd, %ho, Hc⟩
    iexists i, o.isSome, o
    iframe Hd
    isplitr
    · ipureintro; exact ⟨ho, rfl, fun _ h => by cases h⟩
    icases Hc with (%hn | ⟨#Hcl, %hs⟩ | ⟨%hu, #Hl⟩)
    · ileft; ipureintro; exact hn
    · iright; ileft; iframe Hcl
      isplitr
      · ileft; ipureintro; first | rfl | trivial
      ipureintro; exact hs
    · iright; iright; iframe Hl; ipureintro; exact ⟨by trivial, hu⟩
  · simp only [walRestRep, walRunRep]
    iintro ⟨%hm, (⟨%i, %d, Hd, #Hcl, #Hn, %hd⟩ | ⟨%i, %σ, %id, %cid, HZ, %hmd, #Hl⟩)⟩
    · iexists i, true
      isplitr
      · ipureintro; exact ⟨hm, rfl⟩
      ileft; isplitr; ipureintro; trivial; ileft; iexists d; iframe Hd Hcl Hn
      ipureintro; exact ⟨hd.1, hd.2, fun h => by cases h⟩
    · iexists i, true
      isplitr
      · ipureintro; exact ⟨hm, rfl⟩
      ileft; isplitr; ipureintro; trivial; iright
      iunfold walTornRun
      iexists σ, id, cid
      iframe Hl
      isplitr
      · ipureintro; exact hmd
      ileft; iframe HZ; ipureintro; rfl
  · exfalso
    rcases hu with h | ⟨md', m', h⟩ <;> cases h

omit sem wal_sem in
/-- The running representation holds only a state with no `Save`. -/
theorem walRunRep_unsaved (a : WalA GF) (i : Nat) (p : Bool) (c : HandV) (x : Option (List w8)) (w : WalAbs) :
    walRunRep a i p c x w ⊢ ⌜w = .none ∨ ∃ md, w = .made md [] 0⌝ ∗ walRunRep a i p c x w := by
  rcases w with _ | ⟨md, _ | ⟨c', H⟩, m⟩
  · iintro H; isplitr
    · ipureintro; exact .inl rfl
    · iexact H
  · simp only [walRunRep]
    iintro ⟨%hm, Hr⟩
    obtain ⟨hm0, hp⟩ := hm
    subst hm0
    isplitr
    · ipureintro; exact .inr ⟨md, rfl⟩
    isplitr
    · ipureintro; exact ⟨rfl, hp⟩
    iexact Hr
  · simp only [walRunRep]
    iintro H; iexfalso; iexact H

/-- The WAL area's pure facts (`walAreaFreshAK`'s): the WAL directory in the area, the root clean, the path covered. -/
def areaFacts (a : WalA GF) : Prop :=
  WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir

omit sem wal_sem in
theorem walAreaFreshAK_facts (a : WalA GF) (dir : GoString) :
    walAreaFreshAK a dir ⊢ ⌜areaFacts a⌝ ∗ walAreaFreshAK a dir := by
  iintro Ha
  iunfold walAreaFreshAK at Ha
  icases Ha with ⟨%hp, Hr⟩
  isplitr
  · ipureintro; exact hp.2
  iunfold walAreaFreshAK
  iframe Hr
  ipureintro; exact hp

omit sem wal_sem in
/-- The area's receipt bound (`walAreaOk`'s). -/
theorem walAreaFreshAK_rb (a : WalA GF) (dir : GoString) :
    walAreaFreshAK a dir ⊢ ⌜ReceiptBoundLe GF (2 ^ 62)⌝ ∗ walAreaFreshAK a dir := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  iunfold walAreaFreshAK at Ha
  icases Ha with ⟨%hp, #Hok, Hr⟩
  ihave %hrb : ⌜ReceiptBoundLe GF (2 ^ 62)⌝ $$ [Hok]
  · iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨-, -, -, %h, -⟩
    ipureintro; exact h
  isplitr
  · ipureintro; exact hrb
  iunfold walAreaFreshAK
  iframe Hok Hr
  ipureintro; exact hp

/-- **The area's at-rest rows** (`walAreaFreshAK`'s, the area invariants, the crash token) at `dir`, with F3. -/
def walAreaRest (a : WalA GF) (ℓ : WalLoc) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(⌜ℓ.ok a ∧ Fs.FsNoErr⌝ ∗ walAreaInv a ∗ walAreaFreshAK a ℓ.dir ∗ WalFs.walCrashTok)

/-- **The WAL at rest in generation `L`** (`ImgR.RestW`; I-W, I-F; see the file header). -/
def walRestW (ℓ : WalLoc) (w : WalAbs) : IProp GF :=
  iprop(∃ a : WalA GF, walAreaRest a ℓ ∗ walRestRep a w)

/-! ## The store -/

/-- The store's namespace (disjoint from `memberUN`, `freshCellN`). -/
abbrev walStoreUN : Namespace := nroot .@ "etcdWalStoreU"

/-- Whether the abstract state is created (the pin's third component). -/
def walIsMade : WalAbs → Bool
  | .none => false
  | .made _ _ _ => true

/-- **W33's slots, reserved** (I-W; ledger 2026-12-13, W45 decision P1, item P1.a): the store's every-phase pin
`(auxOf γw).2.1` (W33's `PinR`, `Nat × HandV`), bind record `.2.2.2.1` and history record `.2.2.2.2` (W33's `storeBindR`,
`histRecR` types), whole and at some value. The unborn store holds them in every arm of its body, beside the area's
crash token, so that the one store (W33's `storeInvR`) can take them over when the records' values are known. -/
def w33SlotsU (γw : GName) : IProp GF :=
  iprop((∃ p : Nat × HandV, ghostVar (GF := GF) (auxOf γw).2.1 1 p) ∗
    (∃ v : GName × GName × GName × List GName, dghostVar (GF := GF) (auxOf γw).2.2.2.1 (DFrac.own 1) v) ∗
    (∃ v : WalHist × RaftState × GName × GName × GName, dghostVar (GF := GF) (auxOf γw).2.2.2.2 (DFrac.own 1) v))

instance w33SlotsU_timeless (γw : GName) : Timeless (w33SlotsU (GF := GF) γw) := by
  unfold w33SlotsU; infer_instance

/-- **The fresh lend's records in W33's slots** (I-W, I-R, I-S; WAL lead 17, ledger "W02's `hWh`: P1 fails …", W18'):
the bind record `(auxOf γw).2.2.2.1` discarded at the data store's names `γsd γf`, the deposit's commit name and crash
names (W33's `sdAtR`/`storeBindR`), and the history record `.2.2.2.2` discarded at the empty history and raft's
initial state with the deposit's share name and a shot one-shot (W33's `histRecR`, `allocatedR`). Persistent. The
lend's give sets them (`w33SlotsU_fresh`), when the deposit `νk` is known (`bootstrap.go:677-681`). -/
def freshRecU (γw γsd γf : GName) (νk : WalNamesK GF) : IProp GF :=
  iprop(dghostVar (GF := GF) (auxOf γw).2.2.2.1 DFrac.discard (γsd, γf, νk.γc, (0 : GName) :: (0 : GName) :: νk.x.toList) ∗
    ∃ γt γa : GName, dghostVar (GF := GF) (auxOf γw).2.2.2.2 DFrac.discard
      (([] : WalHist), RaftState.init, γt, γa, νk.γs) ∗ dghostVar (GF := GF) γa DFrac.discard true)

instance freshRecU_persistent (γw γsd γf : GName) (νk : WalNamesK GF) :
    Persistent (freshRecU (GF := GF) γw γsd γf νk) := by
  unfold freshRecU; infer_instance

/-- (I-W; WAL lead 17) **The give fills W33's slots** (`WalKeepR.freshSlotsR`'s records, without the pin and the torn
record): the whole slots set once at the deposit `νk` and the data store's names. -/
theorem w33SlotsU_fresh (γw γsd γf : GName) (νk : WalNamesK GF) :
    w33SlotsU (GF := GF) γw ⊢ |==> freshRecU γw γsd γf νk := by
  iintro H
  iunfold w33SlotsU at H
  icases H with ⟨-, ⟨%v, Hb⟩, %w, Hr⟩
  imod dghostVar_update (γsd, γf, νk.γc, (0 : GName) :: (0 : GName) :: νk.x.toList) (auxOf γw).2.2.2.1 v $$ Hb with Hb
  imod dghostVar_persist (auxOf γw).2.2.2.1 1 _ $$ Hb with #Hb
  imod (dghostVar_alloc (GF := GF) true) with ⟨%γa, Ha⟩
  imod dghostVar_persist γa 1 true $$ Ha with #Ha
  imod dghostVar_update (([] : WalHist), RaftState.init, γa, γa, νk.γs) (auxOf γw).2.2.2.2 w $$ Hr with Hr
  imod dghostVar_persist (auxOf γw).2.2.2.2 1 _ $$ Hr with #Hr
  imodintro
  iunfold freshRecU
  iframe Hb
  iexists γa, γa
  iframe Hr Ha

/-- **The store's core** (see the file header): the store's half of the abstract state, the representation at the
pin `(i, p, walIsMade w, x)` (`x`: `Create`'s metadata once its rename committed), the area's crash token with W33's
reserved slots (`w33SlotsU`), the pin's and the handed bit's halves, and the handed bit's fact (`c`: the state is
created). Timeless. -/
def storeCore (a : WalA GF) (γw : GName) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (w : WalAbs) (i : Nat) (p : Bool) (c : HandV) (x : Option (List w8)), walAbsU (GF := GF) γw (1 : Qp).half w ∗
    walRunRep a i p c x w ∗
    (WalFs.walCrashTok ∗ w33SlotsU γw) ∗ ghostVar (auxUOf γw).1 (1 : Qp).half (i, p, walIsMade w, x) ∗
    ghostVar (auxOf γw).2.2.1 (1 : Qp).half c ∗
    ⌜∀ v, c = some v → ∃ md, w = .made md [] 0⌝)

instance storeCore_timeless (a : WalA GF) (γw : GName) : Timeless (storeCore a γw) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeCore; infer_instance

/-- **The not-lent token** (I-R, I-W; the hSC lead's decisions of 2026-12-11, (c'')): the store holds it while the
created WAL's history is its own; the lend (`bootstrap.go:677-681`, raft's `StartNode` taking the WAL's empty history)
swaps it for the lend token `γk` (`walUnlentU`, which raft's state carries until then) and hands it to raft's lender
(`walLentR`). -/
def lendArm (γw : GName) : IProp GF := token (GF := GF) (auxUOf γw).2.2.1

/-- **The release token** (I-W, I-R; WAL lead 26, ledger "W02's `hView`", codex-1's ruling 7677097155): the pre-handover
part `preW` holds it until the fresh keep's handover (`server.go:531`), which swaps it into the lent store's kit for the
loop's half of the WAL view (`storeKitU`'s released arm). It records what crash recovery may assume: before the
release the kit holds the view (the pre-handover crash reads raft's initial state from it, `walU_lentCore`), after it
the code does. -/
def relArm (γw : GName) : IProp GF := token (GF := GF) (auxUOf γw).2.2.2

/-- **The store lent** (I-R, I-W; `bootstrap.go:677-681`: `newRaftNode` hands raft's durability the created WAL's
history, `walHistH h [] true`): `storeCore` at the created, open WAL `h` (`walRunRep`'s open arm) without the history,
which raft's durable invariant holds now. Timeless. (Ruling (C), WAL lead 6, 2026-12-13; I-W) Nor the store's half of
the abstract state: the lend gives it to raft's durability, allocated handed (`rnFreshAllocK_holds`). In its place, the
pin's second half, which the handle carried (`walHandleU`, `walHistLendU`): with the store's own, it refutes a handle's
pin half (`pinU_three`), so a lent store cannot meet the handle `walU_handle_md` reads. (WAL lead 17, 2026-12-13;
ledger "W02's `hWh`: P1 fails …") Without W33's reserved slots (`w33SlotsU`): the lend's give fills them once
(`w33SlotsU_fresh`, the records `freshRecU`), and the fresh crash keeps only the area's crash token. -/
def storeLent (a : WalA GF) (γw : GName) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (x : Option (List w8)) (h : WalH GF), ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, true, x) ∗
    WalFs.walCleanI a.dir i ∗ WalFs.walPreZ a.dir ∗
    WalFs.walCrashTok ∗ ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, true, x) ∗
    ghostVar (auxOf γw).2.2.1 (1 : Qp).half (some (h.γ.inc, h.γh, h.md) : HandV) ∗
    ⌜h.toWalA = a ∧ h.γ.inc = i ∧ ∃ id cid : w64, h.md = walMetaEnc id cid⌝)

instance storeLent_timeless (a : WalA GF) (γw : GName) : Timeless (storeLent a γw) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold storeLent; infer_instance

/-- **The deposit's names** (I-R, I-W; ledger W45 Addendum 11): the names of raft's durability's exclusive kit that the
lent store holds (`storeKitU`): its crash token, the stop's token, the loop's view and its `ok` token. The lend record
`(auxUOf γw).2.1` is discarded at them, so the store's kit and the lender's receipt (`walLentR`) name the same kit.
(WAL lead 84) It also names the deposit's committed-log list `νk.ν.cm`, so that the fresh code handle (the handover's
deposit, `codeWFL`) and the started node's take-back (`memberRn`) name the same log (`depRecU_agree`). -/
abbrev depNamesU (νk : WalNamesK GF) : GName × GName × GName × List GName :=
  (νk.tk, νk.ν.stop, νk.ν.view, [νk.ν.ok, νk.ν.cm])

/-- (I-W, I-R; WAL lead 84) **The lend record at the deposit `νk`**, discarded (persistent): `walLentR`'s and
`lendRecP`'s conjunct, named. -/
def depRecU (γw : GName) (νk : WalNamesK GF) : IProp GF :=
  dghostVar (GF := GF) (auxUOf γw).2.1 DFrac.discard (depNamesU νk)

instance depRecU_persistent (γw : GName) (νk : WalNamesK GF) : Persistent (depRecU (GF := GF) γw νk) := by
  unfold depRecU; infer_instance

instance depRecU_timeless (γw : GName) (νk : WalNamesK GF) : Timeless (depRecU (GF := GF) γw νk) := by
  unfold depRecU; infer_instance

/-- (I-W; WAL lead 84) **Two lend records at one store name the same committed log.** -/
theorem depRecU_agree (γw : GName) (νk νk' : WalNamesK GF) :
    ⊢ depRecU (GF := GF) γw νk -∗ depRecU γw νk' -∗ ⌜νk.ν.cm = νk'.ν.cm⌝ := by
  iintro H1 H2
  iunfold depRecU at H1 H2
  ihave %h := dghostVar_agree (auxUOf γw).2.1 _ DFrac.discard _ DFrac.discard $$ H1 H2
  ipureintro
  simp only [depNamesU, Prod.mk.injEq, List.cons.injEq] at h
  exact h.2.2.2.2.1

/-- **The deposit** (I-R, I-W; option (b), ledger W45 Addendum 11): what the lent store keeps of raft's durability from
the lend (`bootstrap.go:677-681`) to the fresh keep's handover: its crash token, the stop's token and the loop's half
of the WAL view at `rnViewK0` and the fresh flag with its `ok` token (`rnWalViewKF … rnViewK0 true`), at the names the
lend record holds discarded. Nothing is saved before `Start` (`server.go:531`): the view pins raft's durable state at
its initial value and the WAL's history empty. Timeless. (WAL lead 26, ledger "W02's `hView`") The view and its `ok`
token only until the fresh keep's handover, which releases them to the code and leaves the release token `relArm`
(one way: `preW`'s copy of it refutes the released arm until then). -/
def storeKitU (γw : GName) : IProp GF :=
  iprop(∃ (tk st vw ok cm : GName), dghostVar (GF := GF) (auxUOf γw).2.1 DFrac.discard (tk, st, vw, [ok, cm]) ∗
    token (GF := GF) tk ∗ token (GF := GF) st ∗
    ((ghostVar (GF := GF) vw (1 : Qp).half (rnViewK0, true) ∗ token (GF := GF) ok) ∨ relArm γw))

instance storeKitU_timeless (γw : GName) : Timeless (storeKitU (GF := GF) γw) := by
  unfold storeKitU relArm; infer_instance

/-- **The store's body**: its core and the not-lent token, or lent with the deposit (`storeKitU`; its discarded lend
record refutes `walUnlentU`). -/
def storeBody (a : WalA GF) (γw : GName) : IProp GF :=
  iprop((storeCore a γw ∗ lendArm γw) ∨ (storeLent a γw ∗ storeKitU γw))

instance storeBody_timeless (a : WalA GF) (γw : GName) : Timeless (storeBody a γw) := by
  unfold storeBody lendArm; infer_instance

/-- The lent store is created: the handed bit's other half at `none` refutes it. -/
theorem storeLent_none (a : WalA GF) (γw : GName) :
    ⊢ storeLent a γw -∗ ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) -∗ False := by
  iintro Hl Hc
  iunfold storeLent at Hl
  icases Hl with ⟨%i, %x, %h, -, -, -, -, -, Hc', -⟩
  icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hc Hc' with %he
  cases he

/-- (I-W; ruling (C)) **Three halves of the pin** cannot coexist. -/
theorem pinU_three (γw : GName) (v1 v2 v3 : Nat × Bool × Bool × Option (List w8)) :
    ⊢ ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half v1 -∗ ghostVar (auxUOf γw).1 (1 : Qp).half v2 -∗
      ghostVar (auxUOf γw).1 (1 : Qp).half v3 -∗ False := by
  iintro H1 H2 H3
  icases ghostVar_agree (auxUOf γw).1 _ _ _ _ $$ H1 H2 with %he
  subst he
  ihave H := (ghostVar_split_half (GF := GF) (auxUOf γw).1 1 v1).2 $$ [H1 H2]
  · iframe H1 H2
  icases ghostVar_valid_2 (auxUOf γw).1 _ _ _ _ $$ H H3 with %hv
  obtain ⟨hq, -⟩ := hv
  exfalso
  have h1 : (1 : Rat) + ((1 : Qp).half).val ≤ 1 := hq
  have := ((1 : Qp).half).2
  grind

/-- **The store's invariant**: its body, or after a crash the crash token `γt` (`PreW`). -/
def storeInv (a : WalA GF) (γw : GName) : IProp GF :=
  inv walStoreUN iprop(storeBody a γw ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1)

instance storeInv_persistent (a : WalA GF) (γw : GName) : Persistent (storeInv a γw) := by
  unfold storeInv; infer_instance

/-- **The store at the pin `v`** (exclusive: the area's per-call rows and the pin's other half). -/
def walStoreAt (ℓ : WalLoc) (γw : GName) (v : Nat × Bool × Bool × Option (List w8)) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜ℓ.ok a ∧ (letI := a.ext; Fs.FsNoErr)⌝ ∗ storeInv a γw ∗ walAreaInv a ∗
    walAreaFreshAK a ℓ.dir ∗ ghostVar (auxUOf γw).1 (1 : Qp).half v)

/-- **The area's per-call rows with the WAL's name free** (I-F; `walAreaFreshAK` with `walAreaResFree a.jr "wal"` for
`walAreaRes a.jr`): what an examined, uncreated store holds, so that `Create` (`wal.go:104-107`: its `Exist(dir)`)
cannot fail. `Exist`'s `false` (`wal/util.go` Exist, `bootstrap.go:75`) leaves the name free; `Discard`'s success
(`unsaved.go:114-117`, `bootstrap.go:96`) leaves `walAreaRes` with no WAL at the pin (`pf = false`), which the store
turns into the free name at `Create`'s first step (`walAreaRes_free_of_absentI`). -/
def walAreaFreshAKF (a : WalA GF) (dir : GoString) (pf : Bool) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗
      (WalFs.walAreaResFree a.jr go!"wal" ∨ (⌜pf = false⌝ ∗ WalFs.walAreaRes a.jr)) ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok)))

/-- **The store at the pin `v`, the WAL's name free** (`walStoreAt` over `walAreaFreshAKF`; I-F, see it). -/
def walStoreAtF (ℓ : WalLoc) (γw : GName) (v : Nat × Bool × Bool × Option (List w8)) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜ℓ.ok a ∧ (letI := a.ext; Fs.FsNoErr)⌝ ∗ storeInv a γw ∗ walAreaInv a ∗
    walAreaFreshAKF a ℓ.dir v.2.1 ∗ ghostVar (auxUOf γw).1 (1 : Qp).half v)

/-- **`walProbeU`** (`WalUI`; WAL r2's finding 3): the store as `alloc` hands it out, not yet examined, at any pin,
with the handed bit's other half (clear: `Create` sets it). -/
def walProbeU (ℓ : WalLoc) (γw : GName) : IProp GF :=
  iprop(∃ v, walStoreAt ℓ γw v ∗ ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))

/-- **`isWalStoreU`** (`WalUI`): the store examined and not created (`Exist`'s `false`, `Discard`'s return; what
`Create` takes): the pin's made bit clear, the WAL's name free in the area (`walStoreAtF`: `Create`'s `Exist(dir)`,
`wal.go:104-107`, then answers `false`; `bootstrapNewWAL` panics on `Create`'s error, `bootstrap.go:722-724`). -/
def isWalStoreU (ℓ : WalLoc) (γw : GName) : IProp GF :=
  iprop(∃ i p x, walStoreAtF ℓ γw (i, p, false, x) ∗ ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))

/-- **`walSeenU`** (`WalUI`; the linear-seen shape of the fix of 2026-12-11): the store after `Exist`'s `true`, its pin
saying a WAL is there (`bootstrap.go:75-89`). -/
def walSeenU (ℓ : WalLoc) (γw : GName) : IProp GF :=
  iprop(∃ i m x, walStoreAt ℓ γw (i, true, m, x) ∗ ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV))

/-- **`walHardU`** (`WalUI`; G1, ledger W45 Addendum 9; I-W, I-F): the store after `Unsaved` answered other than
`(true, nil)` (`bootstrap.go:89-101`: Go keeps the WAL and takes the `haveWAL` path): `walSeenU`'s store at the pinned
incarnation `i`, a WAL there, with the pin's witness that the WAL's reader stops at a torn record (`walTornI`) or a
hard stop (`walDecStopI`), as `wal.Unsaved.spec` records them (F12 (D1)). The files stay in the store's invariant (the
crash rebuilds the next generation's representation from it), so it is crash-safe, as `Robust.walWh`
(`BtFWalOps.lean`). -/
def walHardU (ℓ : WalLoc) (γw : GName) : IProp GF :=
  iprop(∃ (a : WalA GF) (i : Nat) (m : Bool) (x : Option (List w8)), ⌜ℓ.ok a ∧ (letI := a.ext; Fs.FsNoErr)⌝ ∗
    storeInv a γw ∗ walAreaInv a ∗ walAreaFreshAK a ℓ.dir ∗ ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
    ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop((WalFs.walTornI a.dir i ∨ WalFs.walDecStopI a.dir i) ∗
       □ (WalFs.walTornI a.dir i -∗ WalFs.walPreLone a.W a.dir))))

section bk
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`walHardBU`** (`WalUI`; G1): `walHardU` once `bootstrapBackend(cfg, true)` returned the record at `bkl`: the record
and its snapshot (what `bootstrapWALFromSnapshot` reads before its `Fatal`, `Robust.walTornBk`). -/
def walHardBU (ℓ : WalLoc) (γw : GName) (bkl : Loc) : IProp GF :=
  iprop(walHardU ℓ γw ∗ ∃ (bdq : DFrac) (bb : go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend) (sdq : DFrac)
    (so : Option SnapC), bkl ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗
    ⌜snapPairOf (so.map SnapC.model) = (W64 0, W64 0)⌝)

end bk

/-- **`walInvU`** (`WalUI`): the store's persistent part, what the keep holds for a crash. -/
def walInvU (ℓ : WalLoc) (γw : GName) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜ℓ.ok a ∧ (letI := a.ext; Fs.FsNoErr) ∧ areaFacts a ∧ ReceiptBoundLe GF (2 ^ 62)⌝ ∗
    storeInv a γw ∗ walAreaInv a)

instance walInvU_persistent (ℓ : WalLoc) (γw : GName) : Persistent (walInvU (GF := GF) ℓ γw) := by
  unfold walInvU; infer_instance

/-- **The area's persistent part at `a`** (I-W, I-F; `walInvU`'s without the store): at the location, F3, its pure
facts and receipt bound, its invariants. The open WAL's rows carry it to the lent token, so that a crash of the lent
store has its area (`walU_lentCore`). -/
def walAreaKeepU (ℓ : WalLoc) (a : WalA GF) : IProp GF :=
  iprop(⌜ℓ.ok a ∧ (letI := a.ext; Fs.FsNoErr) ∧ areaFacts a ∧ ReceiptBoundLe GF (2 ^ 62)⌝ ∗ walAreaInv a)

instance walAreaKeepU_persistent (ℓ : WalLoc) (a : WalA GF) : Persistent (walAreaKeepU (GF := GF) ℓ a) := by
  unfold walAreaKeepU; infer_instance

/-- **`walHandedU`** (`WalUI`; design §3's mark): the handed bit's half, set (`Create`'s commit). -/
def walHandedU (γw : GName) : IProp GF :=
  iprop(∃ v : Nat × GName × List w8, ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half.half (some v))

instance walHandedU_timeless (γw : GName) : Timeless (walHandedU (GF := GF) γw) := by
  unfold walHandedU; infer_instance

/-- **The client's key to the store's state at a crash** (I-W): before `Create`'s commit the client's half of the
abstract state `w` (`FreshSpecs.crashU`), after it the store's mark `walHandedU` (`crashR`, `wal.go:279-283`: the
state is then `made md [] 0`). -/
def walKeyU (γw : GName) (k : Bool) (w : WalAbs) : IProp GF :=
  if k then walHandedU γw else walAbsU (GF := GF) γw (1 : Qp).half w

/-- **The handed quarter at the open WAL `h`** (I-W; `wal.go:279-283`): the store's handed bit at `h`'s incarnation,
history authority and metadata (the handle's quarter; the client's `walHandedU` is another, the store holds half). -/
def handQ (γw : GName) (h : WalH GF) : IProp GF :=
  ghostVar (GF := GF) (auxOf γw).2.2.1 (1 : Qp).half.half (some (h.γ.inc, h.γh, h.md) : HandV)

/-- **`walHandleHoU`** (`WalUI`; the handover part of the handle, option (i) of 2026-12-11): what is left of the handle
once `walU.serverRows.law` handed out the open WAL (`wal.bootOkL`), the area's rows (`walAreaHeld`) and the lend: the
open WAL `h` at `w`, at the location, of the store `storeInv h.toWalA γw` (persistent). Milestone 1 never reaches
`Start`; milestone 2's `ImgR.walHandover.spec` (the run-time crash law, `walKeep_crash.spec`) may need more. -/
def walHandleHoU (ℓ : WalLoc) (γw : GName) (w : Loc) : IProp GF :=
  iprop(∃ h : WalH GF, ⌜h.w = w ∧ ℓ.ok h.toWalA⌝ ∗ storeInv h.toWalA γw)

instance walHandleHoU_persistent (ℓ : WalLoc) (γw : GName) (w : Loc) : Persistent (walHandleHoU (GF := GF) ℓ γw w) := by
  unfold walHandleHoU; infer_instance

/-- **`walHandleU`** (`WalUI`): the open WAL `h` `Create` returns (`wal.go:283`) at `w`: its volatile parts (the open
handle's share, the purge right), the area's per-call rows it gave back, the store's invariant, the handed quarter
(`handQ`) (`walU.serverRows.law` splits them, handing out `walHistLendU`). -/
def walHandleU (ℓ : WalLoc) (γw : GName) (w : Loc) : IProp GF :=
  iprop(∃ h : WalH GF, ⌜h.w = w ∧ ℓ.ok h.toWalA ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r⌝ ∗
    storage.walOpen h 1 ∗ walPurgeRight h ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
     iprop(Fs.osPathS h.R h.r (DFrac.own 1) h.jr ∗ WalFs.walAreaRes h.jr ∗
       Fs.osCallPerm (Fs.callKey h.R h.r) (1 : Qp).half)) ∗
    storeInv h.toWalA γw ∗ walAreaKeepU ℓ h.toWalA ∗ handQ γw h ∗
    -- (ruling (C), WAL lead 6) the pin's other half, to the lent store at the lend (`storeLent`)
    ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (h.γ.inc, true, true, some h.md))

/-- **`walHistLendU`** (`WalUI`; G2's one-shot lend of the created WAL's history to raft's durable invariant at
`StartNode`, `bootstrap.go:677-681`; the hSC lead's option (i) of 2026-12-11): the handed quarter at
the open WAL `hw` (which pins its incarnation, history authority and metadata to the store's), and the store's
invariant at `hw`'s area. -/
def walHistLendU (ℓ : WalLoc) (γw : GName) (hw : WalH GF) : IProp GF :=
  iprop(handQ γw hw ∗ storeInv hw.toWalA γw ∗ ⌜ℓ.ok hw.toWalA⌝ ∗ walAreaKeepU ℓ hw.toWalA ∗
    ghostVar (GF := GF) (auxUOf γw).1 (1 : Qp).half (hw.γ.inc, true, true, some hw.md))

/-- **The WAL's unlent evidence** (`ImgR.U`, the hSC lead's decision (c'') of 2026-12-11; I-R, I-W): the lend record
`γk`, whole, minted by the store's allocation; it travels with raft's state (`memberInvU`) until `StartNode`'s lend
(`bootstrap.go:677-681`) discards it at the deposit's names (ledger W45 Addendum 11). Exclusive; it refutes the store's
lent state (`storeKitU_unlent`). -/
def walUnlentU (γw : GName) : IProp GF :=
  iprop(∃ v : GName × GName × GName × List GName, dghostVar (GF := GF) (auxUOf γw).2.1 (DFrac.own 1) v)

instance walUnlentU_timeless (γw : GName) : Timeless (walUnlentU (GF := GF) γw) := by
  unfold walUnlentU; infer_instance

/-- The lent marker is persistent (its pieces are lower bounds; I-W): the lent token keeps it as a copy. -/
instance walLentAt_persistentU (h : WalH GF) (md : Perennial.EtcdGrove.Robust.WalMeta) (m : Nat) :
    Persistent (Perennial.EtcdGrove.Robust.walLentAt h md m) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold Perennial.EtcdGrove.Robust.walLentAt; infer_instance

/-- **The lent token** (`lentR`, indexed by the lent WAL `h` and the deposit's durability names `νk`; the hSC lead's
decisions of 2026-12-11, ledger W45 Addendum 11): the not-lent token the lend took from the store, the handed quarter
at `h`, the store's invariant, the area's persistent part at `h`'s area, and the lend record discarded at `νk`'s
deposit names (persistent: it pins the store's kit to `νk`), and the lent marker at mark 0
(`Robust.walLentAt h h.md 0`: the empty history's lower bound and the synced mark 0, taken at the lend; persistent;
what the store's lent residue `walLentImgK0` needs, ledger W45 Addendum 12). Raft's lender keeps it beside the
durability's receipt; the WAL's lent crash core takes it. -/
def walLentR (ℓ : WalLoc) (γw : GName) (h : WalH GF) (νk : WalNamesK GF) : IProp GF :=
  iprop(lendArm γw ∗ handQ γw h ∗ storeInv h.toWalA γw ∗ walAreaKeepU ℓ h.toWalA ∗
    dghostVar (GF := GF) (auxUOf γw).2.1 DFrac.discard (depNamesU νk) ∗
    Perennial.EtcdGrove.Robust.walLentAt h h.md 0)

/-- The deposit refutes the unlent evidence: the lend record discarded against it whole. -/
theorem storeKitU_unlent (γw : GName) : ⊢ storeKitU (GF := GF) γw -∗ walUnlentU γw -∗ False := by
  iintro Hk Hu
  iunfold storeKitU at Hk
  icases Hk with ⟨%tk, %st, %vw, %ok, %cm, Hr, -⟩
  iunfold walUnlentU at Hu
  icases Hu with ⟨%v, Hu⟩
  ihave %Hv := dghostVar_valid_2 (auxUOf γw).2.1 v (DFrac.own 1) _ DFrac.discard $$ Hu Hr
  exfalso
  have h := (DFrac.valid_own_op_discard (q := 1)).1 Hv.1
  exact absurd h (by simp)

/-- **`PreW`** (C13; I-W, I-F): the store's crash token `γt`, exclusive and timeless; the handover cell keeps it
until the handover, the crash spends it closing the store's invariant. -/
def preW (γw : GName) : IProp GF := iprop(token (GF := GF) (auxOf γw).1 ∗ relArm γw)

instance preW_timeless (γw : GName) : Timeless (preW (GF := GF) γw) := by
  unfold preW relArm; infer_instance

theorem preW_excl (γw : GName) : preW (GF := GF) γw ∗ preW γw ⊢ False := by
  unfold preW
  iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
  iapply token_exclusive $$ H1 H2

/-- (I-W; WAL lead 26) **The store's crash token alone**: what the fresh keep's crash takes after the handover spent
`preW`'s release token (`walU_freshKeepCrash`). -/
def preWT (γw : GName) : IProp GF := token (GF := GF) (auxOf γw).1

instance preWT_timeless (γw : GName) : Timeless (preWT (GF := GF) γw) := by
  unfold preWT; infer_instance

end reps

/-! ## The realization's families -/

section fam
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

include sem wal_sem package_sem in
/-- **`ImgR.FW`** for the member whose WAL directory is `dir` (C1). The client mask: everything but the store's
invariant and the WAL's own masks' complement (`WalFs.walAuMask` without `walStoreUN`). The handle is at the
generation's names in the deployment's Go context (`atCtx L`, where the code runs: its `storage.walOpen` is
`go.Semantics`'s). -/
def FW (ℓ : WalLoc) (L : GooseLocalGS GF) : WalUI GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  { walProbeU := walProbeU ℓ
    isWalStoreU := isWalStoreU ℓ
    walInvU := walInvU ℓ
    walSeenU := walSeenU ℓ
    walHandleU := fun γw w =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      walHandleU ℓ γw w
    walHandleHoU := fun γw w =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      walHandleHoU ℓ γw w
    walHandedU := walHandedU
    walHistLendU := walHistLendU ℓ
    -- (G1, ledger W45 Addendum 9) a torn first `Save`: the store kept, with the pin's witness
    walHardU := walHardU ℓ
    walHardBU := fun γw bkl =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      walHardBU ℓ γw bkl
    M := WalFs.walAuMask \ ↑walStoreUN }

/-- **`ImgR.RestW`** (C1). -/
def RestW (ℓ : WalLoc) (L : GooseLocalGS GF) (w : WalAbs) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  walRestW ℓ w

/-- **`ImgR.PreW`** (C13). -/
def PreW (L : GooseLocalGS GF) (γw : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  preW γw

include sem wal_sem package_sem in
/-- **`ImgR.WH`** (F4, `FreshSpecs.whEq` by `rfl`). -/
def WH (ℓ : WalLoc) (L : GooseLocalGS GF) (γw : GName) : IProp GF := (FW ℓ L).walHandedU γw

include sem wal_sem package_sem in
theorem whEq (ℓ : WalLoc) (L : GooseLocalGS GF) (γw : GName) : (FW ℓ L).walHandedU γw = WH ℓ L γw := rfl

/-- C13: `PreW` is timeless. -/
theorem PreW_timeless (L : GooseLocalGS GF) (γw : GName) : Timeless (PreW L γw) := by
  unfold PreW; infer_instance

end fam

/-! ## The allocation (C7, the WAL part of `FreshSpecs.alloc`) -/

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

omit sem wal_sem in
/-- **The store's allocation from the WAL at rest** (C7; I-W, I-F; design §3): the auxiliary names, then `γw` among
the names encoding them (`ghostVar_alloc_strong`), the store's invariant over the rest representation (seen and handed
bits clear), and the client's half, the store, its persistent part and its pre-handover token. -/
theorem walU_alloc (ℓ : WalLoc) (w : WalAbs) (E : CoPset) (hu : w = .none ∨ ∃ md m, w = .made md [] m) :
    ⊢ walRestW (GF := GF) ℓ w ={E}=∗
      ∃ γw : GName, walAbsU (GF := GF) γw (1 : Qp).half w ∗ walProbeU ℓ γw ∗ walInvU ℓ γw ∗ preW γw ∗
        walUnlentU γw := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro Hr
  iunfold walRestW at Hr
  icases Hr with ⟨%a, Har, Hrep⟩
  iunfold walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  icases walAreaFreshAK_facts a ℓ.dir $$ Hak with ⟨%hfa, Hak⟩
  icases walAreaFreshAK_rb a ℓ.dir $$ Hak with ⟨%hrb, Hak⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  ihave Hrun := walRunRep_of_rest a w hu $$ Hrep
  icases Hrun with ⟨%i, %pr, Hrun⟩
  imod (ghostVar_alloc (GF := GF) (i, pr, walIsMade w, (none : Option (List w8)))) with ⟨%γs, Hs⟩
  imod (ghostVar_alloc (GF := GF) (none : HandV)) with ⟨%γc, Hc⟩
  imod (dghostVar_alloc (GF := GF) ((0, 0, 0, []) : GName × GName × GName × List GName)) with ⟨%γk, Hk⟩
  imod token_alloc (GF := GF) with ⟨%γn, Hn⟩
  imod token_alloc (GF := GF) with ⟨%γr, Hr⟩
  -- W33's slots (P1.a): the pin at the WAL's incarnation, closed; the two records owned, at placeholder values
  imod (ghostVar_alloc (GF := GF) ((i, none) : Nat × HandV)) with ⟨%γp, Hp⟩
  imod (dghostVar_alloc (GF := GF) ((0, 0, 0, []) : GName × GName × GName × List GName)) with ⟨%γb, Hbd⟩
  imod (dghostVar_alloc (GF := GF) (([], RaftState.init, 0, 0, 0) : WalHist × RaftState × GName × GName × GName))
    with ⟨%γh, Hhr⟩
  imod (ghostVar_alloc_strong (GF := GF) w (encodesU ((γt, γp, γc, γb, γh), (γs, γk, γn, γr)))
    (encodesU_infinite ((γt, γp, γc, γb, γh), (γs, γk, γn, γr)))) with ⟨%γw, %hγ, Hw⟩
  have hx := auxOf_of_encodes ⟨_, hγ⟩
  have hxu := auxUOf_of_encodesU hγ
  icases (ghostVar_split_half (GF := GF) γs 1 (i, pr, walIsMade w, (none : Option (List w8)))).1 $$ Hs with ⟨Hs1, Hs2⟩
  icases (ghostVar_split_half (GF := GF) γc 1 (none : HandV)).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases (ghostVar_split_half (GF := GF) γw 1 w).1 $$ Hw with ⟨Hw1, Hw2⟩
  ihave Hinvu : |={E}=> storeInv a γw $$ [Hw1 Hrun Hct Hs1 Hc1 Hn Hp Hbd Hhr]
  · iunfold storeInv
    iapply inv_alloc
    inext
    ileft
    iunfold storeBody; ileft
    isplitr [Hn]
    · iunfold storeCore
      iexists w, i, pr, (none : HandV), (none : Option (List w8))
      rw [hx, hxu]
      iframe Hrun Hct Hs1 Hc1
      isplitl [Hw1]
      · iunfold walAbsU; iexact Hw1
      isplitl [Hp Hbd Hhr]
      · iunfold w33SlotsU; rw [hx]
        isplitl [Hp]; · iexists _; iexact Hp
        isplitl [Hbd]; · iexists _; iexact Hbd
        iexists _; iexact Hhr
      ipureintro; intro v h; cases h
    · iunfold lendArm; rw [hxu]; iexact Hn
  imod Hinvu with #Hinv
  imodintro
  iexists γw
  isplitl [Hw2]
  · iunfold walAbsU; iexact Hw2
  isplitl [Hak Hs2 Hc2]
  · iunfold walProbeU
    rw [hx]
    iexists (i, pr, walIsMade w, (none : Option (List w8)))
    iframe Hc2
    iunfold walStoreAt
    iexists a
    rw [hxu]
    iframe Hinv Hai Hak Hs2
    ipureintro; exact hp
  isplitr
  · iunfold walInvU
    iexists a
    iframe Hinv Hai
    ipureintro; exact ⟨hp.1, hp.2, hfa, hrb⟩
  isplitl [Ht Hr]
  · iunfold preW; iunfold relArm; rw [hx, hxu]; iframe Ht Hr
  · iunfold walUnlentU; rw [hxu]; iexists _; iexact Hk

end alloc

/-! ## The WAL's crash (the pure-WAL cores of C6 and C8) -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A blank clean WAL's crash image** (`walDiskAt_crash_clean_*`'s kept arm at the empty history): blank again. -/
theorem walNoSaveD_crash (d : WalDur) (hd : walNoSaveD d) (I : List (WalOpG WalEnt)) (k : Nat)
    (hI : walImg d.H 0 I) (hk : k ≤ min d.pur I.length) :
    I = [] ∧ walNoSaveD { d with H := I, cut := k, unl := min d.unl I.length, pur := min d.pur I.length } := by
  have hI0 := Perennial.EtcdGrove.Robust.walImg_nil (hd.1 ▸ hI)
  subst hI0
  obtain ⟨-, -, hm, hs, -⟩ := hd
  have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_trans hk (Nat.min_le_right _ _))
  exact ⟨rfl, rfl, hk0, hm, hs, Nat.min_zero _⟩

/-- **Closed files at rest cross a crash unchanged** (`walFilesK_crash` at the synced mark `|Hs|`, which is the
history's end: the kept prefix is the whole history, at the new generation's first incarnation `0`). -/
theorem walFilesK_rest_crash (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (i : Nat)
    (σ : StorContents) (Hs : WalHist) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walFilesK a id cid i σ Hs false ⊢
      walFilesK { a with W := W' } id cid 0 σ Hs false := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, HK⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  obtain ⟨hfc, -, hpur⟩ := hf
  have hfc' : walFilesFactsC id cid σ Hs d := by simpa using hfc
  obtain ⟨e, hr, hcl, hmono, hidx, hmd, hsz, hes, hsp⟩ := hfc'
  subst e
  icases walFilesK_crash a W' i d (walSrvHist d.H).length id cid hmd hsz hes hpur $$ [Hcs Hd Hsy Hn]
    with ⟨-, %j, %hj, Hf⟩
  · iframe Hcs Hd Hsy Hn
  have hdl : (walSrvHist d.H).length = d.H.length := by simp [walSrvHist]
  have hjj : j = (walSrvHist d.H).length := by omega
  subst hjj
  rw [List.take_length]
  iapply Hf
  ipureintro
  exact ⟨hr, hcl, hmono, hidx, hsp⟩

/-- **The store's representation crosses a crash** (C6's WAL core; I-W, I-F; `wal.go:102-283`, `unsaved.go:105-120`):
from the crash view, the representation at any seen bit gives the next generation's rest representation at a
`walAbsCrash` successor: `none` stays `none` (the WAL absent, or a blank clean one kept or dropped,
`walAbsent_crash_keep`, `walDiskAt_crash_clean_keep0`); `made md [] 0`, closed (`walDiskAt_crash_clean_named_keep`,
`walNamed_crash_keep`) or open as `h` at `Create`'s history (`walHistH_crash_blank_clean`), stays `made md [] 0`. -/
theorem walRunRep_crash (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (p : Bool) (c : HandV)
    (x : Option (List w8))
    (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walRunRep a i p c x w ⊢
      ∃ w', ⌜walAbsCrash w w'⌝ ∗ walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w' := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hr⟩
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · -- `none`
    simp only [walRunRep]
    icases Hr with ⟨%o, Hd, %hD, Hcl⟩
    iexists WalAbs.none
    isplitr
    · ipureintro; rfl
    simp only [walRestRep]
    rcases o with _ | d
    · ihave Hd : WalFs.walAbsentI (W := a.W) a.dir i $$ [Hd]
      · iunfold WalFs.walAbsentI; iexact Hd
      icases WalFs.walAbsent_crash_keep a.W W' a.dir i $$ Hcs Hd with ⟨-, Ha⟩
      unfold walNoneL
      iexists 0, none
      isplitl [Ha]
      · iunfold WalFs.walAbsentI at Ha; iexact Ha
      isplitr
      · ipureintro; intro d hd; cases hd
      ileft; ipureintro; rfl
    · icases Hcl with (%he | ⟨#Hcl, -, %hns⟩ | ⟨%hu, #Hl⟩)
      · cases he
      · have hd := hns d rfl
        ihave Hd : WalFs.walDiskAtI (W := a.W) a.dir i d $$ [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        icases WalFs.walDiskAt_crash_clean_keep0 a.W W' a.dir i d hd.1 $$ Hcs Hd Hcl with
          ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, %hIk, Hd', #Hcl'⟩)⟩
        · unfold walNoneL
          iexists 0, none
          isplitl [Ha]
          · iunfold WalFs.walAbsentI at Ha; iexact Ha
          isplitr
          · ipureintro; intro d hd; cases hd
          ileft; ipureintro; rfl
        · obtain ⟨hI0, hns'⟩ := walNoSaveD_crash d hd I k hIk.1 hIk.2
          unfold walNoneL
          iexists 0, some { d with H := I, cut := k, unl := min d.unl I.length, pur := min d.pur I.length }
          isplitl [Hd']
          · iunfold WalFs.walDiskAtI at Hd'; iexact Hd'
          isplitr
          · ipureintro; intro d' hd'; cases hd'; exact hns'.toW
          iright; ileft; iframe Hcl'
          ipureintro; intro d' hd'; cases hd'; exact hns'
      · -- (W02) the unnamed WAL, kept with the new generation's element (`walDiskAt_crash_any_keep0P`)
        have hd := hD.1 d rfl
        have hn := hu.2 d rfl
        ihave Hd : WalFs.walDiskAtI (W := a.W) a.dir i d $$ [Hd]
        · iunfold WalFs.walDiskAtI; iexact Hd
        icases WalFs.walDiskAt_crash_any_keep0P a.W W' a.dir i d $$ Hcs Hd with
          ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, %hIk, Hd', Hpre⟩)⟩
        · unfold walNoneL
          iexists 0, none
          isplitl [Ha]
          · iunfold WalFs.walAbsentI at Ha; iexact Ha
          isplitr
          · ipureintro; intro d hd; cases hd
          ileft; ipureintro; rfl
        · obtain ⟨hI, hk⟩ := hIk
          have hIz := WalFs.walImg_nzH hI hd.1
          ihave #Hl' := WalFs.walPreLone_crash a.W W' a.dir d.H (WalFs.snapLone_of_nzH_nil hd.1) $$ Hl Hpre
          unfold walNoneL
          iexists 0, some { d with H := I, cut := k, unl := min d.unl I.length, pur := min d.pur I.length }
          isplitl [Hd']
          · iunfold WalFs.walDiskAtI at Hd'; iexact Hd'
          isplitr
          · ipureintro
            intro d' hd'
            cases hd'
            obtain ⟨-, hc0, hm, hs, hp0⟩ := hd
            have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_trans hk (by rw [hp0]; exact Nat.min_le_left _ _))
            exact ⟨hIz, hk0, hm, hs, by rw [hp0]; exact Nat.zero_min _⟩
          iright; iright; iframe Hl'
          ipureintro
          intro d' hd'; cases hd'; exact hn
  · -- `made md [] m`
    simp only [walRunRep]
    icases Hr with ⟨%hm, Hr⟩
    obtain ⟨hm, -⟩ := hm
    subst hm
    iexists WalAbs.made md [] 0
    isplitr
    · ipureintro; exact ⟨0, Nat.le_refl _, Nat.le_refl _, rfl⟩
    simp only [walRestRep]
    isplitr
    · ipureintro; trivial
    icases Hr with (⟨-, (⟨%d, Hd, #Hcl, #Hn, %hd⟩ | HT)⟩ | ⟨%h, -, HH, #Hcl, -, %hh⟩)
    · -- closed
      ileft
      icases WalFs.walNamed_crash_keep a.W W' a.dir i d $$ Hcs Hd Hn with ⟨Hcs, Hd, #Hn'⟩
      icases WalFs.walDiskAt_crash_clean_named_keep a.W W' a.dir i d hd.1.1 $$ Hcs Hd Hn Hcl with
        ⟨-, %I, %k, %hIk, Hd', #Hcl'⟩
      obtain ⟨hI0, hns⟩ := walNoSaveD_crash d hd.1 I k hIk.1 hIk.2
      iexists 0, { d with H := I, cut := k, unl := min d.unl I.length, pur := min d.pur I.length }
      iframe Hd' Hcl' Hn'
      ipureintro; exact ⟨hns, hd.2.1⟩
    · -- torn (G1): the closed files, synced to their history, cross unchanged
      iright
      iunfold walTornRun at HT
      icases HT with ⟨%σ, %id, %cid, %hmd, HT, #Hl⟩
      ihave HZ : Robust.walFilesZ a id cid i σ $$ [HT]
      · icases HT with (⟨-, HZ⟩ | HN)
        · iexact HZ
        · iapply Robust.walFilesKN_K; iexact HN
      iunfold Robust.walFilesZ at HZ
      icases HZ with ⟨%Hs, HK, %hz⟩
      -- (W02) the new generation's element (`walPreH_crash`: the WAL is named), so its `walPreLone`
      iunfold walFilesK at HK
      icases HK with ⟨%d0, Hd0, #Hn0, Hsy0, %hf0⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hf0
      icases WalFs.walPreH_crash a.W W' a.dir i d0 $$ Hcs Hd0 Hn0 with ⟨Hcs, Hd0, Hpre⟩
      have hl0 : snapLone d0.H :=
        WalFs.snapLone_of_nzH_nil (Robust.walNzH_of_srvHist (by rw [hf0.1.1]; exact hz))
      ihave #Hl' := WalFs.walPreLone_crash a.W W' a.dir d0.H hl0 $$ Hl Hpre
      ihave HK : walFilesK a id cid i σ Hs false $$ [Hd0 Hsy0]
      · iunfold walFilesK; iexists d0; iframe Hd0 Hn0 Hsy0; ipureintro
        simp only [Bool.false_eq_true, ↓reduceIte]; exact hf0
      iexists 0, σ, id, cid
      isplitl [Hcs HK]
      · iunfold Robust.walFilesZ
        iexists Hs
        isplitl
        · iapply walFilesK_rest_crash L2 a W' id cid i σ Hs
          iframe Hcs HK
        ipureintro; exact hz
      isplitr
      · ipureintro; exact hmd
      iexact Hl'
    · -- open as `h` at `Create`'s empty history
      ileft
      obtain ⟨ha, -, hmd, id, cid, hid⟩ := hh
      subst ha
      icases walHistH_crash_blank_clean h W' $$ [Hcs HH Hcl] with ⟨-, %d', Hd', %hd', #Hn', #Hcl'⟩
      · iframe Hcs HH Hcl
      obtain ⟨hH, hcut, hm', hs, hp⟩ := hd'
      iexists 0, d'
      iframe Hd' Hcl' Hn'
      ipureintro
      exact ⟨⟨hH, hcut, ⟨id, cid, hm'.trans (hmd.trans hid)⟩, hs, hp⟩, hm'.trans hmd⟩
  · iexfalso
    irevert Hr
    simp only [walRunRep]
    iintro H
    iexact H

/-- At a state with no `Save` (`none` or `made md [] 0`), a crash changes nothing (`walAbsCrash`). -/
theorem walAbsCrash_unsaved {w w' : WalAbs} (hw : w = .none ∨ ∃ md, w = .made md [] 0) (h : walAbsCrash w w') :
    w' = w := by
  rcases hw with rfl | ⟨md, rfl⟩
  · exact h
  · obtain ⟨j, hj, hj', rfl⟩ := h
    simp at hj'
    subst hj'
    rfl

/-- At rest, a crash changes nothing: `walAbsCrash w w` (and `walAbsCrash_of_rest`: it is the only successor). -/
theorem walAbsCrash_refl_rest {w : WalAbs} (hr : w.rest) : walAbsCrash w w := by
  cases w with
  | none => rfl
  | made md H m =>
    simp only [Perennial.EtcdGrove.Robust.WalAbs.rest] at hr
    exact ⟨m, Nat.le_refl _, by omega, by rw [hr, List.take_length]⟩

omit sem wal_sem package_sem in
/-- The rest representation holds a state at rest (`m = |H|`). -/
theorem walRestRep_rest (a : WalA GF) (w : WalAbs) :
    walRestRep a w ⊢ ⌜w.rest⌝ := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · iintro -; ipureintro; trivial
  · simp only [walRestRep]
    iintro ⟨%hm, -⟩
    subst hm
    ipureintro; rfl
  · simp only [walRestRep]
    iintro ⟨%i, %σ, %id, %cid, %Hs, -, %hp⟩
    ipureintro
    obtain ⟨-, hm, hH⟩ := hp
    show m = (c :: H).length
    rw [hH, walReadsOf_length]; exact hm

/-- **The WAL at rest crosses a crash unchanged** (C8's WAL core; I-W: the representation is at rest,
`walRestRep_rest`, so its crash image is itself, `walAbsCrash_of_rest`): with no `Save`, by `walRunRep_crash`; with
`Save`s, by `walFilesK_rest_crash`. -/
theorem walRestRep_crash (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walRestRep a w ⊢
      walRestRep (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } w := by
  iintro ⟨Hcs, Hr⟩
  ihave %hr := walRestRep_rest a w $$ Hr
  have hu : (w = .none ∨ ∃ md m, w = .made md [] m) ∨ ∃ md c H m, w = .made md (c :: H) m := by
    rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
    · exact .inl (.inl rfl)
    · exact .inl (.inr ⟨md, m, rfl⟩)
    · exact .inr ⟨md, c, H, m, rfl⟩
  rcases hu with hu | ⟨md, c, H, m, rfl⟩
  · ihave Hr := walRunRep_of_rest a w hu $$ Hr
    icases Hr with ⟨%i, %p, Hr⟩
    icases walRunRep_crash L2 a W' i p (none : HandV) none w $$ [Hcs Hr] with ⟨%w', %hc, Hr'⟩
    · iframe Hcs Hr
    have e := Perennial.EtcdGrove.Robust.walAbsCrash_of_rest hr hc
    subst e
    iexact Hr'
  · simp only [walRestRep]
    icases Hr with ⟨%i, %σ, %id, %cid, %Hs, HK, %hp⟩
    iexists 0, σ, id, cid, Hs
    isplitl [Hcs HK]
    · iapply walFilesK_rest_crash L2 a W' id cid i σ Hs
      iframe Hcs HK
    · ipureintro; exact hp

end crash

/-! ## The crash glue (C6/C8: one `Fs` crash split between the WAL area and the data root) -/

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What the crash leaves the data root** (`dataIn`; the data side's input, `dataIdleFresh_crash12`'s and the born
arms' `crash3`'s; agreed with the hSC lead 2026-12-11): the new generation's claims on every directory outside the WAL
area (`bootRest`), with every directory under the data root `dd` among them, the shared mode's invariant at both
generations, the call-permission dispenser above the roots at the new one (`osAboveInv`, F-D4-4), the data root's call permission at the new one, and the crash's rest (its deleted files `D` none under
the data root). -/
def dataIn (L L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (R : Fs.Roots) (dd : GoString)
    (V' : Fs.Hist) : IProp GF :=
  iprop(∃ (D Js : List Fs.Ino), ⌜V'.2 = [] ∧ Fs.TreeWf R V'.now ∧
      (∀ jd, (dd, jd) ∈ R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js) ∧
      (∀ jd, (dd, jd) ∈ R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))⌝ ∗
    Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D true V' ∗
    Fs.osSharedInv (L := atCtx L) R ∗ Fs.osSharedInv (L := atCtx L') R ∗
    Fs.osCallPerm (L := atCtx L') (Fs.callKey R dd) 1 ∗ Fs.osInv (L := atCtx L') ∗ Fs.osAboveInv (L := atCtx L') ∗
    (∃ jd, ⌜(dd, jd) ∈ R⌝ ∗ Fs.osPathS (L := atCtx L') R dd (DFrac.own 1) jd) ∗
    [∗list] j ∈ Js, Fs.osNames (L := atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except [])))

/-- **The WAL area's crash, closed at the area's rows** (G3, ledger W45 Addendum 4; I-W, I-F; adapted from
`compCrash_treeClosed`, `crash/robust/CompCrashClosed.lean:73`): the area's persistent part and crash token, the WAL
area's crash (`walInv_crash`), the shared tree's (`crashRest_treeS'`) and the area's boot (`walBootCrash`) give the
crash view `walCrashWal a.W W'` and the new generation's area rows at `{ a with W := W' }` (`walAreaRest`: `walAreaOk`,
`walAreaRes`, the root's path and call permission, the unlocked token, the crash token, the root's durability carried,
`dirDurable_crash_keep`); the rest of the tree, the data root's, goes to the data side (`dataIn`). A caller closes
the rows with whatever representation its crash gives (`walRestW` at `walRestRep`, `walU_crashAreaD`; its torn
blank arm at a zero-write cut, `WalP1Gate.walP1_cutRest`). -/
theorem walU_crashAreaR (L L' : GooseLocalGS GF) (ℓ : WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (Rd : Fs.Roots) (a : WalA GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ walAreaKeepU ℓ a -∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCrashTok) -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗ Fs.osInv (L := atCtx L') -∗
      Fs.osSharedInv (L := atCtx L) Rd -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ={⊤}=∗
      dataIn L L' Q Rd ℓ.dd V' ∗ ∃ W' : WalFs.WalGS GF,
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
        walAreaRest (hG := ⟨G, atCtx L'⟩) { a with W := W' } ℓ := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro #Hkp Hct #Hcr #Hos #Hshd Hrest
  iunfold walAreaKeepU at Hkp
  icases Hkp with ⟨%hp, #Hai⟩
  obtain ⟨hloc, hfne, hfa, hrb⟩ := hp
  have henc := walSrvMr_encState_lt
  obtain ⟨hdir0, hr0, jd, hd⟩ := hloc
  have hne := ℓ.dd_ne
  have hloc : ℓ.ok a := ⟨hdir0, hr0, jd, hd⟩
  have hext : a.ext = Sf := a.has.sem_eq.symm.trans Hf.sem_eq
  obtain ⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  obtain ⟨hdir, hr, -⟩ := hloc
  simp only at hdir hr hext hfa
  subst hdir hext
  have hne := hne r hfa.1
  iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai
  icases Hai with ⟨#Hinv, #Hsh, #Hdd⟩
  imod Fs.osSharedInv_roots (L := atCtx L) R ⊤ (by simp) $$ Hsh with Hro1
  imod Fs.osSharedInv_roots (L := atCtx L) Rd ⊤ (by simp) $$ Hshd with Hro2
  icases Fs.osRoots_agree (L := atCtx L) R Rd $$ Hro1 Hro2 with %hRd
  subst hRd
  imod Fs.osSharedInv_rootsOk (L := atCtx L) R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod WalFs.walInv_crash walCodec walCodec_ok walSrvMr Q hQ ⟨G.gooseAllG⟩ (atCtx L) (atCtx L') W R jr r V' []
    (by simp) ⊤ (by simp) (by simp) $$ Hinv Hcr Hct Hsh Hrest
    with ⟨%W', %s', %D', Hcw, %hp, Hst, -, Hu, Hct', Hbf, Hrest⟩
  icases WalFs.dirDurable_crash_keep W W' r $$ Hcw Hdd with ⟨Hcw, #Hdd'⟩
  obtain ⟨hWR, -, -, hbd, hdr, hwf, hx, hfr, hD'⟩ := hp
  imod Fs.crashRest_treeS' Q (atCtx L) (atCtx L') (D' ++ []) V' R ⊤ (by simp) $$ Hsh Hrest
    with ⟨%hV2, Hsh', Hrest⟩
  iunfold Fs.osShared at Hsh'
  icases Hsh' with ⟨#Hsh1, #Hab, Hperms, -, Hall⟩
  imod WalFs.walBootCrash walCodec walCodec_ok walSrvMr (atCtx L') W' R jr r s' V' hV2 hRok hr hwf
    hbd hdr (WalFs.bootFo_of hx hfr) hrb henc hWR ⊤ (by simp) $$ Hos Hsh1 Hab Hst Hbf Hall
    with ⟨#Hok', Hres, -, Hall⟩
  have hjne : jd ≠ jr := by
    intro e; subst e
    exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd hr rfl))
  have hroot : ∀ jd', (ℓ.dd, jd') ∈ R → jd' = jd := fun jd' h' =>
    congrArg Prod.snd (FromMathlib.inj_on_of_nodup_map hRok.1 h' hd rfl)
  icases memberCrash.osCallPerms_two (hG := ⟨G, atCtx L'⟩) R ℓ.dd r ℓ.dd r jd jr hRok hd hr hne (.inl rfl)
    (.inl rfl) $$ Hperms with ⟨Hcd, Hcr'⟩
  imod Fs.osPathS_root (L := atCtx L') R r jr (DFrac.own 1) hr (E := ⊤) (by simp) $$ Hsh1 with Hps
  imod Fs.osPathS_root (L := atCtx L') R ℓ.dd jd (DFrac.own 1) hd (E := ⊤) (by simp) $$ Hsh1 with Hpd
  imodintro
  isplitl [Hrest Hcd Hall Hpd]
  · iunfold dataIn
    iexists D' ++ [], WalFs.bootRest V'.now jr
    iframe Hrest Hsh Hsh1 Hcd Hall Hos Hab
    isplitr [Hpd]
    rotate_left
    · iexists jd; iframe Hpd; ipureintro; exact hd
    ipureintro
    refine ⟨hV2, hwf, ?_, ?_⟩
    · intro jd' hjd' j hj
      rw [hroot jd' hjd'] at hj
      have hjd : jd ∈ V'.now := hwf.1 jd (.root ℓ.dd jd hd)
      exact crashK.mem_bootRest_desc hwf hr hd hjne hj (WalFs.tDesc_mem hwf hjd hj)
    · intro jd' hjd' i hi j b' hdesc hx'
      rw [hroot jd' hjd'] at hdesc
      rw [List.append_nil] at hi
      obtain ⟨J0, b0, a0, he0, hj0⟩ := hD' i hi
      obtain ⟨rfl, -⟩ := hwf.2.2.2.2 j b' J0 b0 _ hx' he0
      exact Perennial.EtcdGrove.tDesc_two_roots hwf hr hd hjne hdesc (.step _ _ _ .refl hj0)
  iexists W'
  iframe Hcw
  iunfold walAreaRest
  iframe Hct'
  isplitr
  · ipureintro; exact ⟨⟨rfl, hr, jd, hd⟩, hfne⟩
  isplitr
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.walAreaInv_of_ok L'
      ⟨_, semOk, has, W', Sio, sat, satL, cov, satM, R, jr, r, ℓ.dir, fits, covP⟩
    iframe Hok' Hdd'
  iunfold walAreaFreshAK
  iframe Hok' Hdd' Hres Hcr' Hps Hu
  ipureintro; exact ⟨rfl, hfa⟩

/-- **The WAL area's crash** (the file-system part of the crash glue; I-W, I-F; adapted from `compCrash_treeClosed`,
`crash/robust/CompCrashClosed.lean:73`): the area's persistent part and crash token, the representation's crash given
the crash view (`Hrc`: `walRunRep_crash` for the unlent store, the lent core's for the lent one), the WAL area's crash
(`walInv_crash`), the shared tree's (`crashRest_treeS'`) and the area's boot (`walBootCrash`) give the new generation's
area rows (`walAreaOk`, `walAreaRes`, the root's path and call permission, the unlocked token, the crash token, the
root's durability carried, `dirDurable_crash_keep`) and the representation; the rest of the tree, the data root's,
goes to the data side (`dataIn`). `walU_crashAreaR` closed at `walRestRep`. **Deferred form** (raftcrash piece 3, 2026-12-11): the crash view `walCrashWal a.W
W'` is handed out with the closing wand from the new generation's representation to `walRestW`, so that a caller whose
representation comes later (the lent store's, from raft's crash callback inside `walKeep_crashK`) can build it there.
`walU_crashAreaP` is this with the representation's crash run at once. -/
theorem walU_crashAreaD (L L' : GooseLocalGS GF) (ℓ : WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (Rd : Fs.Roots) (a : WalA GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ walAreaKeepU ℓ a -∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCrashTok) -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗ Fs.osInv (L := atCtx L') -∗
      Fs.osSharedInv (L := atCtx L) Rd -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ={⊤}=∗
      dataIn L L' Q Rd ℓ.dd V' ∗ ∃ W' : WalFs.WalGS GF,
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
        ∀ w, walRestRep (hG := ⟨G, atCtx L'⟩) { a with W := W' } w -∗ walRestW (hG := ⟨G, atCtx L'⟩) ℓ w := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hkp Hct Hcr Hos Hshd Hrest
  imod walU_crashAreaR L L' ℓ Q hQ V' Rd a $$ Hkp Hct Hcr Hos Hshd Hrest with ⟨Hin, %W', Hcw, Har⟩
  imodintro
  iframe Hin
  iexists W'
  iframe Hcw
  iintro %w Hrep
  iunfold walRestW
  iexists { a with W := W' }
  iframe Har Hrep

/-- **The WAL area's crash** (the file-system part of the crash glue; I-W, I-F; adapted from `compCrash_treeClosed`,
`crash/robust/CompCrashClosed.lean:73`): the area's persistent part and crash token, the representation's crash given
the crash view (`Hrc`: `walRunRep_crash` for the unlent store, the lent core's for the lent one), the WAL area's crash
(`walInv_crash`), the shared tree's (`crashRest_treeS'`) and the area's boot (`walBootCrash`) give the new generation's
area rows (`walAreaOk`, `walAreaRes`, the root's path and call permission, the unlocked token, the crash token, the
root's durability carried, `dirDurable_crash_keep`) and the representation; the rest of the tree, the data root's,
goes to the data side (`dataIn`; `walU_crashAreaD`). The crash view's callback may also give out `P` (the lent core: raft's initial state,
read in the same open of raft's durability that reads the WAL's history; the hSC lead's credit decision (ii),
2026-12-11). -/
theorem walU_crashAreaP (L L' : GooseLocalGS GF) (ℓ : WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (Rd : Fs.Roots) (a : WalA GF) (w0 : WalAbs) (P : IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ walAreaKeepU ℓ a -∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCrashTok) -∗
      (∀ W' : WalFs.WalGS GF, (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ={⊤}=∗
        ∃ w', ⌜walAbsCrash w0 w'⌝ ∗ walRestRep (hG := ⟨G, atCtx L'⟩) { a with W := W' } w' ∗ P) -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗ Fs.osInv (L := atCtx L') -∗
      Fs.osSharedInv (L := atCtx L) Rd -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ={⊤}=∗
      ∃ w', ⌜walAbsCrash w0 w'⌝ ∗ walRestW (hG := ⟨G, atCtx L'⟩) ℓ w' ∗ dataIn L L' Q Rd ℓ.dd V' ∗ P := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hkp Hct Hrc Hcr Hos Hshd Hrest
  imod walU_crashAreaD L L' ℓ Q hQ V' Rd a $$ Hkp Hct Hcr Hos Hshd Hrest with ⟨Hin, %W', Hcw, Hk⟩
  imod Hrc $$ Hcw with ⟨%w', %hwc, Hrep, HP⟩
  imodintro
  iexists w'
  isplitr
  · ipureintro; exact hwc
  iframe Hin HP
  iapply Hk
  iexact Hrep

/-- **The WAL area's crash** (`walU_crashAreaP` with nothing else given out). -/
theorem walU_crashArea (L L' : GooseLocalGS GF) (ℓ : WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (Rd : Fs.Roots) (a : WalA GF) (w0 : WalAbs) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ walAreaKeepU ℓ a -∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCrashTok) -∗
      (∀ W' : WalFs.WalGS GF, (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ={⊤}=∗
        ∃ w', ⌜walAbsCrash w0 w'⌝ ∗ walRestRep (hG := ⟨G, atCtx L'⟩) { a with W := W' } w') -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗ Fs.osInv (L := atCtx L') -∗
      Fs.osSharedInv (L := atCtx L) Rd -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ={⊤}=∗
      ∃ w', ⌜walAbsCrash w0 w'⌝ ∗ walRestW (hG := ⟨G, atCtx L'⟩) ℓ w' ∗ dataIn L L' Q Rd ℓ.dd V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hkp Hct Hrc Hcr Hos Hshd Hrest
  imod walU_crashAreaP L L' ℓ Q hQ V' Rd a w0 iprop(emp) $$ Hkp Hct [Hrc] Hcr Hos Hshd Hrest
    with ⟨%w', %hwc, Hr, Hin, -⟩
  · iintro %W' Hcw
    imod Hrc $$ Hcw with ⟨%w', %hwc, Hr⟩
    imodintro
    iexists w'
    iframe Hr
    ipureintro; exact hwc
  imodintro
  iexists w'
  iframe Hr Hin
  ipureintro; exact hwc


/-- **The crash glue** (C6's and C8's file-system step; I-W, I-F; adapted from `compCrash_treeClosed`,
`crash/robust/CompCrashClosed.lean:73`, to the unborn store): the store's invariant, closed with its crash token
`PreW` (the client's half pins its state `w`), gives its representation and the area's crash token; the WAL area's
crash (`walInv_crash`), the shared tree's (`crashRest_treeS'`) and the area's boot (`walBootCrash`) give the new
generation's area rows (`walAreaOk`, `walAreaRes`, the root's path and call permission, the unlocked token, the crash
token, the root's durability carried, `dirDurable_crash_keep`), and the representation crashes by `walRunRep_crash`;
the rest of the tree, the data root's, goes to the data side (`dataIn`). -/
theorem walU_crashGlue (L L' : GooseLocalGS GF) (ℓ : WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (Rd : Fs.Roots) (γw : GName) (k : Bool) (w : WalAbs) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ walInvU ℓ γw -∗ preW γw -∗ walUnlentU γw -∗ walKeyU γw k w -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗ Fs.osInv (L := atCtx L') -∗
      Fs.osSharedInv (L := atCtx L) Rd -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ={⊤}=∗
      ∃ w0 w', ⌜walAbsCrash w0 w' ∧ (k = false → w0 = w) ∧ (k = true → ∃ md, w0 = .made md [] 0) ∧
          (w0 = .none ∨ ∃ md, w0 = .made md [] 0)⌝ ∗
        walRestW (hG := ⟨G, atCtx L'⟩) ℓ w' ∗ dataIn L L' Q Rd ℓ.dd V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro #Hwi Hpre Hun Hw #Hcr #Hos #Hshd Hrest
  iunfold walInvU at Hwi
  icases Hwi with ⟨%a, %hp, #Hsi, #Hai⟩
  iunfold storeInv at Hsi
  imod inv_acc (show (↑walStoreUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hsi with ⟨Hi, Hclose⟩
  iunfold preW at Hpre
  icases Hpre with ⟨Hpre, -⟩
  imod Hi with (Hb | ⟨-, Ht2⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hpre Ht2
  iunfold storeBody at Hb
  icases Hb with (⟨Hb, -⟩ | ⟨-, Hk2⟩)
  rotate_left
  · iexfalso; iapply storeKitU_unlent $$ Hk2 Hun
  iunfold storeCore at Hb
  icases Hb with ⟨%w0, %i0, %p0, %cc, %x0, Hw0, Hrep, ⟨Hct, -⟩, -, Hhs, %hcc⟩
  icases walRunRep_unsaved a i0 p0 cc x0 w0 $$ Hrep with ⟨%hu0, Hrep⟩
  ihave %hk : ⌜(k = false → w0 = w) ∧ (k = true → ∃ md, w0 = .made md [] 0)⌝ $$ [Hw Hw0 Hhs]
  · cases k
    · iunfold walKeyU at Hw
      simp only [Bool.false_eq_true, ↓reduceIte]
      ihave %e := walAbsU_agree γw _ w _ w0 $$ Hw Hw0
      ipureintro; exact ⟨fun _ => e.symm, fun h => by cases h⟩
    · iunfold walKeyU at Hw
      simp only [↓reduceIte]
      iunfold walHandedU at Hw
      icases Hw with ⟨%v, Hw⟩
      icases ghostVar_agree (auxOf γw).2.2.1 _ _ _ _ $$ Hw Hhs with %he
      ipureintro; exact ⟨fun h => (by cases h), fun _ => hcc v he.symm⟩
  imod Hclose $$ [Hpre] with -
  · inext; iright; iframe Hcr Hpre
  imod walU_crashArea L L' ℓ Q hQ V' Rd a w0 $$ [] Hct [Hrep] Hcr Hos Hshd Hrest with ⟨%w', %hwc, Hr, Hin⟩
  · iunfold walAreaKeepU; iframe Hai; ipureintro; exact hp
  · iintro %W' Hcw
    imodintro
    iapply walRunRep_crash (atCtx L') a W' i0 p0 cc x0 w0
    iframe Hcw Hrep
  imodintro
  iexists w0, w'
  iframe Hr Hin
  ipureintro; exact ⟨hwc, hk.1, hk.2, hu0⟩

end glue

section isNone
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

include sem wal_sem in
/-- **`walU.isNone.law` at the store** (I-F, D3-13; `wal/util.go` `Exist`, `bootstrap.go:75`, `unsaved.go:114-117`):
an examined, uncreated store (`isWalStoreU`: the pin's made bit clear) is at no WAL. The store's invariant (opened at
any mask holding `walStoreUN`; its crashed arm refuted by `notCrashed`, the lent arm by the handed bit at `none`) holds
the pin's other half, at `walIsMade w0` for its half `w0` of the abstract state, so `w0 = none`, and the client's half
agrees with it. -/
theorem walU_isNone (ℓ : WalLoc) (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx) (E : CoPset)
    (hE : (↑walStoreUN : CoPset) ⊆ E) :
    walU.isNone.law (hG := ⟨G, atCtx L⟩) (FW ℓ L) E := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro γw w
  simp only [FW]
  iintro Hnc Hs Hw
  iunfold isWalStoreU at Hs
  icases Hs with ⟨%i, %p, %x, Hat, Hh⟩
  iunfold walStoreAtF at Hat
  icases Hat with ⟨%a, %ha, #Hsi, #Hai, Hak, Hpin⟩
  iunfold storeInv at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | ⟨Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeBody at Hb
  icases Hb with (⟨Hc, Hla⟩ | ⟨Hl, -⟩)
  rotate_left
  · iexfalso; iapply storeLent_none a γw $$ Hl Hh
  iunfold storeCore at Hc
  icases Hc with ⟨%w0, %i0, %p0, %cc, %x0, Hw0, Hrep, Hct, Hpin0, Hhs, %hcc⟩
  icombine Hpin Hpin0 gives %hpe
  iunfold walAbsU at Hw Hw0
  icombine Hw Hw0 gives %hwe
  have hm : walIsMade w0 = false := by
    obtain ⟨-, h⟩ := hpe
    simp only [Prod.mk.injEq] at h
    exact h.2.2.1.symm
  have hw0 : w0 = .none := by cases w0 <;> simp_all [walIsMade]
  obtain ⟨-, hww⟩ := hwe
  imod Hclose $$ [Hw0 Hrep Hct Hpin0 Hhs Hla] with -
  · inext; ileft
    iunfold storeBody
    ileft
    iframe Hla
    iunfold storeCore
    iexists w0, i0, p0, cc, x0
    iunfold walAbsU
    iframe
    ipureintro; exact hcc
  imodintro
  isplitr
  · ipureintro; rw [hww, hw0]
  iunfold walAbsU
  iframe Hnc Hw
  iunfold isWalStoreU
  iexists i, p, x
  iframe Hh
  iunfold walStoreAtF
  iexists a
  iunfold storeInv
  iframe Hsi Hai Hak Hpin
  ipureintro; exact ha

end isNone

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
