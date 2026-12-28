/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).** The WAL store during
a restart: from the closed saved WAL a crash leaves (the disjunct n4b adds to `walRep`'s non-empty arm, locally
`walClosedC`) to the open handle (`walRep h`), through `wal.Open`, `ReadAll`, `Repair` and `RecordSnapshotDrop`.

- `walRepR a γk γhw γnm`: the restart's representation. Closed (`walClosedK`, at the incarnation `iw` and history `Hs`
  pinned by `γk`, `dr` whether the drop record is written; the lock token and the half call permission are code's,
  `walFilesH`), or open (`walRep h` at the handle `h` chosen by the one-shot `γhw`). Timeless.
- `walStoreR_alloc`: a store over it from the closed state.
- `walStoreR_lent`: the store gives B4-R's lens `srvFilesLent walStoreN (walRW …) (walClosedRows a) (fun _ => True)`
  over the phase `WalRPh` (the abstract state with the pins), so B4-R's lent forms apply; `walStoreR_lentQ` the same at
  the witness `walRWQ` (code's witness with the run's keep slot's quarter `walHdlQ` of the handle's one-shot, S0
  reshape R3), the restart boot's lens.
- `walClosedRows_unl`, `walClosedRows_drop`: the lenses (`walRowUnl`, `walRowDrop`).
- The drop moves the abstract state by `walAbsDrop Hs` (one op appended, its contents the last ones, when the read left
  a drop pending; `m` unchanged: the drop record is not synced in the store).
- `walStoreR_handle`: the closed→open step (`bootstrap.walHandleStepK.law`), after which the store is
  `walStore walStoreN γw (walRep h) tok` (`inv_iff`, the one-shot refuting the closed arm). (S0 reshape R3) The
  one-shot `γhw` is split three ways: code's half (`walRW`), the store's quarter (closed and fresh arms) and the run's
  keep slot's quarter (out of the allocations); the shot takes all three (`walHdl_shootQ`).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalDropLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashCoreLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NamedRaise

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs go_etcd_io.raft.v3

/-! ## Pure: the drop record on the abstract state -/

section pure
variable [GooseExts]

/-- **The drop record's abstract step**: when the read leaves a drop pending (`walNeedsDrop Hs`), one op appended
whose contents are the last ones (`walRead_restartHist`); the mark unchanged (not synced in the store). -/
def walAbsDrop (Hs : WalHist) : WalAbs → WalAbs
  | .made md H m => .made md (if walNeedsDrop Hs then H ++ H.getLast?.toList else H) m
  | .none => .none

theorem walRestartHist_length_ge (Hs : WalHist) : Hs.length ≤ (walRestartHist Hs).length := by
  unfold walRestartHist; split <;> simp

theorem walRestartHist_take (Hs : WalHist) : (walRestartHist Hs).take Hs.length = Hs := by
  unfold walRestartHist; split <;> simp

theorem walRestartHist_length_le (Hs : WalHist) : (walRestartHist Hs).length ≤ Hs.length + 1 := by
  unfold walRestartHist; split <;> simp

end pure

section pureR
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- **The drop record's abstract history** (finding B's form): when a drop is pending, one entry appended, the last
one's contents (`walRead_restartHist`). -/
theorem walReadsOf_restartHist {Hs : WalHist} {σ : StorContents} (hne : Hs ≠ []) (hσ : walRead Hs = some σ) :
    walReadsOf (walRestartHist Hs) =
      if walNeedsDrop Hs then walReadsOf Hs ++ (walReadsOf Hs).getLast?.toList else walReadsOf Hs := by
  cases hd : walNeedsDrop Hs
  · simp only [walRestartHist, hd, Bool.false_eq_true, ↓reduceIte]
  simp only [↓reduceIte]
  have hlast : (walReadsOf Hs).getLast? = some σ := walReadsOf_getLast? (walNz_ne_nil_of_needsDrop hd) hσ
  rw [hlast]
  have e : walRestartHist Hs = Hs ++ [WalOpG.drop (walLastHS Hs)] := by simp [walRestartHist, hd]
  have hR := walRead_restartHist Hs
  rw [e] at hR ⊢
  rw [walReadsOf_snoc_writes Hs rfl, hR, hσ]
  rfl

/-- **The crash facts after the drop record**, from the files' facts at the dropped history: the prefixes from the
read history's length on are the read history and the dropped one. -/
theorem walOkFrom_restartHist {Hs : WalHist}
    (hr : (walRead (walRestartHist Hs)).isSome) (hcl : walCommitLe (walRestartHist Hs))
    (hmo : walCommitMono (walRestartHist Hs)) (hix : walIdxLe (2 ^ 61 - 1) (walRestartHist Hs))
    (hsp : SnapPos (walRestartHist Hs)) :
    walOkFrom Hs.length (walRestartHist Hs) := by
  intro j h1 h2
  rcases Nat.lt_or_ge j (walRestartHist Hs).length with hj | hj
  · have hjj : j = Hs.length := by have := walRestartHist_length_le Hs; omega
    subst hjj
    have hmo' := walCommitMono_take hmo Hs.length
    rw [walRestartHist_take] at hmo' ⊢
    have hsp' := SnapPos_take Hs.length hsp
    rw [walRestartHist_take] at hsp'
    rw [walRead_restartHist] at hr
    exact ⟨hr, (walCommitLe_restartHist Hs).1 hcl, hmo', walIdxLe_restartHist.1 hix, hsp'⟩
  · rw [List.take_of_length_le hj]
    exact ⟨hr, hcl, hmo, hix, hsp⟩

/-- (#92 d4 M′, finding 8) **The restart's open reads what the files read, at every prefix a crash may keep**: the opened
history (`walRestartHist Hs` after `RecordSnapshotDrop`, `Hs` before it) from the read history's length on reads
`walRead Hs` (the drop record leaves the read unchanged). -/
theorem walReadFrom_restart (Hs : WalHist) (dr : Bool) :
    walReadFrom Hs.length (if dr then walRestartHist Hs else Hs) (walRead Hs) := by
  intro j h1 h2
  cases dr
  · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    rw [List.take_of_length_le (by omega)]
  · simp only [↓reduceIte] at h2 ⊢
    rcases Nat.lt_or_ge j (walRestartHist Hs).length with hj | hj
    · have hjj : j = Hs.length := by have := walRestartHist_length_le Hs; omega
      subst hjj
      rw [walRestartHist_take]
    · rw [List.take_of_length_le hj, walRead_restartHist]

end pureR

/-! ## The handle's one-shot, in halves -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The handle's key type (`walHKey`). -/
abbrev WalHKeyT := Loc × (GName × GName × Nat × (GName × GName × GName × GName)) × List w8 × GName

/-- **The restart's handle not chosen yet**, a half (code's; the store's arms and the run's keep slot hold a quarter
each, `walHdlQ`: S0 reshape R3). -/
def walHdlP (γ : GName) : IProp GF := dghostVar γ (DFrac.own (1 : Qp).half) (none : Option WalHKeyT)

/-- **The restart's handle is `h`** (persistent). -/
def walHdlS (γ : GName) (h : WalH GF) : IProp GF := dghostVar γ DFrac.discard (some (walHKey h))

instance walHdlS_persistent (γ : GName) (h : WalH GF) : Persistent (walHdlS (GF := GF) γ h) := by
  unfold walHdlS; infer_instance

instance walHdlP_timeless (γ : GName) : Timeless (walHdlP (GF := GF) γ) := by
  unfold walHdlP; infer_instance

instance walHdlS_timeless (γ : GName) (h : WalH GF) : Timeless (walHdlS (GF := GF) γ h) := by
  unfold walHdlS; infer_instance

/-- (S0 reshape R3, finding 3, coordinator-E #84 7581368028) **A quarter of the unchosen handle**: the store's arms
(closed, fresh) and the run's keep slot's arms before the WAL is opened each hold one; code keeps its half
(`walHdlP`). The shot takes all three (`walHdl_shootQ`). -/
def walHdlQ (γ : GName) : IProp GF :=
  dghostVar γ (DFrac.own ((1 : Qp).half).half) (none : Option WalHKeyT)

instance walHdlQ_timeless (γ : GName) : Timeless (walHdlQ (GF := GF) γ) := by
  unfold walHdlQ; infer_instance

/-- Two quarters are a half. -/
theorem walHdlQ_join (γ : GName) : walHdlQ (GF := GF) γ ∗ walHdlQ γ ⊢ walHdlP γ := by
  unfold walHdlP walHdlQ
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  iexact H

theorem walHdl_shoot (γ : GName) (h : WalH GF) : walHdlP (GF := GF) γ ∗ walHdlP γ ==∗ walHdlS γ h := by
  iintro ⟨H1, H2⟩
  unfold walHdlP walHdlS
  imod dghostVar_update_halves (some (walHKey h)) γ _ _ $$ H1 H2 with ⟨H1, -⟩
  iapply dghostVar_persist $$ H1

/-- (S0 reshape R3) **The shot**: code's half, the store's quarter and the run's keep slot's quarter. -/
theorem walHdl_shootQ (γ : GName) (h : WalH GF) :
    walHdlP (GF := GF) γ ∗ walHdlQ γ ∗ walHdlQ γ ==∗ walHdlS γ h := by
  iintro ⟨H1, H2, H3⟩
  ihave H2 := walHdlQ_join γ $$ [H2 H3]
  · iframe H2 H3
  iapply walHdl_shoot γ h $$ [H1 H2]
  iframe H1 H2

theorem walHdl_PS (γ : GName) (h : WalH GF) : walHdlP (GF := GF) γ ∗ walHdlS γ h ⊢ False := by
  iintro ⟨H1, H2⟩
  unfold walHdlP walHdlS
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %e
  cases e

/-! The store's named mark `γnm` (#92 H7-gnm, 2026-12-09, fix (A); ledger "#92 H7-gnm"): a per-generation name,
unminted (`walNoNamedG`, the store's, whole) until `walBootF` mints it on a durably named blank WAL (`walNamedMark`,
persistent). Minted, the store's probe raises the WAL's view to named, so `Exist`'s `false` pins only unminted stores;
the checked pins `Exist` makes (`ic.2 = 0`) hold `walNoNamedG`, which a mark refutes (`walCheckedF_noMark`). -/

/-- **The store's named mark, not minted** (the store's fresh arm's, whole). -/
def walNoNamedG (γ : GName) : IProp GF := dghostVar γ (DFrac.own 1) (0 : Nat)

/-- **The store's named mark, minted at the incarnation `i`** (persistent). -/
def walNamedMark (γ : GName) (i : Nat) : IProp GF := dghostVar γ DFrac.discard (i + 1 : Nat)

instance walNamedMark_persistent (γ : GName) (i : Nat) : Persistent (walNamedMark (GF := GF) γ i) := by
  unfold walNamedMark; infer_instance

instance walNamedMark_timeless (γ : GName) (i : Nat) : Timeless (walNamedMark (GF := GF) γ i) := by
  unfold walNamedMark; infer_instance

instance walNoNamedG_timeless (γ : GName) : Timeless (walNoNamedG (GF := GF) γ) := by
  unfold walNoNamedG; infer_instance

/-! (F12 T6, F2; #84 7579251487, approved 7579284874) **The generation's backend-removed flag** `γds`: whole at
`false` (the member invariant's not-born arm owns it, `walRmNot`) until `removeBackendDurably`'s commit
(bootstrap.go:93), which shoots it (`walRmShot`, persistent). `wal.Discard` (bootstrap.go:96) takes the shot in its
pre, and the store's pins from `Discard` on (and the rename after it) keep it (`walNmC`), so a member invariant whose
tie still names the boot's durably named WAL (the flag unshot) refutes every such pin. -/

/-- **The backend not removed yet** (whole; the member invariant's not-born arm). -/
def walRmNot (γ : GName) : IProp GF := dghostVar γ (DFrac.own 1) false

/-- **This generation's backend removed** (persistent; `removeBackendDurably`'s commit, bootstrap.go:93). -/
def walRmShot (γ : GName) : IProp GF := dghostVar γ DFrac.discard true

instance walRmShot_persistent (γ : GName) : Persistent (walRmShot (GF := GF) γ) := by
  unfold walRmShot; infer_instance

instance walRmShot_timeless (γ : GName) : Timeless (walRmShot (GF := GF) γ) := by
  unfold walRmShot; infer_instance

instance walRmNot_timeless (γ : GName) : Timeless (walRmNot (GF := GF) γ) := by
  unfold walRmNot; infer_instance

/-- **Shooting the flag** (`removeBackendDurably`'s commit). -/
theorem walRmNot_shoot (γ : GName) : walRmNot (GF := GF) γ ⊢ |==> walRmShot γ := by
  unfold walRmNot walRmShot
  iintro H
  imod dghostVar_update true γ _ $$ H with H
  iapply dghostVar_persist $$ H

/-- (F12 T6) **The flag at `s`**: unshot and whole at `false`, shot at `true` (the member invariant's view). -/
def walRmB (γ : GName) : Bool → IProp GF
  | false => walRmNot γ
  | true => walRmShot γ

instance walRmB_timeless (γ : GName) (s : Bool) : Timeless (walRmB (GF := GF) γ s) := by
  cases s <;> unfold walRmB <;> infer_instance

/-- **Shooting the flag at any `s`**: it is shot afterwards, and the shot is given out. -/
theorem walRmB_shoot (γ : GName) (s : Bool) : walRmB (GF := GF) γ s ==∗ walRmB γ true ∗ walRmShot γ := by
  cases s
  · unfold walRmB
    iintro H
    imod walRmNot_shoot (GF := GF) γ $$ H with #H
    imodintro
    iframe H
  · unfold walRmB
    iintro #H
    imodintro
    iframe H

end ghost

/-! ## The closed state and the restart's representation -/

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL area's persistent invariants** (ruling (A), 2026-12-09): the area's WAL invariant at the generation's
names `a.W` and the roots' shared invariant: `srvWalKeep`'s persistent part, at the area. With the area's crash token
(`walClosedK`'s, before the handle is chosen) it is `srvWalKeep` (`srvWalKeep_of_area`). At a restart the crash makes
them (`walInv_crash`, then `walBootCrash`: `MemberWalBoot.lean`'s `memberWal_crashBoot`). (Q3, coordinator-approved
2026-12-09, H7-restcrash) And the area root's durability `dirDurable a.r` (persistent), which a not-born crash's WAL
leftovers need (`walRestRow_crash`, `walAreaTornAK`) and nothing at a new generation can make afresh (`walStart`'s
`DirsRoots` is `dirs ⊆ roots`): the first start takes it from `walAreaFreshAK`, each crash carries the old copy across
(`dirDurable_crash_keep`). -/
def walAreaInv (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  iprop(WalFs.walInv (W := a.W) walCodec walSrvMr a.R a.jr a.r ∗ Fs.osSharedInv a.R ∗ WalFs.dirDurable (W := a.W) a.r)

instance walAreaInv_persistent (a : WalA GF) : Persistent (walAreaInv a) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walAreaInv; infer_instance

/-- **The hand-off**: the area's invariants and its crash token are the run's `srvWalKeep` at a handle of the area. -/
theorem srvWalKeep_of_area (h : WalH GF) (a : WalA GF) (ha : h.toWalA = a) :
    walAreaInv a ∗ WalFs.walCrashTok (W := a.W) ⊢ srvWalKeep h := by
  subst ha
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walAreaInv srvWalKeep
  iintro ⟨⟨#Hi, #Hs, -⟩, Ht⟩
  iframe Hi Ht Hs

/-- **The closed WAL during the restart** (the store's): at the pinned incarnation `iw` and read history `Hs`, the
durable state named, its facts at `Hs` or, once the drop record is written (`dr`), at `walRestartHist Hs`; the
abstract history against the same, its mark `|Hs|`. `walClosedC` less code's `walFilesH`, the incarnation pinned.
(Ruling (A), 2026-12-09) It holds the area's exclusive crash token `walCrashTok a.W` until the handle is chosen
(`walStoreR_handle` hands it to the run's `srvWalKeep`); the area's persistent invariants `walAreaInv a` are beside the
store (not inside: the store's content is timeless), so the closed arm's crash runs `walInv_crash` itself
(`walRepR_closed_crash`, `WalBornCrash.lean`). -/
def walClosedK (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) : WalAbs → IProp GF
  | .made md (c :: H) m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (d : WalDur) (σ : StorContents),
        WalFs.walDiskAtI a.dir iw d ∗ WalFs.walNamed a.dir iw ∗ WalFs.walSyncedLb a.dir iw Hs.length ∗
        WalFs.walCrashTok (W := a.W) ∗
        ⌜walFilesFactsC ic.1 ic.2 σ (if dr then walRestartHist Hs else Hs) d ∧ d.cut = 0 ∧ d.pur = 0 ∧
          md = walMetaEnc ic.1 ic.2 ∧ m = (walNz Hs).length ∧
          c :: H = walReadsOf (if dr then walRestartHist Hs else Hs)⌝)
  | _ => iprop(False)

instance walClosedK_timeless (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs) :
    Timeless (walClosedK a iw Hs dr ic w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> unfold walClosedK <;> infer_instance

/-- (Ledger 2026-12-12) **A server history that wrote nothing is a raw history that wrote nothing.** -/
theorem walNzH_of_srvHist {H : List (WalOpG WalEnt)} (h : walNz (walSrvHist H) = []) : WalFs.walNzH H = [] := by
  unfold walNz walSrvHist at h
  unfold WalFs.walNzH
  rw [List.filter_eq_nil_iff] at h ⊢
  intro o ho
  have := h _ (List.mem_map_of_mem (List.mem_map_of_mem ho))
  cases o with
  | save hs es =>
    simpa [walWrites, WalFs.walZeroB, hsEmptyP, WalOpG.toM, walOpMapE] using this
  | snap m al => simp [WalOpG.toM, walOpMapE, walWrites] at this
  | drop hs => simp [WalOpG.toM, walOpMapE, walWrites] at this

/-- **A WAL with nothing saved at the incarnation `i`** (`walRepC`'s `made md [] 0` content, at a fixed incarnation; ledger
"the fresh arm's probed phase", 2026-12-09): clean, nothing saved, the metadata `md`; or its closed files
at the empty history (`walFilesK … [] false`, not clean: area D). -/
def walNilAt (a : WalA GF) (i : Nat) (md : WalMeta) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop((∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
    (∃ (σ : StorContents) (id cid : w64), walFilesZ a id cid i σ ∗ ⌜md = walMetaEnc id cid⌝))

instance walNilAt_timeless (a : WalA GF) (i : Nat) (md : WalMeta) : Timeless (walNilAt a i md) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walNilAt; infer_instance

/-- **`walRepC`'s nothing-saved arm is `walNilAt` at some incarnation.** -/
theorem walRepC_nil_at (a : WalA GF) (md : WalMeta) :
    walRepC a (.made md [] 0) ⊣⊢ ∃ i : Nat, walNilAt a i md := by
  letI := a.ext; letI := a.semOk; letI := a.has
  simp only [walRepC, walNilAt]
  constructor
  · iintro ⟨-, (⟨%i, %d, Hd, Hcl, %h⟩ | ⟨%i, %σ, %id, %cid, Hk, %h⟩)⟩
    · iexists i; ileft; iexists d; iframe Hd Hcl; ipureintro; exact h
    · iexists i; iright; iexists σ, id, cid; iframe Hk; ipureintro; exact h
  · iintro ⟨%i, (⟨%d, Hd, Hcl, %h⟩ | ⟨%σ, %id, %cid, Hk, %h⟩)⟩
    · isplitr; · ipureintro; simp
      ileft; iexists i, d; iframe Hd Hcl; ipureintro; exact h
    · isplitr; · ipureintro; simp
      iright; iexists i, σ, id, cid; iframe Hk; ipureintro; exact h

/-- **The WAL at rest at a fresh phase, at the incarnation `i`** (the probed phase's content; ledger "the fresh arm's
probed phase", 2026-12-09): `walRepC`'s `none` and `made md [] m` arms at a fixed incarnation; nothing else. -/
def walRestAt (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i))
  | .made md [] m => iprop(⌜m = 0⌝ ∗ walNilAt a i md)
  | .made _ (_ :: _) _ => iprop(False)

instance walRestAt_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestAt a i w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestAt] <;> infer_instance

/-- **The WAL at rest at a fresh phase is `walRestAt` at some incarnation**, and back. -/
theorem walRepC_restAt (a : WalA GF) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) :
    walRepC a w ⊣⊢ ∃ i : Nat, walRestAt a i w := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRepC, walRestAt]
    constructor
    · iintro ⟨%i, %o, Hd, %h, Hcl⟩; iexists i, o; iframe Hd Hcl; ipureintro; exact h
    · iintro ⟨%i, %o, Hd, %h, Hcl⟩; iexists i, o; iframe Hd Hcl; ipureintro; exact h
  · constructor
    · simp only [walRestAt]
      iintro H
      icases (show walRepC a (.made md [] m) ⊢ ⌜m = 0⌝ ∗ walRepC a (.made md [] 0) by
        simp only [walRepC]; iintro ⟨%hm, H⟩; subst hm; isplitr; · ipureintro; rfl
        isplitr; · ipureintro; simp
        iexact H) $$ H with ⟨%hm, H⟩
      icases (walRepC_nil_at a md).1 $$ H with ⟨%i, H⟩
      iexists i; isplitr; · ipureintro; exact hm
      iexact H
    · simp only [walRestAt]
      iintro ⟨%i, %hm, H⟩
      subst hm
      iapply (walRepC_nil_at a md).2
      iexists i; iexact H
  · cases m with
    | succ n => simp [WalAbs.fresh?] at hk
    | zero =>
      simp only [walRepC, walRestAt]
      constructor
      · iintro ⟨%i, %σ, %id, %cid, %Hs, -, -, %hp⟩
        exfalso
        obtain ⟨-, hm, hH⟩ := hp
        have hl := congrArg List.length hH
        simp only [List.length_cons, walReadsOf_length] at hl
        omega
      · iintro ⟨%i, H⟩; iexfalso; iexact H

/-- **The unpinned phase's value of the restart pins' name `γk`** (ledger "the fresh arm's probed phase", 2026-12-09):
a two-op history, which no pin names (`walRWF`'s pins are at `[]`, the probed phase's at one op): code's quarter of it
in `walRWF … none` refutes a pinned or probed store, so that `walExistF`'s first step finds the store unpinned. -/
def walUnpinV : Nat × WalHist × Bool × (w64 × w64) :=
  (0, [.drop ⟨W64 0, W64 0, W64 0⟩, .drop ⟨W64 0, W64 0, W64 0⟩], false, (W64 0, W64 0))

/-- (Area D at the probed phase) **Area D's files with the program's view raised to named**: `walFilesK … [] false`
whose durable state's view has `named = true` (`WalFs.walDirIsI_raiseNamed`, from its `walNamed`), so that `Exist`'s
`false` (`wal.ExistFalseOk`: an unnamed view) cannot be served from them. -/
def walFilesKN (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (d : WalDur) (Hs : WalHist), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walSyncedLb a.dir i Hs.length ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0 ∧ d.named = true ∧ walNz Hs = []⌝)

instance walFilesKN_timeless (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) :
    Timeless (walFilesKN a id cid i σ) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesKN; infer_instance

theorem walFilesKN_K (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) :
    walFilesKN a id cid i σ ⊢ walFilesZ a id cid i σ := by
  unfold walFilesKN walFilesZ walFilesK
  iintro ⟨%d, %Hs, Hd, Hn, Hsy, %h⟩
  iexists Hs
  isplitl [Hd Hn Hsy]
  · iexists d
    iframe Hd Hn
    isplitl [Hsy]
    · iexact Hsy
    ipureintro; exact ⟨h.1, h.2.1, h.2.2.1⟩
  ipureintro; exact h.2.2.2.2

/-- **Raising area D's view** (the generation running: `notCrashed`, the WAL invariant `walAreaInv`). -/
theorem walFilesK_raise (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) (E : CoPset)
    (hE : (↑WalFs.walN : CoPset) ⊆ E) :
    walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walFilesZ a id cid i σ ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walFilesKN a id cid i σ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walAreaInv walFilesZ walFilesK walFilesKN
  iintro ⟨⟨#Hinv, -⟩, Hnc, %Hz, ⟨%d, Hd, #Hn, Hs, %h⟩, %hz⟩
  iunfold WalFs.walDiskAtI at Hd
  imod WalFs.walDirIsI_raiseNamed (L := hG.goose_localGS) walCodec walSrvMr a.R a.jr a.r E hE a.dir i d $$ Hinv Hnc Hn Hd
    with ⟨Hnc, Hd⟩
  imodintro
  iframe Hnc
  iexists { d with named := true }, Hz
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  iframe Hn Hs
  ipureintro
  exact ⟨h.1, h.2.1, h.2.2, rfl, hz⟩

/-- **`walNilAt` with area D's view raised** (`walFilesKN`). -/
def walNilAtN (a : WalA GF) (i : Nat) (md : WalMeta) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop((∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
    (∃ (σ : StorContents) (id cid : w64), walFilesKN a id cid i σ ∗ ⌜md = walMetaEnc id cid⌝))

instance walNilAtN_timeless (a : WalA GF) (i : Nat) (md : WalMeta) : Timeless (walNilAtN a i md) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walNilAtN; infer_instance

/-- **`walRestAt` with area D's view raised**: the probed phase's content at `b = true`. -/
def walRestAtN (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .none => walRestAt a i .none
  | .made md [] m => iprop(⌜m = 0⌝ ∗ walNilAtN a i md)
  | .made _ (_ :: _) _ => iprop(False)

instance walRestAtN_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestAtN a i w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestAtN] <;> infer_instance

/-- **Raising the WAL at rest's area D view** (`walFilesK_raise`). -/
theorem walRestAt_raise (a : WalA GF) (i : Nat) (w : WalAbs) (E : CoPset) (hE : (↑WalFs.walN : CoPset) ⊆ E) :
    walAreaInv a ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRestAt a i w ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRestAtN a i w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · iintro ⟨-, Hnc, H⟩; imodintro; iframe Hnc; simp only [walRestAtN]; iexact H
  · simp only [walRestAt, walRestAtN, walNilAt, walNilAtN]
    iintro ⟨#Hai, Hnc, %hm, (Ha | ⟨%σ, %id, %cid, Hk, %h⟩)⟩
    · imodintro; iframe Hnc
      isplitr; · ipureintro; exact hm
      ileft; iexact Ha
    · imod walFilesK_raise a id cid i σ E hE $$ [Hai Hnc Hk] with ⟨Hnc, Hk⟩
      · iframe Hai Hnc Hk
      imodintro; iframe Hnc
      isplitr; · ipureintro; exact hm
      iright; iexists σ, id, cid
      iframe Hk
      ipureintro; exact h
  · simp only [walRestAt]; iintro ⟨-, -, H⟩; iexfalso; iexact H

/-- (Exist's commit on a view it cannot answer `false` on, not area D) **The WAL at rest at `i`, named and clean**: a
WAL with nothing saved whose view is named (`¬ wal.ExistFalseOk`), clean; at `none` or `made md [] 0` (its metadata). What
`Unsaved` answers `(true, nil)` on at a clean incarnation, the file system not failing. -/
def walRestNC (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗ ⌜walNoSaveD d ∧ d.named = true⌝)
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
        ⌜walNoSaveD d ∧ d.metadata = md ∧ d.named = true⌝)
  | .made _ (_ :: _) _ => iprop(False)

instance walRestNC_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestNC a i w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestNC] <;> infer_instance

/-- (#92 H7-gnm, 2026-12-09) **Area D's files with the view raised, alone** (`walRestAtN`'s area-D disjunct at a `.made`
state): the probed content at `ic = (0, 2)`, where the probe puts a minted store's area-D WAL (its view named, so
`Exist` cannot answer `false` on it). -/
def walRestDN (a : WalA GF) (i : Nat) : WalAbs → IProp GF
  | .made md [] m => iprop(⌜m = 0⌝ ∗ ∃ (σ : StorContents) (id cid : w64), walFilesKN a id cid i σ ∗
      ⌜md = walMetaEnc id cid⌝)
  | _ => iprop(False)

instance walRestDN_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walRestDN a i w) := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestDN] <;> infer_instance

/-- (#92 tornwin stage 2, 2026-12-10; ledger "#92 tornwin stage 2") **The unnamed WAL at the incarnation `i`**, with
nothing saved, not known clean: what a crash in `wal.Discard`'s window (`unsaved.go:114-117`) leaves at the WAL's path
(`walNoneU`'s WAL, at a fixed incarnation). (#92 tornwin-md, 2026-12-10; ledger "#92 tornwin-md") Of the metadata
`walMetaEnc id cid` (pinned, for data2-torn's lent forms at fixed ids). -/
def walUnnAt (a : WalA GF) (i : Nat) (id cid : w64) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗
    ⌜walNoWriteD d ∧ d.named = false ∧ d.metadata = walMetaEnc id cid⌝)

instance walUnnAt_timeless (a : WalA GF) (i : Nat) (id cid : w64) : Timeless (walUnnAt a i id cid) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walUnnAt; infer_instance

/-- (#92 tornwin stage 2; tornwin-md) **The unnamed WAL at the state `.none`**, of the metadata `walMetaEnc id cid`
(`walUnnAt`). At the `(2, 0)` probe the ids are the ones the store's key records in its op slot (`walUnnPT`): **at
`(2, 0)` the op slot records the ids; elsewhere it is the operation** (coordinator-E #92 7590385723). -/
def walUnnP (a : WalA GF) (i : Nat) (id cid : w64) (w : WalAbs) : IProp GF :=
  iprop(⌜w = .none⌝ ∗ walUnnAt a i id cid)

instance walUnnP_timeless (a : WalA GF) (i : Nat) (id cid : w64) (w : WalAbs) :
    Timeless (walUnnP a i id cid w) := by
  unfold walUnnP; infer_instance

/-- (#92 tornwin-md) **The unnamed WAL at `.none`, of some ids** (the unpinned arm's third disjunct, the pins at
`ic.1 = 2`, the crash rows: where no key records the ids). -/
def walUnnPE (a : WalA GF) (i : Nat) (w : WalAbs) : IProp GF :=
  iprop(∃ id cid : w64, walUnnP a i id cid w)

instance walUnnPE_timeless (a : WalA GF) (i : Nat) (w : WalAbs) : Timeless (walUnnPE a i w) := by
  unfold walUnnPE; infer_instance

/-- (#92 tornwin-md, 2026-12-10; ledger "#92 tornwin-md", coordinator-E #92 7590385723) **The `(2, 0)` probe's content**:
the unnamed WAL at `.none` of the ids the probe's op `t` records, `t = .drop ⟨id, cid, 0⟩` (at `(2, 0)` the op slot
records the ids; elsewhere it is the operation). Code's probe witness (`walRWP`) holds a quarter of the key, so the ids
agree at every reopening. -/
def walUnnPT (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) : IProp GF :=
  iprop(∃ id cid : w64, ⌜t = .drop ⟨id, cid, W64 0⟩⌝ ∗ walUnnP a i id cid w)

instance walUnnPT_timeless (a : WalA GF) (i : Nat) (t : WalOp) (w : WalAbs) : Timeless (walUnnPT a i t w) := by
  unfold walUnnPT; infer_instance

/-- **The probed phase's content** (ledger "the fresh arm's probed phase", 2026-12-09): `b = true`, the WAL at rest at
the incarnation `i` with area D's view raised to named (`walRestAtN`), or, at `ic.1 = 1` (after `Exist`'s update on a view
it cannot answer `false` on, not area D, or the probe of a minted store's clean WAL), named and clean (`walRestNC`), or,
at `ic.2 = 2` (#92 H7-gnm: the probe of a minted store's area-D WAL), area D's files alone (`walRestDN`); `b = false`,
**torn**: the area D files (`walRepC`'s `[]` arm 2) at `(i, ic)` and the
abstract state `made (walMetaEnc ic) [] 0` (WT-1, `nonissues/etcd-wal-torn-type-byte-unbootable.md`).
(#92 tornwin stage 2, 2026-12-10) At `b = true` and `ic.1 = 2` (the probe at `(2, 0)`): the unnamed WAL with nothing
saved, not known clean, at `w = .none` (`walUnnPT`), that a crash in `wal.Discard`'s window leaves; not the WAL at rest
(`walProbeC_restU`), so the restart-side lemmas over `walRestAt` do not see it. (#92 tornwin-md) The probe's op `t` (the
key's) records that WAL's ids there; elsewhere `t` is not read. -/
def walProbeC (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (t : WalOp) (w : WalAbs) : IProp GF :=
  match b with
  | true => if ic.1 = W64 1 then walRestNC a i w else if ic.1 = W64 2 then walUnnPT a i t w
      else if ic.2 = W64 2 then walRestDN a i w else walRestAtN a i w
  | false => iprop(⌜w = .made (walMetaEnc ic.1 ic.2) [] 0⌝ ∗ ∃ σ : StorContents, walFilesZ a ic.1 ic.2 i σ)

instance walProbeC_timeless (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (t : WalOp) (w : WalAbs) :
    Timeless (walProbeC a i b ic t w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  cases b
  · simp only [walProbeC]; infer_instance
  · simp only [walProbeC]; split
    · infer_instance
    · split
      · infer_instance
      · split <;> infer_instance

/-- (Gap 4, ruling (b)) **The abstract states a checked pin admits, with the view `o`**: no WAL, or an unsaved one whose
view is a WAL of its metadata (the unnamed WAL `Exist` answered `false` on). -/
def walCheckedW (w : WalAbs) (o : Option WalDur) : Prop :=
  w = .none ∨ ∃ md d, w = .made md [] 0 ∧ o = some d ∧ d.metadata = md

/-- (H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore") **The window's tag**: `ic = (2, 1)`, a `.made md [] 0` state
and an unnamed WAL. The checked pin at this tag is `wal.Discard`'s window on area D's torn WAL (after `AU₁`'s rename),
the one checked content that is not clean; no other step pins `(2, 1)` (`Exist`'s pins are at `ic.1 ∈ {0, 1}`,
`walPinIc`); `ic.2 = 1` marks a pin made by `Discard` (the γnm fix (A), 2026-12-09: the WAL `Discard` renames may be
durably named, so the store's checked arm need not hold `walNoNamedG` there). Its crash is `walNoneT`, not `walRepC` (`walFreshPin_win_crash`).
(#92 tornwin stage 2, 2026-12-10) Any `ic.1 = 2`, at `.none` too: `Discard`'s window from the `.none` state (the unnamed
WAL a crash in the window left, `(2, 1)`), and `Exist`'s pin on it (`(2, 0)`). -/
def walWinTag (ic : w64 × w64) (w : WalAbs) (o : Option WalDur) : Prop :=
  ic.1 = W64 2 ∧ (w = .none ∨ ∃ md, w = .made md [] 0) ∧ ∃ d, o = some d ∧ d.named = false

/-- **The fresh arm's pinned content** (walarm, `wal.Create`'s store step, 2026-12-09) at the incarnation `i`:
- `b = true`, **checked**, at `w = .none`, or (gap 4, ruling (b), ledger 2026-12-09) at `w = .made md [] 0` with the
  view the unnamed WAL of metadata `md`: the directory's fragment at `i` holds no WAL or `Exist`'s `false` view
  (`wal.ExistFalseOk`), nothing saved, clean if any: `Create`'s rename may run; at `ic.1 = 1` there is a WAL (`o ≠ none`:
  `Exist`'s update pins so when its view is a WAL, which `Exist` may still answer `true` on; #92 tornwin stage 2: at
  every `ic.1 ≠ 0`, so that the window's tags `ic.1 = 2` hold a WAL), and (zp3-walcreate, 2026-12-28) at `ic.1 = 0` none
  (`Exist`'s `(0, 0)`, `Discard`'s end `(0, 1)`: the WAL's name is then free, `walStoreF_free`);
- `b = false`, **renamed**, at `w = .made (walMetaEnc ic.1 ic.2) [] 0`: `Create`'s rename committed, the fresh WAL
  `walDurFresh` at `i`, clean: `Create`'s end update may run.
(H7-tornstore, 2026-12-09) At `b = true` the WAL may also be unnamed and not clean at the window's tag (`walWinTag`):
`Discard`'s window on a torn WAL. -/
def walFreshPin (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  match b with
  | true => iprop(∃ o : Option WalDur, WalFs.walDirIsI a.dir i o ∗
      ⌜walCheckedW w o ∧ wal.ExistFalseOk o ∧ (∀ d, o = some d → walNoWriteD d) ∧ (ic.1 ≠ W64 0 ↔ o ≠ none)⌝ ∗
      (⌜o = none⌝ ∨ (WalFs.walCleanI a.dir i ∗ ⌜∀ d, o = some d → walNoSaveD d⌝) ∨ ⌜walWinTag ic w o⌝))
  | false => iprop(⌜w = .made (walMetaEnc ic.1 ic.2) [] 0⌝ ∗
      WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc ic.1 ic.2)) ∗ WalFs.walCleanI a.dir i)

instance walFreshPin_timeless (a : WalA GF) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs) :
    Timeless (walFreshPin a i b ic w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  cases b <;> simp only [walFreshPin] <;> infer_instance

/-- (#92 H7-gnm, 2026-12-09) **The store's mark minted at the incarnation `i`, whose WAL is durably named** (persistent):
what a minted unpinned or probed store holds beside its content. -/
def walMintedAt (a : WalA GF) (γnm : GName) (i : Nat) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(walNamedMark γnm i ∗ WalFs.walNamed a.dir i)

instance walMintedAt_persistent (a : WalA GF) (γnm : GName) (i : Nat) : Persistent (walMintedAt a γnm i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walMintedAt; infer_instance

instance walMintedAt_timeless (a : WalA GF) (γnm : GName) (i : Nat) : Timeless (walMintedAt a γnm i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walMintedAt; infer_instance

/-- (#92 H7-gnm, 2026-12-09, fix (A)) **The fresh arm's named-mark state at the pin value `v`**: at a pinned value
(`[]`), `walNoNamedG` unless renamed (`b = false`) or made by `Discard` (`ic.2 = 1`), so `Exist`'s checked pins (`ic.2 =
0`) refute a mark (`walCheckedF_noMark`), (F12 T6, F2) and a renamed or `Discard`-made pin holds the generation's
backend-removed shot `walRmShot γds` (or the unminted mark), so the boot's mark with the flag unshot refutes it
(`walNmC_pin_named`); at a probed value (`[t]`), `walNoNamedG`, or the mark minted at the probe's
incarnation with its WAL durably named, the content then a named one (`ic.1 = 1`, `walRestNC`; `ic.2 = 2`, `walRestDN`)
or torn (`b = false`), at a `.made` state. -/
def walNmC (a : WalA GF) (γnm γds : GName) : Nat × WalHist × Bool × (w64 × w64) → WalAbs → IProp GF
  | (_, [], b, ic), _ => iprop((⌜b = false ∨ ic.2 = W64 1⌝ ∗ walRmShot γds) ∨ walNoNamedG γnm)
  | (i, [_], b, ic), w => iprop(walNoNamedG γnm ∨
      (walMintedAt a γnm i ∗ ⌜(ic.1 = W64 1 ∨ ic.2 = W64 2 ∨ b = false) ∧ ∃ md, w = .made md [] 0⌝))
  | _, _ => iprop(False)

instance walNmC_timeless (a : WalA GF) (γnm γds : GName) (v : Nat × WalHist × Bool × (w64 × w64)) (w : WalAbs) :
    Timeless (walNmC a γnm γds v w) := by
  obtain ⟨i, Hs, b, ic⟩ := v
  rcases Hs with _ | ⟨t, _ | ⟨t2, Hs⟩⟩ <;> simp only [walNmC] <;> infer_instance

/-- **A pin `Discard` or `Create`'s rename makes** (`ic.2 = 1`, or renamed), from the backend-removed shot (F12 T6). -/
theorem walNmC_pin1 (a : WalA GF) (γnm γds : GName) (i : Nat) (b : Bool) (ic : w64 × w64) (w : WalAbs)
    (h : b = false ∨ ic.2 = W64 1) : walRmShot γds ⊢ walNmC a γnm γds (i, [], b, ic) w := by
  simp only [walNmC]
  iintro #Hs
  ileft; iframe Hs; ipureintro; exact h

/-- (F12 T6, F2) **A pin's mark state moves to another pin's** of the same kind (renamed or `Discard`-made, `h'`): the
shot or the unminted mark carries over (`Create`'s rename, `Discard`'s second update). -/
theorem walNmC_pin_move (a : WalA GF) (γnm γds : GName) (i i' : Nat) (b b' : Bool) (ic ic' : w64 × w64) (w w' : WalAbs)
    (h' : b' = false ∨ ic'.2 = W64 1) :
    walNmC a γnm γds (i, [], b, ic) w ⊢ walNmC a γnm γds (i', [], b', ic') w' := by
  simp only [walNmC]
  iintro (⟨-, #Hs⟩ | Hn)
  · ileft; iframe Hs; ipureintro; exact h'
  · iright; iexact Hn

/-- **The fresh arm's unpinned content** (#92 H7-gnm): the WAL at rest with the mark unminted, or, minted at `walBootF`
on a durably named blank WAL, the mark and the WAL at rest at its incarnation; (#92 tornwin stage 2) or, unminted, at
`.none`, the unnamed WAL a crash in `wal.Discard`'s window left (`walUnnP`). -/
def walUnpinC (a : WalA GF) (γnm : GName) (w : WalAbs) : IProp GF :=
  iprop((walNoNamedG γnm ∗ walRepC a w) ∨
    (∃ i : Nat, walMintedAt a γnm i ∗ walRestAt a i w ∗ ⌜∃ md, w = .made md [] 0⌝) ∨
    (walNoNamedG γnm ∗ ∃ i : Nat, walUnnPE a i w))

instance walFilesH_timeless' (a : WalA GF) : Timeless (walFilesH a) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walFilesH; infer_instance

instance walRepC_timeless (a : WalA GF) (w : WalAbs) : Timeless (walRepC a w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRepC] <;> infer_instance

instance walUnpinC_timeless (a : WalA GF) (γnm : GName) (w : WalAbs) : Timeless (walUnpinC a γnm w) := by
  unfold walUnpinC; infer_instance

/-- **The WAL fresh and not opened** (walBootF, 2026-12-09): at a fresh phase (`w.fresh? = some k`: no WAL, a WAL with
nothing saved, a pending birth), the store's quarter of the handle's one-shot unshot (S0 reshape R3) (`compSrvCrash.law`'s "not opened";
`wal.Create` shoots it) and (P-C6 point 1, ruled 2026-12-09 on #92) the area's crash token `walCrashTok a.W`, as the
closed arm holds it (ruling (A)): the store keeps it until `wal.Create`'s end lends it to the run's `srvWalKeep`. And one
of two phases, matching code's witness `walRWF` (walarm, approved by H7 2026-12-09):
- **unpinned** (code's `walRWF … none`, from `walBootF`): the WAL at rest `walRepC a w`, and three quarters of the
  restart pins' name `γk` at `walUnpinV` (code's `walRWF … none` holds the last quarter, which refutes a pinned or
  probed store: ledger "the fresh arm's probed phase", 2026-12-09); a restart witness of code's (`γk`'s half) is refuted
  by the three quarters (`walFreshK_pins`);
- **pinned** (code's `walRWF … (some (i, b, ic))`): three quarters of `γk` at `(i, [], b, ic)` (a half and a quarter;
  code holds the last quarter) and the pinned content `walFreshPin a i b ic w` (checked at `b = true`, renamed at
  `b = false`); a restart witness's half is refuted by the three quarters (`walFreshK_pins`). The pinned content is
  the WAL at rest too (`walFreshPin_rest`), so a crash in either phase returns `walRepC a w` (`walFreshK_rest`);
- **probed** (ledger "the fresh arm's probed phase", 2026-12-09; code's probe witness, `walExistF`'s first step to
  `wal.Discard`): three quarters of `γk` at `(i, [t], b, ic)`, the one-op history `[t]` a tag no `walRWF` names
  (its pins are at `[]`), and `walProbeC a i b ic t w`: at `b = true` the WAL at rest at the incarnation `i`
  (`walRestAt`), which code's `Exist`, `Unsaved` and `Discard` read at `i`; at `b = false` (**torn**, after `Unsaved`'s
  `false`/error, WT-1) the area D files at `(i, ic)`. `Create`'s rename (code's checked quarter at `[]`) and a restart
  witness are refuted. -/
def walFreshK (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) : IProp GF :=
  iprop(∃ k : WalFresh, ⌜w.fresh? = some k⌝ ∗ walHdlQ γhw ∗ WalFs.walCrashTok (W := a.W) ∗
    ((walUnpinC a γnm w ∗ ghostVar γk (1 : Qp).half walUnpinV ∗ ghostVar γk (1 : Qp).half.half walUnpinV) ∨
     (∃ (i : Nat) (b : Bool) (ic : w64 × w64), ghostVar γk (1 : Qp).half (i, ([] : WalHist), b, ic) ∗
       ghostVar γk (1 : Qp).half.half (i, ([] : WalHist), b, ic) ∗ walFreshPin a i b ic w ∗
       walNmC a γnm γds (i, ([] : WalHist), b, ic) w) ∨
     (∃ (i : Nat) (ic : w64 × w64) (b : Bool) (t : WalOp), ghostVar γk (1 : Qp).half (i, [t], b, ic) ∗
       ghostVar γk (1 : Qp).half.half (i, [t], b, ic) ∗ walProbeC a i b ic t w ∗ walNmC a γnm γds (i, [t], b, ic) w)))

instance walFreshK_timeless (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) :
    Timeless (walFreshK a γk γhw γnm γds w) := by
  unfold walFreshK; infer_instance

/-- **The restart's representation** (see the file header). -/
def walRepR (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) : IProp GF :=
  iprop((∃ (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64), ghostVar γk (1 : Qp).half (iw, Hs, dr, ic) ∗
      walClosedK a iw Hs dr ic w ∗ walHdlQ γhw) ∨
    (∃ h : WalH GF, walHdlS γhw h ∗ ⌜h.toWalA = a⌝ ∗ walRep h w) ∨
    walFreshK a γk γhw γnm γds w)

instance walRepR_timeless (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) : Timeless (walRepR a γk γhw γnm γds w) := by
  unfold walRepR; infer_instance

/-- **The fresh arm refutes code's restart witness**: the restart pins' half against the unpinned arm's whole, or
against the pinned arm's three quarters. -/
theorem walFreshK_pins (a : WalA GF) (γk γhw γnm γds : GName) (w : WalAbs) (v : Nat × WalHist × Bool × (w64 × w64)) :
    ghostVar (GF := GF) γk (1 : Qp).half v ∗ walFreshK a γk γhw γnm γds w ⊢ False := by
  unfold walFreshK
  iintro ⟨Hk, ⟨%k, -, -, -, (⟨-, Hk2, Hk4⟩ | ⟨%i, %b, %ic, Hk2, Hk4, -⟩ | ⟨%i, %ic, %b, %t, Hk2, Hk4, -⟩)⟩⟩
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk Hk2]
    · isplitl [Hk]
      · iexact Hk
      · iexact Hk2
    icases ghostVar_valid_2 γk _ _ _ _ $$ Hk1 Hk4 with %hq
    exact absurd hq.1 (Qp_one_add_not_le _)
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk Hk2]
    · isplitl [Hk]
      · iexact Hk
      · iexact Hk2
    icases ghostVar_valid_2 γk _ _ _ _ $$ Hk1 Hk4 with %hq
    exact absurd hq.1 (Qp_one_add_not_le _)
  · icases ghostVar_agree γk _ _ _ _ $$ Hk Hk2 with %he
    subst he
    ihave Hk1 := (ghostVar_split_half γk 1 _).2 $$ [Hk Hk2]
    · isplitl [Hk]
      · iexact Hk
      · iexact Hk2
    icases ghostVar_valid_2 γk _ _ _ _ $$ Hk1 Hk4 with %hq
    exact absurd hq.1 (Qp_one_add_not_le _)

/-- **The restart's phase**: the abstract state and the pins (any two phases are ordered: the lens's own updates
say what moves). -/
structure WalRPh where
  w : WalAbs
  iw : Nat
  Hs : WalHist
  dr : Bool
  ic : w64 × w64

instance : LE WalRPh := ⟨fun _ _ => True⟩

instance : Std.IsPreorder WalRPh where
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- **Code's witness at the phase `o`**: the caller's half of the abstract state, code's half of the pins and of the
handle's one-shot. -/
def walRW (γw γk γhw : GName) (o : WalRPh) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half o.w ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, o.dr, o.ic) ∗ walHdlP γhw)

/-- **Code's witness at the fresh phase** (walarm, 2026-12-09; the fresh counterpart of `walRW`, what `wal.Create`'s
store step consumes): code's half of the abstract state at a fresh phase `w` (`w.fresh? = some k`) and code's half of
the handle's one-shot, unshot; and, at a pinned phase `p = some (i, b, ic)`, code's quarter of the restart pins' name
`γk` at `(i, [], b, ic)` (the store's fresh arm holds the other three quarters there, so no restart witness of code's,
a half, can meet it). The phases:
- `p = none` (from `walBootF` on): no pin; the store's fresh arm owns `γk` whole and the WAL at rest (`walRepC a w`).
- `p = some (i, true, ic)`, at `w = .none` or an unnamed `.made md [] 0` (`walCheckedW`): **checked** (`Create` may run): the store's directory fragment at the
  incarnation `i` holds no WAL or `Exist`'s `false` view (`wal.ExistFalseOk`), from `Exist`'s `false` or `Discard`'s
  rename (`bootstrap.go:76-101`), or at a first start with no WAL.
- `p = some (i, false, (id, cid))`, at `w = .made (walMetaEnc id cid) [] 0`: **renamed** (`Create`'s rename committed,
  its end update pending): the store holds the fresh WAL `walDurFresh` at the incarnation `i`, clean.
`Create`'s end update shoots the one-shot with code's half, the store's quarter and the run's keep slot's quarter
(`walHdl_shootQ`, S0 reshape R3), and the witness becomes the open arm's
(`walHdlS`, code's half of `γw`). -/
def walRWF (γw γk γhw : GName) (w : WalAbs) (p : Option (Nat × Bool × (w64 × w64))) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ⌜∃ k : WalFresh, w.fresh? = some k⌝ ∗
    match p with
    | none => ghostVar γk (1 : Qp).half.half walUnpinV
    | some (i, b, ic) => ghostVar γk (1 : Qp).half.half (i, ([] : WalHist), b, ic))

/-- The lent rows at the phase `o`. -/
def walClosedRows (a : WalA GF) (o : WalRPh) : IProp GF := walClosedK a o.iw o.Hs o.dr o.ic o.w

/-- **The lent rows with the store's extra body** `X` (round 2: the store's representation is
`walRepR a γk γhw γnm w ∗ X w`, e.g. `compKeepX`'s lifecycle half `compWalLife`), at the phase's abstract state. -/
def walClosedRowsX (a : WalA GF) (X : WalAbs → IProp GF) (o : WalRPh) : IProp GF :=
  iprop(walClosedRows a o ∗ X o.w)

/-- **The extra body survives the restart's abstract change** (only the drop record moves the abstract state, to
`walAbsDrop Hs w`; the other ops keep it). -/
def walDropStable (X : WalAbs → IProp GF) : Prop := ∀ (Hs : WalHist) (w : WalAbs), X w ⊢ X (walAbsDrop Hs w)

theorem walDropStable_true : walDropStable (GF := GF) (fun _ => iprop(True)) := fun _ _ => by
  iintro -; itrivial

/-- **The store gives B4-R's lens** (`srvFilesLent`) over the phases `WalRPh`: opened with code's witness at `o`
(the token refuting the crashed arm, code's one-shot half the open arm), the rows at `o` (with the extra body `X o.w`)
out; put back at any `o'`, the store's and code's halves updated together. -/
theorem walStoreR_lent (a : WalA GF) (X : WalAbs → IProp GF) [hX : ∀ w, Timeless (X w)] (γw γk γhw γnm γds : GName)
    (tok : IProp GF) [Timeless tok] :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ⊢
      srvFilesLent walStoreN (walRW γw γk γhw) (walClosedRowsX a X) (fun _ => iprop(True)) := by
  iintro #Hinv
  unfold srvFilesLent
  imodintro
  iintro %E %o %hE Hw Hnc
  iunfold walRW at Hw
  icases Hw with ⟨Hw, Hk, Hp⟩
  unfold walStore
  dsimp only
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w, Hw', Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw' with %hw
  subst hw
  unfold walRepR
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, Hk', HK, Hp'⟩ | ⟨%h, #Hs, -, -⟩ | Hf)
  rotate_left
  · iexfalso; iapply walHdl_PS $$ [Hp Hs]; iframe Hp Hs
  · iexfalso; iapply walFreshK_pins a γk γhw γnm γds _ _ $$ [Hk Hf]; iframe Hk Hf
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk' with %hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
  imodintro
  iframe Hnc
  isplitl [HK HX]
  · unfold walClosedRowsX walClosedRows; iframe HK HX
  isplitr
  · inext; imodintro; ipureintro; trivial
  iintro %o' - HK -
  iunfold walClosedRowsX at HK
  icases HK with ⟨HK, HX⟩
  imod ghostVar_update_halves o'.w γw _ _ $$ Hw Hw' with ⟨Hw, Hw'⟩
  imod ghostVar_update_halves (o'.iw, o'.Hs, o'.dr, o'.ic) γk _ _ $$ Hk Hk' with ⟨Hk, Hk'⟩
  imod Hclose $$ [Hw' Hk' HK Hp' HX] with -
  · inext; ileft; iexists o'.w
    iframe Hw' HX
    ileft
    iexists o'.iw, o'.Hs, o'.dr, o'.ic
    iframe Hk' Hp'
    iunfold walClosedRows at HK
    iexact HK
  imodintro
  unfold walRW
  iframe Hw Hk Hp

/-- (S0 reshape R3) **A lens with a frame beside the witness**: the witness `Wt o ∗ F` (`F` carried through
untouched). -/
theorem srvFilesLent_frameW {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (F : IProp GF) :
    srvFilesLent Nk Wt RowsT RowsP ⊢ srvFilesLent Nk (fun o => iprop(Wt o ∗ F)) RowsT RowsP := by
  unfold srvFilesLent
  iintro #Hl
  imodintro
  iintro %E %o %hE ⟨Hw, HF⟩ Hnc
  imod Hl $$ %E %o %hE Hw Hnc with ⟨Hnc, HR, HP, Hback⟩
  imodintro
  iframe Hnc HR HP
  iintro %o' %ho HR' HP'
  imod Hback $$ %o' %ho HR' HP' with Hw
  imodintro
  dsimp only
  iframe Hw HF

/-- (S0 reshape R3) **Code's restart witness with the run's keep slot's quarter** of the handle's one-shot: what the
handle step (`walStoreR_handle`) shoots with the store's closed arm's quarter; the restart lens's witness
(`walStoreR_lentQ`, `bootRestartG.lens_storeR`). -/
def walRWQ (γw γk γhw : GName) (o : WalRPh) : IProp GF := iprop(walRW γw γk γhw o ∗ walHdlQ γhw)

/-- (S0 reshape R3) **`walStoreR_lent` at the witness `walRWQ`** (the slot's quarter carried through). -/
theorem walStoreR_lentQ (a : WalA GF) (X : WalAbs → IProp GF) [hX : ∀ w, Timeless (X w)] (γw γk γhw γnm γds : GName)
    (tok : IProp GF) [Timeless tok] :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) tok ⊢
      srvFilesLent walStoreN (walRWQ γw γk γhw) (walClosedRowsX a X) (fun _ => iprop(True)) :=
  (walStoreR_lent a X γw γk γhw γnm γds tok).trans
    (srvFilesLent_frameW walStoreN (walRW γw γk γhw) (walClosedRowsX a X) (fun _ => iprop(True)) (walHdlQ γhw))

/-- **A lens fact framed**: rows that hold the WAL (`walRowUnl`) still do with a frame `F` beside them. -/
theorem walRowUnl_frame {Ph : Type} (R F : Ph → IProp GF) (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (o : Ph)
    (h : walRowUnl R a iw P o) : walRowUnl (fun o => iprop(R o ∗ F o)) a iw P o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl at h ⊢
  dsimp only
  iintro ⟨HR, HF⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := h $$ HR
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  iintro %u Hd
  ihave HR := Hback $$ %u Hd
  iframe HR HF

/-- **The drop's lens fact framed**: the frame `F` is carried from `o` to `o'` by `hF`. -/
theorem walRowDrop_frame {Ph : Type} (R F : Ph → IProp GF) (a : WalA GF) (iw : Nat) (Hs : WalHist) (o o' : Ph)
    (h : walRowDrop R a iw Hs o o') (hF : F o ⊢ F o') : walRowDrop (fun o => iprop(R o ∗ F o)) a iw Hs o o' := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowDrop at h ⊢
  dsimp only
  iintro ⟨HR, HF⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := h $$ HR
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  isplit
  · iintro Hd
    icases Hback with ⟨Hl, -⟩
    ihave HR := Hl $$ Hd
    iframe HR HF
  · iintro Hd
    icases Hback with ⟨-, Hr⟩
    ihave HR := Hr $$ Hd
    ihave HF := hF $$ HF
    iframe HR HF

/-! ## The lenses -/

/-- **The closed rows hold the WAL** at the pinned incarnation, with the files' facts (`walRowUnl`). -/
theorem walClosedRows_unl (a : WalA GF) (o : WalRPh) :
    walRowUnl (walClosedRows a) a o.iw
      (fun d => ∃ σ : StorContents,
        walFilesFactsC o.ic.1 o.ic.2 σ (if o.dr then walRestartHist o.Hs else o.Hs) d) o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl walClosedRows
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  simp only [walClosedK]
  iintro ⟨%d, %σ, Hd, Hn, #Hsy, Ht, %hf⟩
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨σ, hf.1⟩
  iintro %u Hd
  iexists { d with unl := u }, σ
  iframe Hd Hn Hsy Ht
  ipureintro; exact hf

/-- **The closed rows' lens with the read pinned** (undropped, the read `σ` of the history): the facts at the pinned
member and cluster and at `σ`, nothing purged (B4-R's composites read these). -/
theorem walClosedRows_unlF (a : WalA GF) (o : WalRPh) (σ : StorContents) (hdr : o.dr = false)
    (hσ : walRead o.Hs = some σ) :
    walRowUnl (walClosedRows a) a o.iw
      (fun d => walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl walClosedRows
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at hdr hσ ⊢
  subst hdr
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  simp only [walClosedK, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%d, %σ', Hd, Hn, #Hsy, Ht, %hf⟩
  have he : σ' = σ := Option.some.inj (hf.1.2.1.symm.trans hσ)
  subst he
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  iintro %u Hd
  iexists { d with unl := u }, σ'
  iframe Hd Hn Hsy Ht
  ipureintro; exact hf

/-- The facts the lens reads give `ReadAll`'s monotone commits. -/
theorem walClosedRows_mono {id cid : w64} {Hs : WalHist} {d : WalDur}
    (h : ∃ σ : StorContents, walFilesFactsC id cid σ Hs d) :
    walCommitMono (d.H.map WalOpG.toM) := by
  obtain ⟨σ, h⟩ := h
  exact walFilesFactsC_commitMono h

/-- The phase after the drop record. -/
abbrev WalRPh.drop (o : WalRPh) : WalRPh := ⟨walAbsDrop o.Hs o.w, o.iw, o.Hs, true, o.ic⟩

/-- **The drop record's lens** (`walRowDrop`), from the undropped closed rows to the dropped ones at the
abstract state `walAbsDrop`. -/
theorem walClosedRows_drop (a : WalA GF) (o : WalRPh) (hdr : o.dr = false) :
    walRowDrop (walClosedRows a) a o.iw o.Hs o o.drop := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowDrop walClosedRows WalRPh.drop
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at hdr
  subst hdr
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  simp only [walClosedK, walAbsDrop]
  iintro ⟨%d, %σ, Hd, #Hn, #Hsy, Ht, %hf⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨hfc, hcut, hpur, hmd, hm, hab⟩ := hf
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hfc.2.2.2.2.2.2.1, hfc.1⟩
  isplit
  · iintro Hd
    iexists d, σ
    iframe Hd Hn Hsy Ht
    ipureintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hfc, hcut, hpur, hmd, hm, hab⟩
  · iintro Hd
    have hne : Hs ≠ [] := by
      intro he; subst he; rw [walReadsOf_nil] at hab; cases hab
    have hab' : (if walNeedsDrop Hs then (c :: H) ++ (c :: H).getLast?.toList else c :: H) =
        walReadsOf (walRestartHist Hs) := by
      rw [hab]; exact (walReadsOf_restartHist hne hfc.2.1).symm
    have hfc' := walFilesFactsC_restartHist hfc (walSrvHist_dropOps hfc.1) (d' := { d with H := d.H ++ walDropOps (walPendDrop Hs) })
      rfl hfc.2.2.2.2.2.2.1 (walEntsSized_dropOps hfc.2.2.2.2.2.2.2.1 _)
    cases hb : walNeedsDrop Hs <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hab' ⊢ <;>
      iexists { d with H := d.H ++ walDropOps (walPendDrop Hs) }, σ <;>
      iframe Hd Hn Hsy Ht <;>
      ipureintro <;>
      simp only [↓reduceIte] <;>
      exact ⟨hfc', hcut, hpur, hmd, hm, hab'⟩

/-- `walClosedRows_unl` with the extra body. -/
theorem walClosedRowsX_unl (a : WalA GF) (X : WalAbs → IProp GF) (o : WalRPh) :
    walRowUnl (walClosedRowsX a X) a o.iw
      (fun d => ∃ σ : StorContents,
        walFilesFactsC o.ic.1 o.ic.2 σ (if o.dr then walRestartHist o.Hs else o.Hs) d) o :=
  walRowUnl_frame (walClosedRows a) (fun o => X o.w) a o.iw _ o (walClosedRows_unl a o)

/-- `walClosedRows_unlF` with the extra body. -/
theorem walClosedRowsX_unlF (a : WalA GF) (X : WalAbs → IProp GF) (o : WalRPh) (σ : StorContents)
    (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) :
    walRowUnl (walClosedRowsX a X) a o.iw
      (fun d => walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) o :=
  walRowUnl_frame (walClosedRows a) (fun o => X o.w) a o.iw _ o (walClosedRows_unlF a o σ hdr hσ)

/-- `walClosedRows_drop` with the extra body, carried by its drop law. -/
theorem walClosedRowsX_drop (a : WalA GF) (X : WalAbs → IProp GF) (hX : walDropStable X) (o : WalRPh)
    (hdr : o.dr = false) :
    walRowDrop (walClosedRowsX a X) a o.iw o.Hs o o.drop :=
  walRowDrop_frame (walClosedRows a) (fun o => X o.w) a o.iw o.Hs o o.drop (walClosedRows_drop a o hdr)
    (hX o.Hs o.w)

end rep

end Robust
end EtcdGrove
end Perennial
