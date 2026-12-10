/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92; branch `robust-scaffold-witness/2026-12-09`, not for landing).** Non-vacuity witnesses for the
scaffold's crash and component laws (`SCAFFOLD.md`, "Non-vacuity witnesses"): for a law whose premises could clash, a
lemma showing they hold together at the states its real caller reaches. The rule comes from `dataBody_crash`'s born
case, which was proved over premises no born member can satisfy.

- `freshTie_phase_witness`: for every lifecycle context `C` and every WAL phase `k`, some data state and stage satisfy
  `freshTie ∧ phaseOk` (`freshTie_crash(K)`'s premises), and for the pending birth the state has a commit in flight
  (`pend = some _`), so `dataAbsCrash`'s both arms are reached.
- `pendingBirth_db`: at a pending birth every crash outcome has a live `db` (`dbLive`, D7: the `meta` bucket;
  `dataBirthCrash`'s `hk` with `dataBoot_born`'s `hdb`).
- `dataBirth_boot`: `dataBirthCrash`'s output meets `dataBoot_born`'s premises (D7: the born carry's `dbLive`, which
  `dataBoot_born` reads to refute the torn `init`): a fresh member whose crash leaves its pending birth born boots its
  data store at the next generation (D8/D9: with code's share of `db`'s name and the store's view `dataView g (run false, J, i0)` tying it to the body's, `dataBoot_born`'s export).
- `walAbsCrash_witness`: a WAL with an unsynced `Save` has both crash outcomes (unborn, born with its contents).

Defs tier: no `wp_proof`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section pure
variable [GooseExts]

/-- A live backend (the `meta` bucket alone, `dbLive`). -/
def witnessData : backend.Data := {[go!"meta" := (∅ : BktData)]}

theorem witnessData_live : dbLive witnessData := by
  have h1 : witnessData !! go!"meta" = some (∅ : BktData) := GMap.lookup_singleton _ _
  unfold dbLive; rw [h1]; rfl

/-- **`freshTie_crash(K)`'s premises hold together at every phase** (for any `C`): `none` at `absent`; `unsaved` at a
non-empty stage with nothing pending; `pending` at a non-empty stage with that commit in flight. -/
theorem freshTie_phase_witness (C : CoupleCtx) (k : WalFresh) :
    ∃ (d : DataAbs) (b : DbFresh), freshTie C d b ∧ phaseOk C k b ∧
      (∀ md, k = .pending md → d.pend ≠ none) := by
  cases k with
  | none => exact ⟨DataAbs.empty, .absent, ⟨rfl, rfl⟩, trivial, fun _ h => nomatch h⟩
  | unsaved md =>
    refine ⟨⟨some witnessData, none, ∅⟩, .stage witnessData, ⟨rfl, .inl rfl, ?_, ?_⟩, trivial,
      fun _ h => nomatch h⟩
    · intro hp D' hD'
      rcases hD' with h | h
      · cases h; exact hp
      · cases h
    · intro hn D' hD'
      rcases hD' with h | h
      · cases h; exact hn
      · cases h
  | pending md =>
    refine ⟨⟨some witnessData, some witnessData, ∅⟩, .stage witnessData, ⟨rfl, .inl rfl, ?_, ?_⟩,
      ⟨witnessData, rfl, witnessData_live⟩, fun _ _ h => nomatch h⟩
    · intro hp D' hD'
      rcases hD' with h | h <;> (cases h; exact hp)
    · intro hn D' hD'
      rcases hD' with h | h <;> (cases h; exact hn)

/-- **At a pending birth every crash outcome has a live `db`** (`dataBirthCrash`'s `hk` gives `dataBoot_born`'s
`hdb` and the born carry's `dbLive`), from the carry's tie (`freshTie_crashK`'s output). -/
theorem pendingBirth_db {C : CoupleCtx} {d' : DataAbs} {b0 b' : DbFresh} {md : WalMeta}
    (hp : d'.pend = none) (hft : freshTie C d' b')
    (himp : ∀ k, phaseOk C k b0 → (k ≠ .none ∨ ∀ D, d'.db = some D → D ≠ ∅ → C.preCreate D) → phaseOk C k b')
    (hk : phaseOk C (.pending md) b0) : ∃ D, d'.db = some D ∧ dbLive D := by
  obtain ⟨D, rfl, hD⟩ := himp _ hk (.inl (fun h => by cases h))
  obtain ⟨-, hout, -, -⟩ := hft
  refine ⟨D, ?_, hD⟩
  rcases hout with h | h
  · exact h
  · rw [hp] at h; cases h

/-- **A WAL with an unsynced `Save` has both crash outcomes**: unborn (the `Save` lost) and born at its contents. -/
theorem walAbsCrash_witness (md : WalMeta) (σ : StorContents) :
    walAbsCrash (.made md [σ] 0) (.made md [] 0) ∧ walAbsCrash (.made md [σ] 0) (.made md [σ] 1) ∧
      (WalAbs.made md [σ] 1).contents? = some σ :=
  ⟨⟨0, Nat.le_refl _, by simp, rfl⟩, ⟨1, by simp, Nat.le_refl _, rfl⟩, rfl⟩

/-- (W1, H7-d11 2026-12-09) **A crash in `removeBackendDurably`'s window** (between its unlink and its return), at
every not-pending phase `k` (the lent half refutes `.pending`) and every stage `D` that phase admits: the window's state
(`db` gone, `D` pending) meets `dataWinTie`, both crash outcomes occur (`db` gone, `db` back at `D`), and each has a
lifecycle stage tied to it at which `phaseOk` still holds (`freshTie_crashW`): the next boot's removal runs again from
either. -/
theorem dataWin_crash_witness (C : CoupleCtx) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) (D : backend.Data)
    (hD : phaseOk C k (.stage D)) :
    let d : DataAbs := ⟨none, some D, ∅⟩
    dataWinTie C d (.stage D) D ∧ dataAbsCrash d ⟨none, none, ∅⟩ ∧ dataAbsCrash d ⟨some D, none, ∅⟩ ∧
      ∀ d', dataAbsCrash d d' → ∃ b', freshTie C d' b' ∧ phaseOk C k b' := by
  intro d
  have hw : dataWinTie C d (.stage D) D := by
    refine ⟨rfl, rfl, rfl, .inl rfl, ?_, ?_⟩
    · intro hp D' hD'
      rcases hD' with h | h
      · cases h; exact hp
      · cases h
    · intro hn D' hD'
      rcases hD' with h | h
      · cases h; exact hn
      · cases h
  refine ⟨hw, .inl rfl, .inr ⟨D, rfl, rfl⟩, fun d' hc => ?_⟩
  obtain ⟨b', hb', himp⟩ := freshTie_crashW hw hc
  exact ⟨b', hb', himp k hD hk⟩

end pure

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **`dataBirthCrash` then `dataBoot_born`**: the fresh outcome of a crash at a pending birth (the WAL's first `Save`
kept) is born, and at the same generation `L'` it allocates the data store. Witnesses that `dataBirthCrash`'s output
meets `dataBoot_born`'s premises (D7: the born carry's `dbLive`), and that the booted backend is live (`dbLive`, read
off the carry's tie before the birth consumes it). ((a′), H7-d11 2026-12-09) With the snapshot map's authority the
not-born crash gave back (`dataUnbornOut`) and the next generation's birth mark (`walBootR.law`'s export). -/
theorem dataBirth_boot (L' : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d' : DataAbs) (md : WalMeta)
    (b : DbFresh) (hk : phaseOk cl.C (.pending md) b) (hfs : ∃ cx, theFs GF = some cx) (E : CoPset)
    (hE : ↑osShN ⊆ E) (γbn γpn γwt : GName) :
    ⊢ osSharedInv (L := atCtxD L') c.R -∗ dataIdle L' c cl false d' -∗ dataCarry L' c cl false d' -∗
      dataFresh (hG := ⟨G, atCtxD L'⟩) c.γf (1 : Qp).half b -∗ ghostMapAuth (GF := GF) c.γd 1 (∅ : GMap w64 Unit) -∗
      walBornG (GF := GF) γbn ={E}=∗
      ∃ D : backend.Data, ⌜d'.db = some D ∧ dbLive D⌝ ∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
      iprop(∃ (γt : GName) (g : DataG), ⌜g.γbn = γbn ∧ g.γpn = γpn ∧ g.γwt = γwt⌝ ∗
        isDataStore c cl g γt ∗ token γt ∗ ghostVar g.γa (1 : Qp).half d' ∗
        snapDirPre (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
        dataBorn c.γf ∗ (∃ x : Nat, dataTakeFree g x ∗ monoNatLbOwn c.γix x ∗ ⌜x ≤ cl.idx D⌝) ∗
        ([∗map] i ↦ _Ds ∈ d'.snaps, snapSaved c.γd i) ∗
        ∃ J i0 : Ino, dataView g (.run false, J, i0) ∗
          onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i0 J))) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L'⟩
  iintro #Hsh Hidle Hcar Hfm Ha #Hbn
  -- the pure facts, read off the carry and the rows, which are then put back
  iunfold dataCarry at Hcar
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hcar
  icases Hcar with ⟨⟨⟨%b0, Hf0, %htie⟩, HKL⟩, Hx, Hs⟩
  iunfold dataFresh at Hf0 Hfm
  icombine Hf0 Hfm gives %hb
  obtain ⟨-, hb⟩ := hb
  simp only [Option.some.injEq] at hb
  subst hb
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hp, Hidle⟩
  obtain ⟨b', hft, himp⟩ := htie
  obtain ⟨D, hdb, hD⟩ := pendingBirth_db hp hft himp hk
  ihave Hidle : iprop(dataIdle L' c cl false d') $$ [Hidle]
  · iunfold dataIdle
    isplitr; · ipureintro; exact hp
    iexact Hidle
  ihave Hcar : iprop(dataCarry L' c cl false d') $$ [Hf0 HKL Hx Hs]
  · iunfold dataCarry
    isimp only [Bool.false_eq_true, ↓reduceIte]
    iframe HKL Hx Hs
    iexists b0
    iunfold dataFresh
    iframe Hf0
    ipureintro; exact ⟨b', hft, himp⟩
  ihave Hfm : iprop(dataFresh c.γf (1 : Qp).half b0) $$ [Hfm]
  · iunfold dataFresh; iexact Hfm
  -- the birth, then the boot
  imod (dataBirthCrash L' c cl d' md b0 hk hfs E hE) $$ Hsh Hidle Hcar Hfm Ha with ⟨Hidle, Hcar, -⟩
  imod (dataBoot_born L' c cl d' D hdb E γbn γpn γwt) $$ Hidle Hcar Hsh Hbn with Hst
  imodintro
  iexists D
  isplitr; · ipureintro; exact ⟨hdb, hD⟩
  iexact Hst

end boot

end Robust
end EtcdGrove
end Perennial
