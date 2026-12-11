/- Lean-first (no Rocq counterpart).

**Milestone 1, the data component's base (rows D1, D5, D6; etcd-grove-d4 hSC, 2026-12-11).** What the boot-stage data
store (`skel/Specs/BootOps.lean`'s `DataUI`, realized in `DataU.lean`) is built from, with no Iris body yet:

* the generation's ghost names `DataGU`, tied to the abstract state's name `γd` by `gnAt` (the name is allocated after
  the others, among infinitely many that encode them: `dataAbsU_alloc_at`), so that the interface's families, indexed by
  `γd` alone, agree on them (`gnAt_agree`);
* the boot-stage payload of the backend's crash mode (I-B, I-F; shape S2, `DECISIONS.md` item 1): `KBu`, `ICu`, `Outu`
  at `bootStageB` (stored consistent index 0: `bootstrap.go:322-345`, `schema/cindex.go:101-104`), with the
  laws the commit invariant keeps (`kbStepI`, `kbSyncI`) and the open's mode `mfU`;
* the open's certificate premise `openCertDefU` (row D5; finding D5, `m1-data-handoff.md`: the certificate law at the
  server's batch-lock resource is not derivable from `metaTMR` as stated, so it is the open's premise, as
  `bootstrapBackend.spec` takes it);
* the concrete crash relation `dataCrashC` (row D6) and the pure law `dataCrashP_of.law` that turns it into the
  skeleton's `dataCrashP` through the maps (`αd`, row B8: the maps helper's).

Fork `upamanyus/etcd` @ `ffcd2bf6e`. Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std backend

/-! ## The generation's names, tied to `γd` -/

/-- **A data store generation's ghost names** (I-B; `DataU.lean`'s body): the store invariant's crashed-side token `γt`;
the pre-handover token `γpre` (`PreD`); the backend file's one-shot `γk`; the store's view `γv`; the first start's row
state `γdr` (halves: body, code); the snapshot directory's pin `γps`; the registries of the crash-mode opens' records
`γpr` and of the commit invariants `γpk`; the open's mode names (the certificate's and the output's saved predicates
`γgic`, `γgout`, the commit invariant's crashed-side token `γct`); `Finalize`'s stage `γfin` (a boolean, halves: code's
and `backendU`'s: whether `bootstrappedCluster.Finalize` took the backend's rows into `finU`; Finalize is the backend's last boot-stage writer before NewServer takes the rows
(bootstrap.go:584-599); I-B, I-F); the snapshot directory's removal counter `γrm` (`snapRmM g.γrm`, a `monoNat` at 0,
half its authority in the body until the handover: no `.snap.db` is removed before Start: ReleaseSnapDBs runs only on
the server's run (server.go:1123, :2164); I-S). -/
structure DataGU where
  γt : GName
  γpre : GName
  γk : GName
  γv : GName
  γdr : GName
  γps : GName
  γpr : GName
  γpk : GName
  γgic : GName
  γgout : GName
  γct : GName
  γfin : GName
  γrm : GName
  /-- (D3-9) `removeBackendDurably`'s window flag (`dataWinU`). -/
  γwin : GName
  R : Fs.Roots

/-- The names as a list (for their encoding). -/
def DataGU.toList (g : DataGU) : List GName :=
  [g.γt, g.γpre, g.γk, g.γv, g.γdr, g.γps, g.γpr, g.γpk, g.γgic, g.γgout, g.γct, g.γfin, g.γrm, g.γwin]

theorem DataGU.toList_inj {g g' : DataGU} (h : g.toList = g'.toList) (hR : g.R = g'.R) : g = g' := by
  cases g; cases g'; simp_all [DataGU.toList]

/-- The names' code (a natural number, injective). -/
def DataGU.code (g : DataGU) : Nat := (Pos.Countable.encode (g.toList, g.R)).toNat

theorem DataGU.code_inj {g g' : DataGU} (h : g.code = g'.code) : g = g' := by
  have h' := Pos.encode_inj (Pos.Pos_toNat_inj h)
  simp only [Prod.mk.injEq] at h'
  exact DataGU.toList_inj h'.1 h'.2

/-- `2^k * (2c + 1)`: every positive number in exactly one way. -/
def gnEnc (c k : Nat) : Nat := 2 ^ k * (2 * c + 1)

theorem gnEnc_inj : ∀ (k k' c c' : Nat), gnEnc c k = gnEnc c' k' → k = k' ∧ c = c'
  | 0, 0, c, c', h => by simp [gnEnc] at h; omega
  | 0, k' + 1, c, c', h => by
      exfalso
      have e : 2 ^ (k' + 1) * (2 * c' + 1) = 2 * (2 ^ k' * (2 * c' + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
      simp only [gnEnc, Nat.pow_zero, Nat.one_mul] at h
      rw [e] at h
      omega
  | k + 1, 0, c, c', h => by
      exfalso
      have e : 2 ^ (k + 1) * (2 * c + 1) = 2 * (2 ^ k * (2 * c + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      simp only [gnEnc, Nat.pow_zero, Nat.one_mul] at h
      rw [e] at h
      omega
  | k + 1, k' + 1, c, c', h => by
      have e1 : 2 ^ (k + 1) * (2 * c + 1) = 2 * (2 ^ k * (2 * c + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      have e2 : 2 ^ (k' + 1) * (2 * c' + 1) = 2 * (2 ^ k' * (2 * c' + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
      simp only [gnEnc] at h
      rw [e1, e2] at h
      have h' : gnEnc c k = gnEnc c' k' := by simp only [gnEnc]; omega
      obtain ⟨h1, h2⟩ := gnEnc_inj k k' c c' h'
      exact ⟨by omega, h2⟩

theorem gnEnc_ge (c k : Nat) : k < gnEnc c k := by
  have h1 : k < 2 ^ k := Nat.lt_pow_self (by decide)
  have h2 : 2 ^ k ≤ 2 ^ k * (2 * c + 1) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [gnEnc]; omega

/-- **`γd` carries the generation's names `g`**: it is `gnEnc g.code k` for some `k`. -/
def gnAt (g : DataGU) (γd : GName) : Prop := ∃ k, γd = gnEnc g.code k

/-- Two families at one `γd` agree on the names. -/
theorem gnAt_agree {g g' : DataGU} {γd : GName} (h : gnAt g γd) (h' : gnAt g' γd) : g = g' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', hk⟩ := h'
  exact DataGU.code_inj (gnEnc_inj k k' _ _ hk).2

theorem foldr_max_ge : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr max 0
  | [], x, hx => by simp at hx
  | y :: ys, x, hx => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (foldr_max_ge ys x hx) (Nat.le_max_right _ _)

theorem gnAt_infinite (g : DataGU) : PredInfinite (gnAt g) := by
  intro xs
  refine ⟨gnEnc g.code (xs.foldr max 0 + 1), ⟨_, rfl⟩, fun hm => ?_⟩
  have h1 := foldr_max_ge xs _ hm
  have h2 := gnEnc_ge g.code (xs.foldr max 0 + 1)
  omega

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The data directory's abstract state allocated at a name carrying `g`** (`FreshSpecs.alloc`'s `γd`). -/
theorem dataAbsU_alloc_at (g : DataGU) (d : DA) :
    ⊢ |==> ∃ γd : GName, ⌜gnAt g γd⌝ ∗ dataAbsU (GF := GF) γd 1 d := by
  unfold dataAbsU
  exact ghostVar_alloc_strong d (gnAt g) (gnAt_infinite g)

end alloc

/-! ## The boot-stage payload (I-B, I-F; S2) -/

section payload
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]

/-- **A boot stage, concretely** (I-B, I-F; `bootstrap.go:322-345` and the constructors' `ForceCommit`s before the first
apply): the stored consistent index is 0 (`metaIdx`, row B8's; the pre-commit hook writes no index while the in-memory
one is 0, `schema/cindex.go:101-104`). K1's `bootStage` through `dataOf` (`bootStage_dataOf`). -/
abbrev bootStageB (D : Data) : Prop := metaIdx D = W64 0

theorem bootStageB_empty : bootStageB (∅ : Data) := metaIdx_empty

variable {GF : BundledGFunctors}

/-- **The boot-stage payload** (S2; `cmtInvKc`'s `KB`): both data of the backend's pair are boot stages. -/
def KBu (Dl Dc : Data) : IProp GF := iprop(⌜bootStageB Dl ∧ bootStageB Dc⌝)

/-- **The boot-stage certificate** (`cmtInvKc`'s `IC`): the new committed data is a boot stage. -/
def ICu (_Dn S : Data) : IProp GF := iprop(⌜bootStageB S⌝)

/-- **The boot-stage sync output** (`cmtInvKc`'s `Out`). -/
def Outu (D : Data) : IProp GF := iprop(⌜bootStageB D⌝)

instance KBu_timeless (Dl Dc : Data) : Timeless (KBu (GF := GF) Dl Dc) := by unfold KBu; infer_instance
instance ICu_persistent (Dn S : Data) : Persistent (ICu (GF := GF) Dn S) := by unfold ICu; infer_instance
instance Outu_persistent (D : Data) : Persistent (Outu (GF := GF) D) := by unfold Outu; infer_instance

open Classical in
/-- The payload's step law at the boot-stage certificate. -/
theorem KBu_step : ⊢ kbStepI (GF := GF) KBu ICu := by
  unfold kbStepI KBu ICu
  iintro !> %Dl %Dn %S %HK %hS
  obtain ⟨hl, hn⟩ := HK
  imodintro
  ipureintro
  by_cases h : S = Dn <;> simp only [h, ↓reduceIte] <;> exact ⟨by assumption, by assumption⟩

/-- The payload's resync at the boot-stage output. -/
theorem KBu_sync : ⊢ kbSyncI (GF := GF) KBu Outu := by
  unfold kbSyncI KBu Outu
  iintro !> %Dl %Dn %HK
  obtain ⟨-, hn⟩ := HK
  imodintro
  isplitr
  · ipureintro; exact ⟨hn, hn⟩
  · iintro !>; ipureintro; exact hn

end payload

/-! ## The open's mode and its certificate premise (row D5) -/

section mode
open go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The crash-mode open of a first start's backend** (`bootstrap.go:325` `OpenBackend`, I-B): the boot-stage payload,
its certificate and output, at the generation's names. -/
def mfU (g : DataGU) : BModeF HasLC.hasLC GF :=
  .crash KBu ICu Outu g.γgic g.γgout g.γct rfl (fun Dl Dc => KBu_timeless Dl Dc)

/-- **The open's certificate premise** (row D5; `bootstrapBackend.spec`'s `□ ∀ i0, bootIcLaw …`, at the boot-stage
mode): every commit of the backend the first start opens is a boot stage, certified at the server's batch-lock resource.
Go fact (fork `ffcd2bf6e`): the in-memory index is 0 until the first apply (`etcdserver/cindex/cindex.go:142-157`; set
only by apply, `server.go:1990, 2056, 2495`), and a save at 0 writes nothing (`schema/cindex.go:101-104`, raft-term key
`:198-200`); no `SetConfState` before the first apply (`server.go:2068`). Finding D5: `metaTMR` does not expose it, so
this is a premise (the lead's interim decision, 2026-12-11; scratch `d4-m1-data-applyon`). -/
def openCertDefU (cl : Cluster) (lim : w64) (g : DataGU) : IProp GF :=
  iprop(□ ∀ i0 : Fs.Ino, bootIcLaw cl (bootP lim) ((mfU (GF := GF) g).at i0))

instance openCertDefU_persistent (cl : Cluster) (lim : w64) (g : DataGU) :
    Persistent (openCertDefU (GF := GF) cl lim g) := by
  unfold openCertDefU; infer_instance

end mode

/-! ## The crash relation (row D6) -/

section crashrel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]

/-- The backends a crash may leave of the directory's state `d`: the durable one or the pending commit's. -/
def DA.dbOut (d : DA) (D : Data) : Prop := d.db = some D ∨ d.pend = some D

/-- **What a pre-handover crash does to the data directory, concretely** (I-B, I-F; S2): the received images kept, no
rename in flight, and every backend left is a boot stage (a commit of the boot-stage payload) or one the frozen state
holds. `dataCrashP` through the maps (`dataCrashP_of.law`). -/
def dataCrashC (d d' : DA) : Prop :=
  d'.snaps = d.snaps ∧ d'.ren = .none ∧ ∀ D, d'.dbOut D → bootStageB D ∨ d.dbOut D

/-- (B8, the maps helper's; through `αd`) **The concrete crash relation is the skeleton's**: the maps take boot stages to
K1's (`bootStage`: index 0 and `kv ≈ kv0`), durable outcomes to durable outcomes, and keep `snaps` and `ren`. -/
abbrev dataCrashP_of.law {GF : BundledGFunctors} (K : SkelK GF) : Prop :=
  ∀ d d', dataCrashC d d' → dataCrashP K d d'

end crashrel

/-! ## One step of a durable spine (F-D4-9) -/

section spine1
open Fs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A durable spine's first step**: `c :: cs` from `j` is `[c]` to some `J1`, then `cs` from `J1`. -/
theorem osSpineDur_head1U (j : Ino) (c : GoString) (cs : List GoString) (J : Ino) :
    osSpineDur (GF := GF) j (c :: cs) J ⊢ ∃ J1 : Ino, osSpineDur j [c] J1 ∗ osSpineDur J1 cs J := by
  rw [osSpineDur_cons]
  iintro ⟨%h, %J1, Hn, %hJ, Hc, Hs⟩
  iexists J1
  iframe Hs
  rw [osSpineDur_cons]
  iexists h, J1
  iframe Hn Hc
  rw [osSpineDur_nil]
  isplit <;> ipureintro
  · exact hJ
  · rfl

/-- **Two durable spines joined at a one-step head.** -/
theorem osSpineDur_join1U (j : Ino) (c : GoString) (cs : List GoString) (J1 J : Ino) :
    ⊢ osSpineDur (GF := GF) j [c] J1 -∗ osSpineDur J1 cs J -∗ osSpineDur j (c :: cs) J := by
  simp only [osSpineDur_cons, osSpineDur_nil]
  iintro ⟨%h, %J2, Hn, %hJ, Hc, %he⟩ Hs
  subst he
  iexists h, J2
  iframe Hn Hc Hs
  ipureintro; exact hJ

end spine1

end Skel
end etcd_dist
end EtcdGrove
end Perennial
