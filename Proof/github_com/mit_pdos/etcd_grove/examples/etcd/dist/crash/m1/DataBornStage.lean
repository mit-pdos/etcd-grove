/- Lean-first (no Rocq counterpart).

**The born store's payload: the actual pair and the live stage** (v6.1 item 2 and step 5; I-L, I-B, I-S). The floor
`bornFloor` and the at-rest payload `dsKBF` (the `rest` arm's), and the running backend's payload `kbStageB c γf γb r Dl
Dn`: the commit owner's share `monoNatAuthOwn γb ½ n` of the data's stage (the born store's representation holds the
other half, `dataRepB`), D10's payload with its rows at the live guard `n < 3` (`dsKBP`), (Data/K1 step 4, ledger
fdcd861410f) the pre-`Create` row `⌜n < 2 → preCreateB Dl ∧ preCreateB Dn⌝`, and the floor. The stages: 0 removable and
opened (1 is no longer used by the born store), 2 finalized, 3 closed (`bootClosed`). Evidence
indexed by the actual durable and pending data `(Dl, Dn)` and by the stage the owner reads off its own share; it
replaced (Data/K1 P2, 2026-12-12) `dsKBStrict`'s universal implication (every pair passing the weak predicate certified
strict). The shapes are the Start lead's probe's (`member-start/T1Stage.lean`), over the real payload. The steps:

* `kbStageB_open` (the fresh boot open, rest → ropen, at a pre-`Create` datum): the rest arm's share goes into the
  payload, the stage kept (ledger "The fresh open does not move the stage");
* a commit (P3, the coordinator's access-law shape): the backend's commit invariant keeps `kbStageB` as its payload `KB`
  and the access law `kbStageIC` as its certificate `IC` (the share given, the certificate at that share's stage
  produced, the share returned: at 3 the strict row, below 2 a pre-`Create` datum); `kbStageB_step`/`kbStageB_stepI`
  (`kbStepI`), `kbStageB_sync` (`kbSyncI`). The producer's side, `kbIcLaw` at `(kbStageB, kbStageIC)`, is the
  backend's (obligation B-pre: below stage 2 the commits are `bootstrapBackend`'s meta bucket);
* `kbStageB_finalize` (below 2 → 2, `Finalize`, `bootstrap.go:126`): both shares, the `Finalize` token `γpf` given up into
  `preFinB` (I-F: the token's holder knows the stage is below 2);
* `kbStageB_narrow` (2 → 3, `Start`): both shares and both actual rows at one step, given the network's image of
  each actual datum; mints `bootClosed`;
* `kbStageB_pre` (persistent, any stage): the pair is pre-`Create`, or the stage is at least 2;
* `kbStageB_crash` (either cut) and its persistent form `kbStageB_atLaw` (the running store's crash law): beside any
  surviving WAL `w'` whose guard `□ (⌜¬ noRecord w'⌝ → bootClosed γb)` holds, the payload's rows are `dbCertAt` at `w'`
  (strict at a retained record), with no other share.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURunBCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestW
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataStoreKB

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std backend
open Perennial.EtcdGrove.Skel.Model (Img)

section stage
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The backend's durable-index floor** (I-S; the records' certificates' second disjunct, `srvSnapSd`'s
`monoNatLbOwn γf j`): its authority at `f`, at most the stored index of `Dl` and of `Dn`. -/
def bornFloor (γf : GName) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ f : Nat, floorAuth γf f ∗ ⌜f ≤ uint.nat (metaIdx Dl) ∧ f ≤ uint.nat (metaIdx Dn)⌝)

instance bornFloor_timeless (γf : GName) (Dl Dn : backend.Data) : Timeless (bornFloor (GF := GF) γf Dl Dn) := by
  unfold bornFloor; infer_instance

/-- **The born store's payload** (I-L, I-S): D10's `dsKB` (the data images of a committed bound, the stored index not
decreasing, their certificates at the provenance `r`) with the floor `γf` (see the module docstring). -/
def dsKBF (c : DataNU) (γf : GName) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(dsKB c.γ r Dl Dn ∗ bornFloor γf Dl Dn)

/-! ### Timelessness (β, ledger dcfe8e551e: the store's body is timeless, so a crash law with no later credit strips
the invariant's later) -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The network's image certificate is timeless (its pieces: `srvRLogLb`, `mvccImage`, `isCommittedLogLb`, pure
facts; as `bkImage.srvImageM_timelessW`). -/
instance srvImageOn_timelessB (γ : SrvRaft) (i : w64) (D : backend.Data) : Timeless (srvImageOn (GF := GF) γ i D) := by
  unfold srvImageOn dbImageOn srvCIPair; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- A durable data's image certificate is timeless. -/
instance dbCertS_timeless (γ : SrvRaft) (r : Option Nat) (D : backend.Data) : Timeless (dbCertS (GF := GF) γ r D) := by
  unfold dbCertS confRowW dsRt srvRtCert; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dbCert_timeless (γ : SrvRaft) (r : Option Nat) (D : backend.Data) : Timeless (dbCert (GF := GF) γ r D) := by
  unfold dbCert confRowW dsRt srvRtCert; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dbCertP_timeless (γ : SrvRaft) (o : Prop) (r : Option Nat) (D : backend.Data) :
    Timeless (dbCertP (GF := GF) γ o r D) := by
  unfold dbCertP confRowW dsRt srvRtCert; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dsKB_timeless (c : DataNU) (r : Option Nat) (Dl Dn : backend.Data) :
    Timeless (dsKB (GF := GF) c.γ r Dl Dn) := by
  unfold dsKB; infer_instance

instance dsKBF_timeless (c : DataNU) (γf : GName) (r : Option Nat) (Dl Dn : backend.Data) :
    Timeless (dsKBF (GF := GF) c γf r Dl Dn) := by
  unfold dsKBF; infer_instance

/-- (I-S; ledger "The floor is 0 at the boot rest") **The floor at rest**: `bornFloor`'s, and 0 when `z` (the `rest`
arm's `n = 0`: the boot rest, before this generation's open). -/
def bornFloorZ (γf : GName) (z : Prop) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ f : Nat, floorAuth γf f ∗ ⌜f ≤ uint.nat (metaIdx Dl) ∧ f ≤ uint.nat (metaIdx Dn) ∧ (z → f = 0)⌝)

instance bornFloorZ_timeless (γf : GName) (z : Prop) (Dl Dn : backend.Data) :
    Timeless (bornFloorZ (GF := GF) γf z Dl Dn) := by
  unfold bornFloorZ; infer_instance

/-- (I-L, I-S; ledger "The floor is 0 at the boot rest") **The `rest` arm's payload**: `dsKBF`'s, its floor 0 when `z`. -/
def dsKBFZ (c : DataNU) (γf : GName) (z : Prop) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(dsKB c.γ r Dl Dn ∗ bornFloorZ γf z Dl Dn)

instance dsKBFZ_timeless (c : DataNU) (γf : GName) (z : Prop) (r : Option Nat) (Dl Dn : backend.Data) :
    Timeless (dsKBFZ (GF := GF) c γf z r Dl Dn) := by
  unfold dsKBFZ; infer_instance

theorem bornFloorZ_floor (γf : GName) (z : Prop) (Dl Dn : backend.Data) :
    bornFloorZ (GF := GF) γf z Dl Dn ⊢ bornFloor γf Dl Dn := by
  iintro H
  iunfold bornFloorZ at H
  icases H with ⟨%f, Ha, %h⟩
  iunfold bornFloor
  iexists f
  iframe Ha
  ipureintro; exact ⟨h.1, h.2.1⟩

theorem dsKBFZ_dsKBF (c : DataNU) (γf : GName) (z : Prop) (r : Option Nat) (Dl Dn : backend.Data) :
    dsKBFZ (GF := GF) c γf z r Dl Dn ⊢ dsKBF c γf r Dl Dn := by
  iintro H
  iunfold dsKBFZ at H
  icases H with ⟨Hk, Hf⟩
  iunfold dsKBF
  iframe Hk
  iapply bornFloorZ_floor $$ Hf

/-- At a false `z`, `dsKBF` is the rest payload. -/
theorem dsKBF_dsKBFZ (c : DataNU) (γf : GName) (z : Prop) (hz : ¬ z) (r : Option Nat) (Dl Dn : backend.Data) :
    dsKBF (GF := GF) c γf r Dl Dn ⊢ dsKBFZ c γf z r Dl Dn := by
  iintro H
  iunfold dsKBF at H
  icases H with ⟨Hk, Hf⟩
  iunfold bornFloor at Hf
  icases Hf with ⟨%f, Ha, %h⟩
  iunfold dsKBFZ
  iframe Hk
  iunfold bornFloorZ
  iexists f
  iframe Ha
  ipureintro; exact ⟨h.1, h.2, fun h' => absurd h' hz⟩


/-- (I-F, D3-13; Data/K1 step 4, ledger fdcd861410f) **A pre-`Create` backend**: stored index 0 and `∅` or the meta
bucket alone: what `bootstrapBackend`'s commits leave (`bootstrap.go:322-345`), before `wal.Create` (`:118`) and
`Finalize` (`:126`); `dataCrashCU`'s outcome row. -/
def preCreateB (D : backend.Data) : Prop := bootStageB D ∧ bkPreImageU D

/-- (I-B, I-F) **A pre-image's stored index is 0** (`bkPreImage_metaIdxOf`'s text at `bkPreImageU`): neither `∅` nor
`CreateMetaBucket`'s data has a `consistent_index` key. -/
theorem bkPreImageU_metaIdx {D : backend.Data} (h : bkPreImageU D) : metaIdx D = W64 0 := by
  unfold metaIdx
  rcases h with rfl | rfl
  · simp [backend.dget]
  · rw [backend.dget_insert]; simp

theorem preCreateB_metaIdx {D : backend.Data} (h : preCreateB D) : metaIdx D = W64 0 :=
  bkPreImageU_metaIdx h.2

/-- (I-F; Data/K1 step 4, ledger fdcd861410f) **`Finalize`'s one-shot, in the data's stage**: the born store's
representation holds, beside its share of the stage `γb` at `n`, either the `Finalize` token `γpf` with the stage's
lower bound 2 (the bump to 2 gave the token up), or `n < 2`. The born instance of the facade's `preFinU` is the token:
its holder knows the stage is below 2 (`preFinB_lt`), so a crash then leaves pre-`Create` data only. -/
def preFinB (γpf γb : GName) (n : Nat) : IProp GF :=
  iprop((token γpf ∗ monoNatLbOwn γb 2) ∨ ⌜n < 2⌝)

instance preFinB_timeless (γpf γb : GName) (n : Nat) : Timeless (preFinB (GF := GF) γpf γb n) := by
  unfold preFinB; infer_instance

/-- The token's holder knows the stage is below 2. -/
theorem preFinB_lt (γpf γb : GName) (q : Qp) (n : Nat) :
    token (GF := GF) γpf -∗ preFinB γpf γb n -∗ monoNatAuthOwn γb q n -∗ ⌜n < 2⌝ := by
  iintro Ht Hp Ha
  iunfold preFinB at Hp
  icases Hp with (⟨Ht', -⟩ | %h)
  · iexfalso; iapply token_exclusive $$ Ht Ht'
  · ipureintro; exact h

/-- Beside the token, a lower bound 2 of the stage is refuted. -/
theorem preFinB_lb (γpf γb : GName) (q : Qp) (n : Nat) :
    token (GF := GF) γpf -∗ preFinB γpf γb n -∗ monoNatAuthOwn γb q n -∗ monoNatLbOwn γb 2 -∗ False := by
  iintro Ht Hp Ha #Hl
  ihave %h := preFinB_lt γpf γb q n $$ Ht Hp [Ha]
  · iexact Ha
  icases monoNatLbOwn_valid γb q n 2 $$ Ha Hl with %h2
  ipureintro; omega

/-- (I-L, I-B) **D10's payload at the guard `o`**. Both certificates refer to the actual bytes. Only
a change visible to K1 requires a pending certificate independent of the snapshot's provenance. -/
def dsKBP (γ : SrvRaft) (o : Prop) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img skelP C (dataOf Dl) ∧ Img skelP C (dataOf Dn) ∧ uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)⌝ ∗
    dbCertP γ o r Dl ∗ dbCertP γ o r Dn ∗ (⌜dataOf Dn ≠ dataOf Dl⌝ → dbCertP γ o none Dn))

/-- (I-L, I-B) **A commit's certificate at the guard `o`** (`dsIC` at `o = True`). -/
def dsICP (γ : SrvRaft) (o : Prop) (Dn S : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img skelP C (dataOf S) ∧ uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗ dbCertP γ o none S)

/-- (I-L, I-B, I-S, I-F; v6.1 item 2, Data/K1 step 4) **The running backend's payload at the actual pair `(Dl, Dn)` and
the live stage**: the commit owner's share of the data's stage at `n`, D10's payload with its rows at `n < 3` (below
`bootClosed`), the pair pre-`Create` below stage 2 (before `Finalize`), and (ledger "P1 in code", data-r5 lead 5) the
backend's cap `γc` at the durable data's stored index, which every step raises; the store's floor stays below it
(`floorRowB`). -/
def kbStageB (c : DataNU) (γc γb : GName) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ n : Nat, monoNatAuthOwn γb (1 : Qp).half n ∗ dsKBP c.γ (n < 3) r Dl Dn ∗
    ⌜n = 0 → preCreateB Dl ∧ preCreateB Dn⌝ ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx Dl)))

/-- (I-S; ledger "P1 in code", data-r5 lead 5) **The store's floor below a backend's cap**: the floor's authority at
`f` and the cap `γc` (the stored index of the backend's durable data, `kbStageB`'s) at least `f`. The `ropen`, `ren` and
`run` arms hold it at the cap their pin names; the payload's steps only raise the cap, so the bound survives them. -/
def floorRowB (γf γc : GName) : IProp GF :=
  iprop(∃ f : Nat, floorAuth γf f ∗ monoNatLbOwn γc f)

instance floorRowB_timeless (γf γc : GName) : Timeless (floorRowB (GF := GF) γf γc) := by
  unfold floorRowB; infer_instance

/-- (I-S) **The floor against the cap**: beside the cap at `Dl` (and `idx Dl ≤ idx Dn`), the floor row is the payload's
old floor `bornFloor γf Dl Dn`. -/
theorem floorRowB_floor (γf γc : GName) (Dl Dn : backend.Data) (h : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)) :
    floorRowB (GF := GF) γf γc -∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx Dl)) -∗
      bornFloor γf Dl Dn ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx Dl)) := by
  iintro Hr Hc
  iunfold floorRowB at Hr
  icases Hr with ⟨%f, Ha, #Hl⟩
  ihave %hv := monoNatLbOwn_valid γc 1 (uint.nat (metaIdx Dl)) f $$ Hc Hl
  iframe Hc
  iunfold bornFloor
  iexists f
  iframe Ha
  ipureintro; omega

/-- (I-S; ledger "P2", data-r5 lead 6) **The store's floor below a backend's cap and the take's ceiling `u`** (the
`running` arm's): `floorRowB`'s rows with the floor at most `u`, the ceiling code's half of the run view names
(`BornPh.running … u`). Every raise of the floor in the `running` arm keeps it (`floorCeilB_raise`, `floorCeilB_install`),
so a live take of `j` with `u < j` knows the floor below `j`, and no raise passes `j` while the install is in flight. -/
def floorCeilB (γf γc : GName) (u : Nat) : IProp GF :=
  iprop(∃ f : Nat, floorAuth γf f ∗ monoNatLbOwn γc f ∗ ⌜f ≤ u⌝)

instance floorCeilB_timeless (γf γc : GName) (u : Nat) : Timeless (floorCeilB (GF := GF) γf γc u) := by
  unfold floorCeilB; infer_instance

/-- The ceiling forgotten: the floor row (what the crash reads). -/
theorem floorCeilB_row (γf γc : GName) (u : Nat) : floorCeilB (GF := GF) γf γc u ⊢ floorRowB γf γc := by
  iintro H
  iunfold floorCeilB at H
  icases H with ⟨%f, Ha, #Hl, -⟩
  iunfold floorRowB
  iexists f
  iframe Ha Hl

/-- **A floor lower bound is at most the ceiling.** -/
theorem floorCeilB_lb (γf γc : GName) (u k : Nat) :
    floorCeilB (GF := GF) γf γc u -∗ monoNatLbOwn γf k -∗ floorCeilB γf γc u ∗ ⌜k ≤ u⌝ := by
  iintro H #Hk
  iunfold floorCeilB at H
  icases H with ⟨%f, Ha, #Hl, %hf⟩
  ihave %hv := floorAuth_lb_valid γf f k $$ Ha Hk
  isplitl
  · iunfold floorCeilB; iexists f; iframe Ha Hl; ipureintro; exact hf
  · ipureintro; omega

/-- **The ceiling raised** (the floor unchanged). -/
theorem floorCeilB_mono (γf γc : GName) (u u' : Nat) (h : u ≤ u') :
    floorCeilB (GF := GF) γf γc u ⊢ floorCeilB γf γc u' := by
  iintro H
  iunfold floorCeilB at H
  icases H with ⟨%f, Ha, #Hl, %hf⟩
  iunfold floorCeilB
  iexists f
  iframe Ha Hl
  ipureintro; omega

/-- **The floor raised to `a`** (I-S; rmOpt's raise at the snapshot's commit): below the cap's receipt at `a` and the
ceiling, the floor reaches `a`, and its lower bound is minted. -/
theorem floorCeilB_raise (γf γc : GName) (u a : Nat) (ha : a ≤ u) :
    floorCeilB (GF := GF) γf γc u -∗ monoNatLbOwn γc a -∗ □ (⌜0 < a⌝ → floorNz γf) ==∗
      floorCeilB γf γc u ∗ monoNatLbOwn γf a := by
  iintro H #Ha #Hnz
  iunfold floorCeilB at H
  icases H with ⟨%f, Hf, #Hl, %hf⟩
  iunfold floorAuth at Hf
  icases Hf with ⟨Hf, #Hf0⟩
  ihave #Hnz' : iprop(□ (⌜0 < max f a⌝ → floorNz γf)) $$ []
  · iintro !> %hp
    rcases Nat.le_total f a with h | h
    · rw [Nat.max_eq_right h] at hp; iapply Hnz; ipureintro; exact hp
    · rw [Nat.max_eq_left h] at hp; iapply Hf0; ipureintro; exact hp
  imod floorAuth_raise γf f (max f a) (Nat.le_max_left f a) $$ [Hf] Hnz' with ⟨Hf, #Hm⟩
  · iunfold floorAuth; iframe Hf Hf0
  imodintro
  isplitl
  · iunfold floorCeilB
    iexists max f a
    iframe Hf
    isplitr
    · rcases Nat.le_total f a with h | h
      · rw [Nat.max_eq_right h]; iexact Ha
      · rw [Nat.max_eq_left h]; iexact Hl
    · ipureintro; omega
  · iapply monoNatLbOwn_le a (Nat.le_max_right f a) $$ Hm

/-- **The install's durable completion** (I-S; ledger 41af8b64f80's P1/P2): the floor below the ceiling `u ≤ j` moves
under the new backend's cap `γc'` (its receipt at `j`), raised to `j`, the ceiling `j`; the floor's lower bound at `j`
minted (what `rmLiveB j` needs). -/
theorem floorCeilB_install (γf γc γc' : GName) (u j : Nat) (h : u ≤ j) :
    floorCeilB (GF := GF) γf γc u -∗ monoNatLbOwn γc' j -∗ □ (⌜0 < j⌝ → floorNz γf) ==∗
      floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  iintro H #Hj #Hnz
  iunfold floorCeilB at H
  icases H with ⟨%f, Hf, -, %hf⟩
  imod floorAuth_raise γf f j (by omega) $$ Hf Hnz with ⟨Hf, #Hm⟩
  imodintro
  iframe Hm
  iunfold floorCeilB
  iexists j
  iframe Hf Hj
  ipureintro; exact Nat.le_refl j

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dsKBP_timeless (γ : SrvRaft) (o : Prop) (r : Option Nat) (Dl Dn : backend.Data) :
    Timeless (dsKBP (GF := GF) γ o r Dl Dn) := by
  unfold dsKBP; infer_instance

instance kbStageB_timeless (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data) :
    Timeless (kbStageB (GF := GF) c γf γb r Dl Dn) := by
  unfold kbStageB; infer_instance

/-- (I-S, I-L; ledger "P1 in code", data-r5 lead 5) **A backend's payload at its cap, with the store's floor below
the cap**: the `ren` arm's old backend (closed, its payload in the store's body). -/
def kbCapB (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ γc : GName, floorRowB γf γc ∗ kbStageB c γc γb r Dl Dn)

instance kbCapB_timeless (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data) :
    Timeless (kbCapB (GF := GF) c γf γb r Dl Dn) := by
  unfold kbCapB; infer_instance

/-- (I-L, I-B, I-F; coordinator 2026-12-12, P3; Data/K1 step 4) **A commit's certificate, as an access law at the
commit owner's stage share**: given the commit owner's share of the data's stage at the `n` it holds, the certificate
of the new data `S` at that stage's guard (`dsICP c.γ (n < 3)`: strict once the boot window is closed) and, below
stage 2 (before `Finalize`), `S` pre-`Create` (obligation B-pre, the backend's: the commits then are
`bootstrapBackend`'s meta bucket, `bootstrap.go:322-345`), the share given back. The backend's
commit invariant keeps it as its certificate `IC` (`cmtInvKc`'s, `□ IC Dn S`, applied in `kbStepI` beside the payload
`kbStageB`, which holds the share): the stage is read when the commit applies the certificate, not when the producer
made it, so a narrowing in between (1 → 2) is seen. The boxed law also remains usable with a later share
after the pair changes (DataHookStage.kbStageIC_replay). -/
def kbStageIC (c : DataNU) (γb : GName) (Dn S : backend.Data) : IProp GF :=
  iprop(∀ n : Nat, monoNatAuthOwn γb (1 : Qp).half n ==∗ monoNatAuthOwn γb (1 : Qp).half n ∗ dsICP c.γ (n < 3) Dn S ∗
    ⌜n = 0 → preCreateB S⌝)

theorem dbCertP_none_r (γ : SrvRaft) (o : Prop) (r : Option Nat) (D : backend.Data) :
    dbCertP (GF := GF) γ o none D ⊢ dbCertP γ o r D := by
  unfold dbCertP
  exact sep_mono .rfl (sep_mono .rfl (dsRt_none γ.cl r D))

theorem dsKBP_mono (γ : SrvRaft) {o o' : Prop} (h : o → o') (r : Option Nat) (Dl Dn : backend.Data) :
    dsKBP (GF := GF) γ o r Dl Dn ⊢ dsKBP γ o' r Dl Dn := by
  iintro H
  iunfold dsKBP at H
  icases H with ⟨%C, #Hc, %hI, #Hl, #Hn, #Hnn⟩
  iunfold dsKBP
  iexists C
  iframe Hc
  isplitr; · ipureintro; exact hI
  isplitr; · iapply dbCertP_mono γ h r Dl $$ Hl
  isplitr; · iapply dbCertP_mono γ h r Dn $$ Hn
  iintro %hne
  ihave #Hx := Hnn $$ %hne
  iapply dbCertP_mono γ h none Dn $$ Hx

/-- The weak payload is the payload at an open guard. -/
theorem dsKBP_of_dsKB (γ : SrvRaft) {o : Prop} (ho : o) (r : Option Nat) (Dl Dn : backend.Data) :
    dsKB (GF := GF) γ r Dl Dn ⊢ dsKBP γ o r Dl Dn := by
  iintro H
  iunfold dsKB at H
  icases H with ⟨%C, #Hc, %hI, #Hl, #Hn, #Hnn⟩
  iunfold dsKBP
  iexists C
  iframe Hc
  isplitr; · ipureintro; exact hI
  isplitr; · iapply (dbCertP_true γ ho r Dl).2 $$ Hl
  isplitr; · iapply (dbCertP_true γ ho r Dn).2 $$ Hn
  iintro %hne
  have hbytes : Dn ≠ Dl := fun e => hne (congrArg dataOf e)
  ihave #Hx := Hnn $$ %hbytes
  iapply (dbCertP_true γ ho none Dn).2 $$ Hx

/-- (I-F) **The stage's whole authority as its two shares** (the representation's and the `rest` arm's). -/
theorem monoNatAuthOwn_halves (γ : GName) (n : Nat) :
    monoNatAuthOwn (GF := GF) γ 1 n ⊢ monoNatAuthOwn γ (1 : Qp).half n ∗ monoNatAuthOwn γ (1 : Qp).half n := by
  have hsp := ((monoNatAuthOwn_fractional (GF := GF) γ n).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp
  exact hsp.1

/-- **(1) The fresh boot open at a named cap** (rest → ropen; I-F, I-B; lead 36's plan, step 2; ledger "The fresh open
does not move the stage", Data/K1 lead 43): the `rest` arm's share of the stage at `n` (below 3: 0 at a fresh start) and
its weak payload at `(D, D)`, a pre-`Create` datum, give the commit owner's payload `kbStageB` at `n` and the floor row,
with the cap `γc` named by the caller before the open (its whole authority at the datum's index), so that a crash mode
fixed before the call (`openSeedMd c γc …`) can name it. The stage is not moved: an aborted open returns the share as it
was, and `Finalize` moves it to 2 (`kbStageB_finalize`). -/
theorem kbStageB_open_at (c : DataNU) (γf γb γc : GName) (r : Option Nat) (D : backend.Data) (hD : preCreateB D)
    (n : Nat) (hn : n < 3) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half n ∗ dsKBF c γf r D D ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ==∗
      kbStageB c γc γb r D D ∗ floorRowB γf γc := by
  iintro ⟨H2, HK, Hc⟩
  iunfold dsKBF at HK
  icases HK with ⟨HK, Hf⟩
  iunfold bornFloor at Hf
  icases Hf with ⟨%f, Hf, %hf⟩
  ihave #Hcl := monoNatLbOwn_get γc 1 (uint.nat (metaIdx D)) $$ Hc
  ihave #Hcf := monoNatLbOwn_le f hf.1 $$ Hcl
  ihave HK := dsKBP_of_dsKB c.γ (o := n < 3) hn r D D $$ HK
  imodintro
  isplitl [H2 HK Hc]
  · iunfold kbStageB
    iexists n
    iframe H2 HK Hc
    ipureintro; exact fun _ => ⟨hD, hD⟩
  · iunfold floorRowB; iexists f; iframe Hf Hcf

/-- (I-B, I-F) **`kbStageB_open_at` at a cap allocated at 0** (before the call, when the datum is not yet known): a
pre-`Create` datum's stored index is 0 (`preCreateB_metaIdx`). -/
theorem kbStageB_open_at0 (c : DataNU) (γf γb γc : GName) (r : Option Nat) (D : backend.Data) (hD : preCreateB D)
    (n : Nat) (hn : n < 3) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half n ∗ dsKBF c γf r D D ∗ monoNatAuthOwn γc 1 0 ==∗
      kbStageB c γc γb r D D ∗ floorRowB γf γc := by
  have h0 : uint.nat (metaIdx D) = 0 := by rw [preCreateB_metaIdx hD]; rfl
  have := kbStageB_open_at (GF := GF) c γf γb γc r D hD n hn
  rw [h0] at this
  exact this

/-- **(1) The fresh boot open** (rest → ropen, the stage kept): the `rest` arm's share of the stage at `n` and the
open's weak payload at `(D, D)`, a pre-`Create` datum (`bootstrapBackend.spec`'s first-start arm's `bkPreImage`), give
the commit owner's payload `kbStageB` at `n` and the floor row (the cap allocated here: `kbStageB_open_at`). -/
theorem kbStageB_open (c : DataNU) (γf γb : GName) (r : Option Nat) (D : backend.Data) (hD : preCreateB D)
    (n : Nat) (hn : n < 3) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half n ∗ dsKBF c γf r D D ==∗ ∃ γc : GName,
      kbStageB c γc γb r D D ∗ floorRowB γf γc := by
  iintro ⟨Ha, HK⟩
  imod (mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D))) with ⟨%γc, Hc, -⟩
  imod kbStageB_open_at c γf γb γc r D hD n hn $$ [Ha HK Hc] with ⟨HK, Hf⟩
  · iframe Ha HK Hc
  imodintro
  iexists γc
  iframe HK Hf

/-- **(1b) Stage-1 open at a named cap** (rest → ropen on a torn/hard-stop WAL with a non-pre-`Create` existing
backend `D`, bumping both shares of `γb` from `0` to `1`): preserves the real stored index and cap `uint.nat (metaIdx D)`
without requiring `preCreateB D`. -/
theorem kbStageB_open_at1 (c : DataNU) (γf γb γc : GName) (r : Option Nat) (D : backend.Data) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half 0 ∗ monoNatAuthOwn γb (1 : Qp).half 0 ∗
      dsKBF c γf r D D ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ==∗
      monoNatAuthOwn γb (1 : Qp).half 1 ∗ kbStageB c γc γb r D D ∗ floorRowB γf γc := by
  iintro ⟨Hs, H2, HK, Hc⟩
  have hsp := ((monoNatAuthOwn_fractional (GF := GF) γb 0).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp
  ihave Ha := hsp.2 $$ [Hs H2]
  · iframe Hs H2
  imod (mono_nat_own_update (GF := GF) (γ := γb) 1 (by omega)) $$ Ha with ⟨Ha, -⟩
  have hsp1 := ((monoNatAuthOwn_fractional (GF := GF) γb 1).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp1
  icases hsp1.1 $$ Ha with ⟨H1, H2⟩
  iunfold dsKBF at HK
  icases HK with ⟨HK, Hf⟩
  iunfold bornFloor at Hf
  icases Hf with ⟨%f, Hf, %hf⟩
  ihave #Hcl := monoNatLbOwn_get γc 1 (uint.nat (metaIdx D)) $$ Hc
  ihave #Hcf := monoNatLbOwn_le f hf.1 $$ Hcl
  ihave HK := dsKBP_of_dsKB c.γ (o := 1 < 3) (by omega) r D D $$ HK
  imodintro
  iframe H1
  isplitl [H2 HK Hc]
  · iunfold kbStageB
    iexists 1
    iframe H2 HK Hc
    ipureintro; omega
  · iunfold floorRowB; iexists f; iframe Hf Hcf

/-- I-L, I-B, I-F. At the stage held by the payload, move the pair using the new image
certified at this same stage. Both the access law and a direct observation can supply this row. -/
theorem kbStageB_step_rows (c : DataNU) (γc γb : GName) (r : Option Nat) (Dl Dn S : Data)
    (n : Nat) (hpre : n = 0 → preCreateB Dl ∧ preCreateB Dn) (hpS : n = 0 → preCreateB S) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half n -∗ dsKBP c.γ (n < 3) r Dl Dn -∗
    monoNatAuthOwn γc 1 (uint.nat (metaIdx Dl)) -∗ dbCertP c.γ (n < 3) r S -∗
    (⌜dataOf S ≠ dataOf Dn⌝ → dbCertP c.γ (n < 3) none S) -∗
    ⌜uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ==∗ kbStageB c γc γb r Dn S := by
  iintro Ha HK Hf #HS Hdiff %hle
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hM, #Hl, #Hn, #Hnn⟩
  ihave #Hcopy := HS
  iunfold dbCertP at Hcopy
  icases Hcopy with ⟨-, ⟨%m, #Hconf, -⟩, -⟩
  icases confAt_committed c.γ.cl _ m $$ Hconf with ⟨%C', #Hlb, %hb⟩
  have hI := (Img_dataOf_iff C' S).2 hb
  ihave #Hc' : skelClb c.γ.cl C' $$ []
  · iunfold skelClb; iexact Hlb
  have hlaw : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C' -∗ ⌜C <+: C' ∨ C' <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) c.γ.cl C C'
  icases hlaw $$ Hc Hc' with %hcmp
  imod (mono_nat_own_update (GF := GF) (γ := γc) (uint.nat (metaIdx Dn)) hM.2.2) $$ Hf with ⟨Hf, -⟩
  imodintro
  iunfold kbStageB
  iexists n
  iframe Ha
  isplitr [Hf]
  · iunfold dsKBP
    obtain ⟨hl, hn, ho⟩ := hM
    rcases hcmp with hp | hp
    · iexists C'; iframe Hc' Hdiff; isplitr
      · ipureintro; exact ⟨Skel.Model.Img_prefix hp hn, hI, hle⟩
      · isplitl; iexact Hn; iexact HS
    · iexists C; iframe Hc Hdiff; isplitr
      · ipureintro; exact ⟨hn, Skel.Model.Img_prefix hp hI, hle⟩
      · isplitl; iexact Hn; iexact HS
  · isplitr; · ipureintro; exact fun h => ⟨(hpre h).2, hpS h⟩
    iexact Hf

/-- I-B. An ordinary independent commit certificate supplies both rows. -/
theorem kbStageB_step_at (c : DataNU) (γc γb : GName) (r : Option Nat) (Dl Dn S : Data)
    (n : Nat) (hpre : n = 0 → preCreateB Dl ∧ preCreateB Dn) (hpS : n = 0 → preCreateB S) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half n -∗ dsKBP c.γ (n < 3) r Dl Dn -∗
    monoNatAuthOwn γc 1 (uint.nat (metaIdx Dl)) -∗ dsICP c.γ (n < 3) Dn S ==∗ kbStageB c γc γb r Dn S := by
  iintro Ha HK Hf Hic
  iunfold dsICP at Hic
  icases Hic with ⟨%C, -, ⟨-, %hle⟩, #HS0⟩
  ihave #HS := dbCertP_none_r c.γ (n < 3) r S $$ HS0
  iapply kbStageB_step_rows c γc γb r Dl Dn S n hpre hpS $$ Ha HK Hf HS [] %hle
  iintro -; iexact HS0

/-- **(2) A commit** (`kbStepI`'s shape at the live stage, the provenance kept as `dsKB_step`'s): the producer's obligation is a certificate at the guard of
the stage it reads off the commit owner's share (`dsICP c.γ (n < 3) Dn S`, and `S` pre-`Create` below 2), given once at
the commit; the pending data becomes durable, `S` pending, the floor kept. -/
theorem kbStageB_step (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn S : backend.Data) :
    kbStageB (GF := GF) c γf γb r Dl Dn -∗ kbStageIC c γb Dn S ==∗ kbStageB c γf γb r Dn S := by
  iintro HK HP
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hf⟩
  iunfold kbStageIC at HP
  imod HP $$ %n Ha with ⟨Ha, Hic, %hpS⟩
  iapply kbStageB_step_at c γf γb r Dl Dn S n hpre hpS $$ Ha HK Hf Hic

/-- The network's image of the datum closes its row at any guard (the membership and raft-term rows kept). -/
theorem dbCertP_img_close (γ : SrvRaft) {o : Prop} (o' : Prop) (r : Option Nat) (D : backend.Data) :
    srvImageOn (GF := GF) γ (metaIdx D) D -∗ dbCertP γ o r D -∗ dbCertP γ o' r D := by
  iintro #Hi #Hc
  unfold dbCertP
  icases Hc with ⟨-, #Hm, #Hr⟩
  iframe Hm Hr; ileft; iexact Hi

/-- **(3a) `Finalize`** (`n → 2` from below 2, `bootstrap.go:126`, Data/K1 step 4; 0 → 2 since the open keeps the
stage, ledger "The fresh open does not move the stage"): the store's share at `n ≤ 2`, the payload at the actual pair and
the `Finalize` token move both shares to 2 at one step; the token goes into `preFinB` (the representation's row at 2), so
its holder can no longer claim a stage below 2. The rows are kept (the window stays open). -/
theorem kbStageB_finalize (c : DataNU) (γf γb γpf : GName) (r : Option Nat) (Dl Dn : backend.Data) (n : Nat)
    (hn : n ≤ 2) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half n -∗ kbStageB c γf γb r Dl Dn -∗ token γpf ==∗
      monoNatAuthOwn γb (1 : Qp).half 2 ∗ kbStageB c γf γb r Dl Dn ∗ preFinB γpf γb 2 := by
  iintro Hs HK Ht
  iunfold kbStageB at HK
  icases HK with ⟨%n', Hc, HK, %hpre, Hf⟩
  ihave %hag := monoNatAuthOwn_agree γb _ _ n' n $$ Hc Hs
  obtain ⟨-, rfl⟩ := hag
  have hsp := ((monoNatAuthOwn_fractional (GF := GF) γb n').fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp
  ihave Ha := hsp.2 $$ [Hs Hc]
  · iframe Hs Hc
  imod (mono_nat_own_update (GF := GF) (γ := γb) 2 hn) $$ Ha with ⟨Ha, #Hb⟩
  have hsp2 := ((monoNatAuthOwn_fractional (GF := GF) γb 2).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp2
  ihave ⟨H1, H2⟩ := hsp2.1 $$ Ha
  ihave HK := dsKBP_mono c.γ (o := n' < 3) (o' := 2 < 3) (fun _ => by omega) r Dl Dn $$ HK
  imodintro
  iframe H1
  isplitl [H2 HK Hf]
  · iunfold kbStageB
    iexists 2
    iframe H2 HK Hf
    ipureintro; omega
  · iunfold preFinB; ileft; iframe Ht Hb

/-- **(3b) The narrowing** (2 → 3, `Start`): the store's share at 2 and the payload at the actual pair, with the
network's image of each actual datum, move both shares and both rows at one step; mints `bootClosed`. -/
theorem kbStageB_narrow (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half 2 -∗ kbStageB c γf γb r Dl Dn -∗
      srvImageOn c.γ (metaIdx Dl) Dl -∗ srvImageOn c.γ (metaIdx Dn) Dn ==∗
      monoNatAuthOwn γb (1 : Qp).half 3 ∗ kbStageB c γf γb r Dl Dn ∗ bootClosed γb := by
  iintro Hs HK #Hil #Hin
  iunfold kbStageB at HK
  icases HK with ⟨%n, Hc, HK, -, Hf⟩
  ihave %hag := monoNatAuthOwn_agree γb _ _ n 2 $$ Hc Hs
  obtain ⟨-, rfl⟩ := hag
  have hsp := ((monoNatAuthOwn_fractional (GF := GF) γb 2).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp
  ihave Ha := hsp.2 $$ [Hs Hc]
  · iframe Hs Hc
  imod (mono_nat_own_update (GF := GF) (γ := γb) 3 (by omega)) $$ Ha with ⟨Ha, #Hb⟩
  have hsp2 := ((monoNatAuthOwn_fractional (GF := GF) γb 3).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp2
  ihave ⟨H1, H2⟩ := hsp2.1 $$ Ha
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hI, #Hl, #Hn, #Hnn⟩
  imodintro
  iframe H1
  isplitl [H2 Hf]
  · iunfold kbStageB
    iexists 3
    iframe H2 Hf
    isplitl
    · iunfold dsKBP
      iexists C
      iframe Hc
      isplitr; · ipureintro; exact hI
      isplitr; · iapply dbCertP_img_close c.γ (3 < 3) r Dl $$ Hil Hl
      isplitr; · iapply dbCertP_img_close c.γ (3 < 3) r Dn $$ Hin Hn
      iintro %hne
      ihave #Hx := Hnn $$ %hne
      iapply dbCertP_img_close c.γ (3 < 3) none Dn $$ Hin Hx
    · ipureintro; omega
  · iunfold bootClosed; iexact Hb

/-- **(3c) The pair's pre-`Create` row, read** (persistent, Data/K1 step 4): the actual pair is pre-`Create`, or the
stage is at least 1 (either `bh` opened a non-pre-`Create` backend beside a made WAL, or `Finalize` ran). -/
theorem kbStageB_pre (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data) :
    kbStageB (GF := GF) c γf γb r Dl Dn ⊢
      kbStageB c γf γb r Dl Dn ∗ (⌜preCreateB Dl ∧ preCreateB Dn⌝ ∨ monoNatLbOwn γb 1) := by
  iintro HK
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hf⟩
  by_cases hn : n = 0
  · isplitl
    · iunfold kbStageB; iexists n; iframe Ha HK Hf; ipureintro; exact hpre
    · ileft; ipureintro; exact hpre hn
  · ihave #Hl := monoNatLbOwn_get γb _ n $$ Ha
    ihave #Hl1 := monoNatLbOwn_le 1 (by omega) $$ Hl
    isplitl
    · iunfold kbStageB; iexists n; iframe Ha HK Hf; ipureintro; exact hpre
    · iright; iexact Hl1

/-- **(4) The payload at a crash, either cut**: beside a surviving WAL `w'` whose guard holds, the payload's rows at
the actual pair are `dbCertAt` at `w'` (the commit owner's share alone decides: at a retained record the stage is 3 and
the rows strict, `dbCertAt_saved`; at the empty cut the boot window may stay open). -/
theorem kbStageB_crash (c : DataNU) (γf γc γb : GName) (r : Option Nat) (Dl Dn : backend.Data)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) :
    kbStageB (GF := GF) c γc γb r Dl Dn -∗ floorRowB γf γc -∗ □ (⌜¬ noRecord w'⌝ → bootClosed γb) -∗
      dsKBP c.γ (noRecord w') r Dl Dn ∗ bornFloor γf Dl Dn := by
  iintro HK Hr #Hw
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, -, Hc⟩
  ihave %hn := bootBit_noRecord γb _ n w' $$ [Ha]
  · iframe Ha Hw
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hcl, %hI, #Hl, #Hn, #Hnn⟩
  icases floorRowB_floor γf γc Dl Dn hI.2.2 $$ Hr Hc with ⟨Hf, -⟩
  iframe Hf
  iapply dsKBP_mono c.γ hn r Dl Dn
  iunfold dsKBP
  iexists C
  iframe Hcl Hl Hn Hnn
  ipureintro; exact hI

/-- (P3) **The payload's step at a commit point** (`kbStepI` at `kbStageB` and the access law `kbStageIC`): a commit
that keeps the pending data keeps the payload; otherwise `kbStageB_step`. -/
theorem kbStageB_stepI (c : DataNU) (γf γb : GName) (r : Option Nat) :
    ⊢ backend.kbStepI (GF := GF) (kbStageB c γf γb r) (kbStageIC c γb) := by
  iunfold backend.kbStepI
  iintro !> %Dl %Dn %S HK #HP
  by_cases hS : S = Dn
  · subst hS
    rw [if_pos rfl]
    imodintro; iexact HK
  · rw [if_neg hS]
    iapply kbStageB_step c γf γb r Dl Dn S $$ HK HP

/-- **The payload's resync** (`kbSyncI` at `kbStageB`; `tx.go:615-624`, the commit's data durable): the pending data's
rows are the durable one's, the floor below it, the share kept. -/
theorem kbStageB_sync (c : DataNU) (γf γb : GName) (r : Option Nat) :
    ⊢ backend.kbSyncI (GF := GF) (kbStageB c γf γb r) (fun _ => iprop(True)) := by
  iunfold backend.kbSyncI
  iintro !> %Dl %Dn HK
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hf⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hI, -, #Hn, -⟩
  imod (mono_nat_own_update (GF := GF) (γ := γf) (uint.nat (metaIdx Dn)) hI.2.2) $$ Hf with ⟨Hf, -⟩
  imodintro
  isplitl
  · iunfold kbStageB
    iexists n
    iframe Ha
    isplitr [Hf]
    · iunfold dsKBP
      iexists C
      iframe Hc
      isplitr; · ipureintro; exact ⟨hI.2.1, hI.2.1, Nat.le_refl _⟩
      isplitl; iexact Hn; isplitl; iexact Hn
      iintro %h; exact absurd rfl h
    · isplitr; · ipureintro; exact fun h => ⟨(hpre h).2, (hpre h).2⟩
      iexact Hf
  · iintro !>; ipureintro; trivial

/-- (P2) **The payload's rows beside a WAL `w'`, the payload kept** (persistent, from the WAL's guard): the commit
owner's share decides the guard (`dbCertP_bit_crash`), so at a WAL with a record the rows are strict. The running
store's crash law takes it (`dataRunB`'s law at `noRecord w'`). -/
theorem kbStageB_atLaw (c : DataNU) (γf γb : GName) (r : Option Nat) (w' : Perennial.EtcdGrove.Robust.WalAbs) :
    □ (⌜¬ noRecord w'⌝ → bootClosed γb) ⊢
      □ (∀ (Dl Dn : backend.Data), kbStageB (GF := GF) c γf γb r Dl Dn -∗ kbStageB c γf γb r Dl Dn ∗
        dbCertAt c.γ w' r Dl ∗ dbCertAt c.γ w' r Dn ∗ (⌜dataOf Dn ≠ dataOf Dl⌝ → dbCertAt c.γ w' none Dn)) := by
  iintro #Hw
  iintro !> %Dl %Dn HK
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hf⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hI, #Hl, #Hn, #Hnn⟩
  icases dbCertP_bit_crash c.γ γb _ n w' r Dl $$ Ha Hw Hl with ⟨Ha, #Hl'⟩
  icases dbCertP_bit_crash c.γ γb _ n w' r Dn $$ Ha Hw Hn with ⟨Ha, #Hn'⟩
  by_cases hne : dataOf Dn ≠ dataOf Dl
  · ihave #Hx := Hnn $$ %hne
    icases dbCertP_bit_crash c.γ γb _ n w' none Dn $$ Ha Hw Hx with ⟨Ha, #Hx'⟩
    iframe Hl' Hn'
    isplitl
    · iunfold kbStageB; iexists n; iframe Ha Hf
      isplitl
      · iunfold dsKBP; iexists C; iframe Hc Hl Hn Hnn; ipureintro; exact hI
      · ipureintro; exact hpre
    · iintro -; iexact Hx'
  · iframe Hl' Hn'
    isplitl
    · iunfold kbStageB; iexists n; iframe Ha Hf
      isplitl
      · iunfold dsKBP; iexists C; iframe Hc Hl Hn Hnn; ipureintro; exact hI
      · ipureintro; exact hpre
    · iintro %h; exact absurd h hne

/-! ### v6.1 item 3's tests at the stage level (Data/K1 step 4, ledger fdcd861410f) -/

/-- **Test 1a (first `Save`, both cuts)**: the fresh boot's stage sequence, open (0 → 1), `Finalize` (1 → 2) and the
narrowing (2 → 3), mints `bootClosed` (what the WAL's first record write takes); a crash beside any surviving WAL `w'`
(the WAL's guard then holds) finds the payload's rows at `noRecord w'`: strict when the record survived, at the open
guard when it was lost. -/
example (c : DataNU) (γf γb γpf : GName) (r : Option Nat) (D : backend.Data) (hD : preCreateB D)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half 0 -∗ monoNatAuthOwn γb (1 : Qp).half 0 -∗ dsKBF c γf r D D -∗ token γpf -∗
      srvImageOn c.γ (metaIdx D) D ==∗
      bootClosed γb ∗ dsKBP c.γ (noRecord w') r D D := by
  iintro Hs Ha HK Ht #Hi
  imod kbStageB_open c γf γb r D hD 0 (by omega) $$ [Ha HK] with ⟨%γc, HK, Hr⟩
  · iframe Ha HK
  imod kbStageB_finalize c γc γb γpf r D D 0 (by omega) $$ Hs HK Ht with ⟨Hs, HK, -⟩
  imod kbStageB_narrow c γc γb r D D $$ Hs HK Hi Hi with ⟨Hs, HK, #Hc⟩
  ihave #Hw : □ (⌜¬ noRecord w'⌝ → bootClosed γb) $$ []
  · iintro !> -; iexact Hc
  icases kbStageB_crash c γf γc γb r D D w' $$ HK Hr Hw with ⟨HK, -⟩
  imodintro
  iframe Hc HK

/-- **Test 1b (the record needs stage 3)**: below the narrowing, the WAL's guard leaves no record (`bootBit_noRecord`
at stage 2: after `Finalize`, before `Start`). -/
example (γb : GName) (q : Qp) (w : Perennial.EtcdGrove.Robust.WalAbs) :
    monoNatAuthOwn (GF := GF) γb q 2 ∗ □ (⌜¬ noRecord w⌝ → bootClosed γb) ⊢ ⌜noRecord w⌝ := by
  iintro H
  ihave %h := bootBit_noRecord γb q 2 w $$ H
  ipureintro; exact h (by omega)

/-- **Test 3 (a second crash after the open, before `Finalize`)**: the open (at stage 0) at a pre-`Create` datum, then a
commit whose certificate the producer gives at the stage it reads (pre-`Create` below 2, obligation B-pre); the
`Finalize` token's holder, beside the representation's `preFinB` at 0, reads the payload's pair as pre-`Create` (the
other disjunct, `Finalize` ran, is refuted). -/
example (c : DataNU) (γf γb γpf : GName) (r : Option Nat) (D S : backend.Data) (hD : preCreateB D) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half 0 -∗ monoNatAuthOwn γb (1 : Qp).half 0 -∗ dsKBF c γf r D D -∗ token γpf -∗ kbStageIC c γb D S ==∗
      ∃ γc Dl Dn, kbStageB c γc γb r Dl Dn ∗ ⌜preCreateB Dl ∧ preCreateB Dn⌝ ∗ token γpf := by
  iintro Hs Ha HK Ht HP
  imod kbStageB_open c γf γb r D hD 0 (by omega) $$ [Ha HK] with ⟨%γc, HK, -⟩
  · iframe Ha HK
  imod kbStageB_step c γc γb r D D S $$ HK HP with HK
  ihave Hpf : preFinB γpf γb 0 $$ []
  · iunfold preFinB; iright; ipureintro; omega
  icases kbStageB_pre c γc γb r D S $$ HK with ⟨HK, (%hp | #Hl)⟩
  · imodintro; iexists γc, D, S; iframe HK Ht; ipureintro; exact hp
  · iexfalso
    icases monoNatLbOwn_valid γb _ 0 1 $$ Hs Hl with %h
    ipureintro; omega

/-- **Test (`Finalize` gives the token up)**: after the bump to 2, no holder of the `Finalize` token remains (the
representation's `preFinB` at 2 holds it), so arm `U`'s crash (which takes it) cannot run after `Finalize`. -/
example (γb γpf : GName) : token (GF := GF) γpf ∗ preFinB γpf γb 2 ⊢ False := by
  iintro ⟨Ht, Hp⟩
  iunfold preFinB at Hp
  icases Hp with (⟨Ht', -⟩ | %h)
  · iapply token_exclusive $$ Ht Ht'
  · ipureintro; omega

/-- (D75; I-S, I-W, I-B) **A removal fact closes the boot window**: the live removal law `rmLiveB γf WLb k` (the store's
WAL bound `WLb (rmAt k)`, positive) beside a well-formed WAL `w` whose bounds `WLb` describe it (the `WLb` wand of the crash
lemmas) and the WAL's guard `□ (⌜¬ noRecord w⌝ → bootClosed γb)` gives `bootClosed γb`: a positive WAL bound needs a
synced record, so `w` has a record. One invariant, no per-arm removal row: the removal row is the same `rmLiveB` in
every arm, and in the resettable stages (below 3: the boot rest where `removeBackendDurably` may run, the opened and
finalized boot backend) it is refutable (`rmLiveB_false_open`), which is what "`Rm = False` on the resettable arms"
asks for. -/
theorem rmLiveB_bootClosed (γf γb : GName) (WLb : Nat → IProp GF) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (hwf : ∀ md H m, walOf w = .made md H m → m ≤ H.length) (k : w64) :
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (⌜¬ noRecord w⌝ → bootClosed γb) -∗ rmLiveB γf WLb k -∗ bootClosed γb := by
  iintro #Hw #Hg Hl
  iunfold rmLiveB at Hl
  icases Hl with ⟨#Hk, -⟩
  ihave %hw := Hw $$ Hk
  have hr : ¬ noRecord w := by
    obtain ⟨md, H, m, he, h1⟩ := hw.2 (rmAt_pos k)
    have h2 := hwf md H m he
    intro hn
    unfold noRecord at hn
    rw [he] at hn
    simp [Skel.Model.hist] at hn
    subst hn
    simp at h2
    omega
  iapply Hg $$ %hr

/-- (D75) **No removal fact below the closed stage**: at a stage `n < 3` (any share of `γb`'s authority), the live
removal law is refuted (`rmLiveB_bootClosed`). -/
theorem rmLiveB_false_open (γf γb : GName) (WLb : Nat → IProp GF) (w : Perennial.EtcdGrove.Robust.WalAbs)
    (hwf : ∀ md H m, walOf w = .made md H m → m ≤ H.length) (k : w64) (q : Qp) (n : Nat) (hn : n < 3) :
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (⌜¬ noRecord w⌝ → bootClosed γb) -∗ monoNatAuthOwn γb q n -∗ rmLiveB γf WLb k -∗ False := by
  iintro #Hw #Hg Ha Hl
  ihave #Hc := rmLiveB_bootClosed γf γb WLb w hwf k $$ Hw Hg Hl
  iunfold bootClosed at Hc
  ihave %h := monoNatLbOwn_valid γb q n 3 $$ Ha Hc
  ipureintro; omega

end stage

end Skel
end etcd_dist
end EtcdGrove
end Perennial
