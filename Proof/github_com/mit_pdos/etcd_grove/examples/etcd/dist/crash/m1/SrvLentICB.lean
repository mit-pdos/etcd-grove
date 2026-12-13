/- Lean-first (no Rocq counterpart).

**The server's commit-certificate law over the born store** (I-L, I-B, I-F; Data/K1 lead 12, 2026-12-12; ledger
"`srvLentIC.law` over the born store"). `srvLentIC.law` (member-start's `ApplyAllSnapCrashDefs.lean`) restated at the
backend's hook certificate (backend-il lead 9: `kbIcLaw … Hk`, the server's `srvHk`) and over the v6 data store's
names (the payload `kbStageB`, the access law `kbStageIC`, `DataNU`), not the `robust/` overlay's `SrvData`/`DataCl`.

* `kbFloorB`/`icFloorB`: a payload and certificate extended by one lock generation's floor `γq` (the stored index's
  lower bound, `srvLockQ γq`'s; backend-il ledger f5c2ad7d540 finding 3: one floor per lock generation, so the opener
  of each backend instantiates the payload at its own `γq`; the born store's `kbStageB` is generation-free).
  `kbFloorB_stepI`/`kbFloorB_syncI`: the backend's step and sync laws carry over.
* `srvLentICB.law`: the one-update commit law (`kbCmtLaw`, backend-il lead 12) at every apply names, phys names,
  backend names, write name, floor and `ciKeys` parameters, at the hook certificate `stageHk γb γr k0 (uint.nat π.m0.1) P`.
* `srvLentICB.stage`: what is left once the floor gives the order: the live observation `kbStageB_step_obs` consumes
  (the database certificate and the pre-Create row at the current stage share), from the batch lock's inputs and the
  hook's certificate, inside the commit's update. `srvLentICB_of_stage`: `stage → law`.

* `srvLentICB.saved`: the saved-row producer (Data/K1 lead 15): the observation with the hook's rows at the stage
  (`hkSaved`, hook-cert-codex1's `SrvHkSaved`). `srvLentICB_stage_of_saved`: `saved → stage` at the born store's
  cluster names (`hkSaved_project`). So `saved → stage → law`.

* `obsInX_ciPair` (backend-il lead 14): the stored pair's row of `hkSavedRows` (`metaIdx S = 0 ∨ srvCIPair …`), from
  `metaTMR` in the batch lock's inputs.

The chain takes the server's log invariant and parameters whose rest buckets are visible (backend-il lead 14).
`obsInX_saved` proves the stage split for the actual batch and keeps the resources needed
by the key computation. The caller still has to maintain writeGate on the full batch,
provide membership and term evidence, and supply the strict key computation.
A hook over the rest filter alone cannot establish writeGate (hk_filter_gap).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataHookStage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.KBStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvHk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvHkSaved
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLockQ

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-F, I-B. Fixed writer row for the batch's full contents. The floor here
is a boot stage of the born store, independent of the index floor π.q. -/
def writeGate (γb : GName) (S : Data) : IProp GF :=
  iprop(⌜preCreateB S⌝ ∨ monoNatLbOwn γb 2)

instance writeGate_persistent (γb : GName) (S : Data) : Persistent (writeGate (GF := GF) γb S) := by
  unfold writeGate; infer_instance

/-- I-F. Seed the lock at the actual committed data using the existing data owner. -/
theorem writeGate_open (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : Data) :
    kbStageB (GF := GF) c γf γb r Dl Dn ⊢ kbStageB c γf γb r Dl Dn ∗ writeGate γb Dn := by
  iintro HK
  icases kbStageB_pre c γf γb r Dl Dn $$ HK with ⟨HK, Hg⟩
  iframe HK
  iunfold writeGate
  icases Hg with (%h | Hl)
  · ileft; ipureintro; exact h.2
  · iright; iexact Hl

/-- I-F. The only bucket creation before Finalize is idempotent creation of Meta. -/
theorem writeGate_createMeta (γb : GName) (st : BSess) :
    writeGate (GF := GF) γb st.S ⊢ writeGate γb (st.create mvcc.metaBI).S := by
  unfold writeGate
  iintro H
  icases H with (%h | Hl)
  · ileft; ipureintro
    have hp : bkPreImageU (st.create mvcc.metaBI).S := by
      unfold BSess.create
      simp only [mvcc.metaBI]
      rcases h.2 with he | he
      · rw [he]; exact Or.inr (by simp)
      · rw [he]; exact Or.inr (by simp)
    exact ⟨bkImage.bkPreImage_metaIdxOf hp, hp⟩
  · iright; iexact Hl

/-- I-F. Finalize leaves the bound in the born representation. A still
unfinalized owner is incompatible with this particular stage share. -/
theorem writeGate_finalized (γpf γb : GName) (n : Nat) (hn : 2 ≤ n) (S : Data) :
    preFinB (GF := GF) γpf γb n ⊢ preFinB γpf γb n ∗ writeGate γb S := by
  unfold preFinB writeGate
  iintro H
  icases H with (⟨Ht, #Hl⟩ | %h)
  · isplitl
    · ileft; iframe Ht Hl
    · iright; iexact Hl
  · exact False.elim (Nat.not_lt.mpr hn h)

/-- I-F. Every closed restart can write arbitrary data as far as the gate is concerned. -/
theorem writeGate_closed (γb : GName) (S : Data) :
    bootClosed (GF := GF) γb ⊢ writeGate γb S := by
  unfold bootClosed writeGate
  iintro Hl
  iright; iapply monoNatLbOwn_le 2 (by decide : 2 ≤ 3) $$ Hl

/-- I-F. Check the pre-Create row against the actual stage share, preserving it. -/
theorem writeGate_at (γb : GName) (n : Nat) (S : Data) :
    writeGate (GF := GF) γb S -∗ monoNatAuthOwn γb (1 : Qp).half n -∗
      monoNatAuthOwn γb (1 : Qp).half n ∗ ⌜n < 2 → preCreateB S⌝ := by
  unfold writeGate
  iintro Hg Ha
  icases Hg with (%h | Hl)
  · iframe Ha; ipureintro; exact fun _ => h
  · ihave %hv := monoNatLbOwn_valid γb _ n 2 $$ Ha Hl
    iframe Ha
    ipureintro; intro hn; exact False.elim (Nat.not_lt.mpr hv.2 hn)

/-- I-F, I-L. Hook post at the full data, including the writer row.
The filtered rest buckets alone cannot certify this (hk_filter_gap). -/
def stageHk (γb : GName) (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) : IProp GF :=
  iprop(srvHk γr k0 n0 P S ∗ writeGate γb S)

instance stageHk_persistent (γb : GName) (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) :
    Persistent (stageHk (GF := GF) γb γr k0 n0 P S) := by
  unfold stageHk; infer_instance


/-- (I-L) **A payload at one lock generation's floor `γq`**: `KB`, and the floor's lower bound at the stored index of
the committed data (`kbIcLaw_floor`'s `hKB`). -/
def kbFloorB (KB : Data → Data → IProp GF) (γq : GName) (Dl Dn : Data) : IProp GF :=
  iprop(KB Dl Dn ∗ monoNatLbOwn γq (uint.nat (metaIdx Dn)))

/-- (I-L) **A certificate at one lock generation's floor `γq`**: `IC`, and the floor's lower bound at the new data's
stored index. -/
def icFloorB (IC : Data → Data → IProp GF) (γq : GName) (Dn S : Data) : IProp GF :=
  iprop(IC Dn S ∗ monoNatLbOwn γq (uint.nat (metaIdx S)))

instance kbFloorB_timeless (KB : Data → Data → IProp GF) (γq : GName) (Dl Dn : Data) [Timeless (KB Dl Dn)] :
    Timeless (kbFloorB (GF := GF) KB γq Dl Dn) := by
  unfold kbFloorB; infer_instance

/-- The step law carries over to the floored pair. -/
theorem kbFloorB_stepI (KB IC : Data → Data → IProp GF) (γq : GName) :
    kbStepI (GF := GF) KB IC ⊢ kbStepI (kbFloorB KB γq) (icFloorB IC γq) := by
  iintro #Hs
  iunfold kbStepI
  iintro !> %Dl %Dn %S HK #HI
  iunfold kbFloorB at HK
  iunfold icFloorB at HI
  icases HK with ⟨HK, #Hl⟩
  icases HI with ⟨#Hic, #HlS⟩
  iunfold kbStepI at Hs
  imod Hs $$ %Dl %Dn %S HK Hic with HK
  imodintro
  iunfold kbFloorB
  iframe HK
  iexact HlS

/-- The sync law carries over to the floored pair. -/
theorem kbFloorB_syncI (KB : Data → Data → IProp GF) (Out : Data → IProp GF) (γq : GName) :
    kbSyncI (GF := GF) KB Out ⊢ kbSyncI (kbFloorB KB γq) Out := by
  iintro #Hs
  iunfold kbSyncI
  iintro !> %Dl %Dn HK
  iunfold kbFloorB at HK
  icases HK with ⟨HK, #Hl⟩
  iunfold kbSyncI at Hs
  imod Hs $$ %Dl %Dn HK with ⟨HK, #Ho⟩
  imodintro
  iunfold kbFloorB
  iframe HK Hl Ho

/-- (I-L, I-B, I-F; backend-il lead 12, ledger "CommitK in one update") **The server's commit law over the born store**
(see the module docstring): at every apply names `γ`, phys names `π`, backend names `γB`, write name `gx`, lock
generation floor `π.q` (the batch lock's fixed row `srvLockQ π.q`, backend-il lead 13) and backend parameters `P` with the consistent-index keys,
at parameters whose rest buckets are visible, given the server's log invariant (backend-il lead 14),
the one-update commit law (`kbCmtLaw`) at the born store's payload `kbStageB c γf γb r` floored at `π.q`, given the
hook's certificate `stageHk γb γr k0 (uint.nat π.m0.1) P`. Nothing about the new data outlives the commit's update (until
lead 12: `kbIcLaw` with the boxed access law `kbStageIC`, refuted by `kbStageIC_before_finalize`). -/
abbrev srvLentICB.law (c : DataNU) (γf γb : GName) (r : Option Nat) (γr : ReadNames) (k0 : Nat) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx : GName) (P : BParams), ciKeys P →
    (∀ b ∈ mvcc.restBuckets, P.RB b = true) →
    srvRaftLogInv (GF := GF) γr.raft ⊢ kbCmtLaw (GF := GF) γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True)))
        (kbFloorB (kbStageB c γf γb r) π.q) (stageHk γb γr k0 (uint.nat π.m0.1) P)

/-- (I-L, I-B, I-F) **The part of `srvLentICB.law` the floor does not give: the live observation** at the commit point.
The batch lock's inputs at the new data `S` and the hook's certificate of `S`, at the born store's current stage
share `n`, give the database certificate at `S` and the pre-Create row below stage 2 (`kbStageB_step_obs`'s
observation), the inputs and the share kept. Stage-specific: it is used inside the commit's update and nothing of it
is kept. Open: the saved-row producer (`hkSaved_project` from `hkSaved` at the save, hook-cert-codex1). -/
abbrev srvLentICB.stage (c : DataNU) (γr : ReadNames) (k0 : Nat) (γb : GName) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx : GName) (P : BParams), ciKeys P →
    (∀ b ∈ mvcc.restBuckets, P.RB b = true) →
    srvRaftLogInv (GF := GF) γr.raft ⊢ iprop(□ ∀ (S : Data) (X : VData) (n : Nat), □ stageHk γb γr k0 (uint.nat π.m0.1) P S -∗
      monoNatAuthOwn γb (1 : Qp).half n -∗
      obsInX (GF := GF) γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True))) S X -∗
      |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> monoNatAuthOwn γb (1 : Qp).half n ∗
        obsInX γB P (mvcc.api.mvccW gx)
          (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True))) S X ∗
        dbCertP c.γ (n < 3) none S ∗ ⌜n < 2 → preCreateB S⌝)

/-- (I-L, I-B, I-F; Data/K1 lead 15, ledger "`srvLentICB.stage` from the hook's saved rows") **The saved-row producer**:
the observation of `srvLentICB.stage` with the hook's rows at the commit's stage share `n` (`hkSaved`, hook-cert-codex1's
`SrvHkSaved`) in place of their projection to the database certificate. Like `stage` and `law`, at parameters whose rest buckets
are visible and given the server's log invariant (what `hkSaved_project` needs; backend-il lead 14, ledger
"`srvLentICB.saved` as stated has no producer": until then the producer was to output them). Stage-specific, used inside the commit's update; nothing of it
is kept. The live stage split is proved in `obsInX_saved`. The writer row belongs on the full batch. -/
abbrev srvLentICB.saved (c : DataNU) (γr : ReadNames) (k0 : Nat) (γb : GName) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx : GName) (P : BParams), ciKeys P →
    (∀ b ∈ mvcc.restBuckets, P.RB b = true) →
    srvRaftLogInv (GF := GF) γr.raft ⊢ iprop(□ ∀ (S : Data) (X : VData) (n : Nat), □ stageHk γb γr k0 (uint.nat π.m0.1) P S -∗
      monoNatAuthOwn γb (1 : Qp).half n -∗
      obsInX (GF := GF) γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True))) S X -∗
      |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> monoNatAuthOwn γb (1 : Qp).half n ∗
        obsInX γB P (mvcc.api.mvccW gx)
          (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True))) S X ∗
        hkSaved γr k0 (uint.nat π.m0.1) n P S)

/-- The stored index of data holding the meta keys `m` is `m.1` (`metaTermOf_of_metaIs`'s twin). -/
theorem metaIdx_of_metaIs {S : Data} {m : MetaCI} (h : metaIs S m) : metaIdx S = m.1 := by
  unfold metaIdx
  rw [h.1]
  unfold encMeta
  by_cases h0 : m.1 = W64 0
  · rw [ite_eq_left h0, h0]
  · rw [ite_eq_right h0]
    simp only
    rw [List.take_of_length_le (Nat.le_of_eq (u64Be_length _)), beToU64_u64Be]

/-- (I-L; backend-il lead 14, item 2: the stored pair's row of `hkSavedRows`, owner `metaTMR`) **The batch lock's inputs
certify the stored pair of the data at the commit**: `obsInX`'s half of the hook's own keys at `S` agrees with
`metaTMR`'s (in `Pk`), whose stored pair `m` is `S`'s (`metaIs`), and `metaTMR`'s row `m.1 = 0 ∨ □ srvCIPair cl m.1 m.2`
is then the row at `S`'s stored index and term. The inputs are given back. -/
theorem obsInX_ciPair (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P)
    (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    obsInX (GF := GF) γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ⊢
      obsInX γB P W (batchLockInv (γ.withPh π) (metaTMR cl π γB P Ir Q)) S X ∗
        (⌜metaIdx S = W64 0⌝ ∨ □ srvCIPair cl (metaIdx S) (metaTermOf S)) := by
  iintro Ho
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨⟨%S', Hh', %Hm, Hck, #Hrk⟩, HIr, HQ⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hm : metaIs S mm := metaIs_of_hkData hP heq.symm Hm
  have hi : metaIdx S = mm.1 := metaIdx_of_metaIs hm
  have ht : metaTermOf S = mm.2 := metaTermOf_of_metaIs hm
  iunfold metaRkOk at Hrk
  icases Hrk with ⟨#Hc, #Hrt⟩
  isplitl
  · iunfold obsInX
    iframe HW Hv Hd Hr Hf
    isplitr [Hh]
    · iunfold batchLockInv
      iexists mm
      iframe Hmt Htk Hreg Hterm
      rw [metaTMR_unfold]
      iframe HIr HQ
      iexists S'
      iunfold hkOwn
      iframe Hh' Hck
      isplitr
      · ipureintro; exact Hm
      iunfold metaRkOk
      iframe Hc Hrt
    · iunfold hkOwn; iexact Hh
  rw [hi, ht]
  iexact Hc

/-- I-L, I-F. Assemble the saved rows in the update that owns the actual
stage share. Only request the key computation if the boot exception is
unavailable. In particular at stage 3 the key computation receives
bootClosed even if the datum still satisfies bootWin. The observation,
the caller's resources and the stage share all come back. -/
theorem obsInX_saved (γr : ReadNames) (k0 : Nat) (γb : GName) (n : Nat)
    (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (m : Membership) (R : IProp GF) (E : CoPset) :
    let O := obsInX (GF := GF) γB P W
      (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π γB P Ir Q)) S X
    stageHk γb γr k0 (uint.nat π.m0.1) P S -∗
    monoNatAuthOwn γb (1 : Qp).half n -∗ O -∗ R -∗
    confAt γr.raft.raft.cl (uint.nat (metaIdx S)) m -∗
    confRowW γr.raft.raft.cl (metaIdx S) S m -∗ dsRt γr.raft.raft.cl none S -∗
    ((bootClosed γb ∨ ⌜¬ bootWin S⌝) -∗ O -∗ R ={E}=∗ O ∗ R ∗ hkSavedRows γr k0 S)
      ={E}=∗ monoNatAuthOwn γb (1 : Qp).half n ∗ O ∗ R ∗
        hkSaved γr k0 (uint.nat π.m0.1) n P S := by
  classical
  dsimp only
  unfold stageHk
  iintro ⟨#Hk, Hg⟩ Ha Ho HR Hm Hrow Hrt Hkey
  icases writeGate_at γb n S $$ Hg Ha with ⟨Ha, %hpre⟩
  by_cases he : n < 3 ∧ bootWin S
  · imodintro
    iframe Ha Ho HR
    iunfold hkSaved
    iframe Hk Hrt
    isplitr
    · iright; ipureintro; exact he
    isplitl
    · iexists m; iframe Hm Hrow
    ipureintro; exact hpre
  ihave #Hl := monoNatLbOwn_get γb _ n $$ Ha
  ihave Hneed : iprop(bootClosed γb ∨ ⌜¬ bootWin S⌝) $$ []
  · by_cases h : n < 3
    · iright; ipureintro; exact fun hb => he ⟨h, hb⟩
    ileft; iunfold bootClosed
    iapply monoNatLbOwn_le 3 (by omega : 3 ≤ n) $$ Hl
  imod Hkey $$ Hneed Ho HR with ⟨Ho, HR, Hs⟩
  imodintro
  iframe Ha Ho HR
  iunfold hkSaved
  iframe Hk Hrt
  isplitl [Hs]
  · ileft; iexact Hs
  isplitl
  · iexists m; iframe Hm Hrow
  ipureintro; exact hpre

/-- **The data half of `srvLentICB.stage`** (codex-1's `HookJoin.kbStageB_hook`, at the observation): at the born
store's cluster names (`γr.raft` the boot-free names of `c.γ`, its KV names pinned), the saved-row producer gives the
live observation, through the hook's fixed-stage projection `hkSaved_project`. -/
theorem srvLentICB_stage_of_saved (c : DataNU) (γr : ReadNames) (k0 : Nat) (γb : GName)
    (hbase : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (h : srvLentICB.saved (GF := GF) c γr k0 γb) : srvLentICB.stage (GF := GF) c γr k0 γb := by
  intro γ π γB gx P hP hp
  have hs := h γ π γB gx P hP hp
  iintro #HL
  ihave #Hs := hs $$ HL
  iintro !> %S %X %n #Hk Ha Ho
  imod Hs $$ %S %X %n Hk Ha Ho with ⟨Ha, Ho, Hsv⟩
  icases hkSaved_project c.γ γr k0 _ n P S hp hbase hpin $$ [$HL $Hsv] with ⟨Hi, Hc, Ht, %Hp⟩
  imodintro
  iframe Ha Ho
  iunfold dbCertP
  iframe Hi Hc Ht
  ipureintro
  exact Hp

open Classical in
/-- **The floor half**: `srvLentICB.stage` gives the law. The floor (`kbIcLaw_floor`) gives the order
`metaIdx Dn ≤ metaIdx S` and the new lower bound; the observation steps the payload in the same update
(`kbStageB_step_obs`). -/
theorem srvLentICB_of_stage (c : DataNU) (γf γb : GName) (r : Option Nat) (γr : ReadNames) (k0 : Nat)
    (h : srvLentICB.stage (GF := GF) c γr k0 γb) : srvLentICB.law (GF := GF) c γf γb r γr k0 := by
  intro γ π γB gx P hP hp
  have hm : ∀ D, bkImage.metaIdxOf D = metaIdx D := fun _ => rfl
  have hfl := crashK.kbIcLaw_floor (GF := GF) c.cl (γ.withPh π) π γB P hP (mvcc.api.mvccW gx) iprop(True)
    (fun _ => iprop(True)) (kbFloorB (kbStageB c γf γb r) π.q)
    (fun Dl Dn => by
      simp only [hm]
      unfold kbFloorB
      iintro ⟨HK, #Hl⟩
      iframe HK Hl)
    (Hk := stageHk γb γr k0 (uint.nat π.m0.1) P)
  simp only [hm] at hfl
  have hst := h γ π γB gx P hP hp
  iintro #HL
  ihave #Hf := hfl
  ihave #Hs := hst $$ HL
  iunfold kbIcLaw at Hf
  iunfold kbCmtLaw
  iintro !> %Dl %Dn %S %X HK Ho #Hk
  imod Hf $$ %Dl %Dn %S %X HK Ho Hk with ⟨HK, Ho, ⟨%hle, #HlS⟩⟩
  iunfold kbFloorB at HK
  icases HK with ⟨HK, -⟩
  imod kbStageB_step_obs c γf γb r Dl Dn S _ _ hle $$ HK Ho [] with ⟨HK, Ho⟩
  · iintro %n Ha Ho
    iapply Hs $$ %S %X %n Hk Ha Ho
  imodintro
  iunfold kbFloorB
  iframe HK Ho HlS

end law

end Skel
end etcd_dist
end EtcdGrove
end Perennial
