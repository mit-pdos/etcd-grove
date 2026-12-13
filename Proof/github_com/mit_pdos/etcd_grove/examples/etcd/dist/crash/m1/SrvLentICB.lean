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
  backend names, write name, floor and `ciKeys` parameters, at the hook certificate `srvHk γr k0 (uint.nat π.m0.1) P`.
* `srvLentICB.stage`: what is left once the floor gives the order: the live observation `kbStageB_step_obs` consumes
  (the database certificate and the pre-Create row at the current stage share), from the batch lock's inputs and the
  hook's certificate, inside the commit's update. `srvLentICB_of_stage`: `stage → law`.

* `srvLentICB.saved`: the saved-row producer (Data/K1 lead 15): the observation with the hook's rows at the stage
  (`hkSaved`, hook-cert-codex1's `SrvHkSaved`). `srvLentICB_stage_of_saved`: `saved → stage` at the born store's
  cluster names (`hkSaved_project`). So `saved → stage → law`.

Not proved: `srvLentICB.saved` (the backend's: the key bucket's MVCC row at the saved prefix, the membership row and
`dsRt` at `S`, the stage-below-3/2 evidence).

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
generation floor `γq` (the server's lock at `srvLockQ γq`) and backend parameters `P` with the consistent-index keys,
the one-update commit law (`kbCmtLaw`) at the born store's payload `kbStageB c γf γb r` floored at `γq`, given the
hook's certificate `srvHk γr k0 (uint.nat π.m0.1) P`. Nothing about the new data outlives the commit's update (until
lead 12: `kbIcLaw` with the boxed access law `kbStageIC`, refuted by `kbStageIC_before_finalize`). -/
abbrev srvLentICB.law (c : DataNU) (γf γb : GName) (r : Option Nat) (γr : ReadNames) (k0 : Nat) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx γq : GName) (P : BParams), ciKeys P →
    ⊢ kbCmtLaw (GF := GF) γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq)))
        (kbFloorB (kbStageB c γf γb r) γq) (srvHk γr k0 (uint.nat π.m0.1) P)

/-- (I-L, I-B, I-F) **The part of `srvLentICB.law` the floor does not give: the live observation** at the commit point.
The batch lock's inputs at the new data `S` and the hook's certificate of `S`, at the born store's current stage
share `n`, give the database certificate at `S` and the pre-Create row below stage 2 (`kbStageB_step_obs`'s
observation), the inputs and the share kept. Stage-specific: it is used inside the commit's update and nothing of it
is kept. Open: the saved-row producer (`hkSaved_project` from `hkSaved` at the save, hook-cert-codex1). -/
abbrev srvLentICB.stage (c : DataNU) (γr : ReadNames) (k0 : Nat) (γb : GName) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx γq : GName) (P : BParams), ciKeys P →
    ⊢ iprop(□ ∀ (S : Data) (X : VData) (n : Nat), □ srvHk γr k0 (uint.nat π.m0.1) P S -∗
      monoNatAuthOwn γb (1 : Qp).half n -∗
      obsInX (GF := GF) γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq))) S X -∗
      |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> monoNatAuthOwn γb (1 : Qp).half n ∗
        obsInX γB P (mvcc.api.mvccW gx)
          (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq))) S X ∗
        dbCertP c.γ (n < 3) none S ∗ ⌜n < 2 → preCreateB S⌝)

/-- (I-L, I-B, I-F; Data/K1 lead 15, ledger "`srvLentICB.stage` from the hook's saved rows") **The saved-row producer**:
the observation of `srvLentICB.stage` with the hook's rows at the commit's stage share `n` (`hkSaved`, hook-cert-codex1's
`SrvHkSaved`) in place of their projection to the database certificate, beside the server's log invariant and the rest
buckets of the parameters (what `hkSaved_project` needs). Stage-specific, used inside the commit's update; nothing of it
is kept. Open: the backend's (backend-il item 2: the key bucket's MVCC row at the saved prefix, the membership row and
`dsRt` at `S`, and the evidence below stage 3/2 that a commit is in the boot window / pre-`Create`). -/
abbrev srvLentICB.saved (c : DataNU) (γr : ReadNames) (k0 : Nat) (γb : GName) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx γq : GName) (P : BParams), ciKeys P →
    ⊢ iprop(□ ∀ (S : Data) (X : VData) (n : Nat), □ srvHk γr k0 (uint.nat π.m0.1) P S -∗
      monoNatAuthOwn γb (1 : Qp).half n -∗
      obsInX (GF := GF) γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq))) S X -∗
      |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> monoNatAuthOwn γb (1 : Qp).half n ∗
        obsInX γB P (mvcc.api.mvccW gx)
          (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq))) S X ∗
        hkSaved γr k0 (uint.nat π.m0.1) n P S ∗ □ srvRaftLogInv γr.raft ∗
        ⌜∀ b ∈ mvcc.restBuckets, P.RB b = true⌝)

/-- **The data half of `srvLentICB.stage`** (codex-1's `HookJoin.kbStageB_hook`, at the observation): at the born
store's cluster names (`γr.raft` the boot-free names of `c.γ`, its KV names pinned), the saved-row producer gives the
live observation, through the hook's fixed-stage projection `hkSaved_project`. -/
theorem srvLentICB_stage_of_saved (c : DataNU) (γr : ReadNames) (k0 : Nat) (γb : GName)
    (hbase : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (h : srvLentICB.saved (GF := GF) c γr k0 γb) : srvLentICB.stage (GF := GF) c γr k0 γb := by
  intro γ π γB gx γq P hP
  have hs := h γ π γB gx γq P hP
  iintro
  ihave #Hs := hs
  iintro !> %S %X %n #Hk Ha Ho
  imod Hs $$ %S %X %n Hk Ha Ho with ⟨Ha, Ho, Hsv, #HL, %hp⟩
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
  intro γ π γB gx γq P hP
  have hm : ∀ D, bkImage.metaIdxOf D = metaIdx D := fun _ => rfl
  have hfl := crashK.kbIcLaw_floor (GF := GF) c.cl (γ.withPh π) π γB P hP (mvcc.api.mvccW gx) iprop(True) γq
    (kbFloorB (kbStageB c γf γb r) γq)
    (fun Dl Dn => by
      simp only [hm]
      unfold kbFloorB
      iintro ⟨HK, #Hl⟩
      iframe HK Hl)
    (Hk := srvHk γr k0 (uint.nat π.m0.1) P)
  simp only [hm] at hfl
  have hst := h γ π γB gx γq P hP
  unfold srvLockQ at hst ⊢
  iintro
  ihave #Hf := hfl
  ihave #Hs := hst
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
