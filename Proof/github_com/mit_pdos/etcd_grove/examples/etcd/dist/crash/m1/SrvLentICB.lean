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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SnapOwnSynced
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep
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
  iprop(⌜preCreateB S⌝ ∨ monoNatLbOwn γb 1)

instance writeGate_persistent (γb : GName) (S : Data) : Persistent (writeGate (GF := GF) γb S) := by
  unfold writeGate; infer_instance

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

instance kbFloorB_timeless (KB : Data → Data → IProp GF) (γq : GName) (Dl Dn : Data) [Timeless (KB Dl Dn)] :
    Timeless (kbFloorB (GF := GF) KB γq Dl Dn) := by
  unfold kbFloorB; infer_instance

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
        dbCertP c.γ (n < 3) none S ∗ ⌜n = 0 → preCreateB S⌝)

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

end law

end Skel
end etcd_dist
end EtcdGrove
end Perennial
