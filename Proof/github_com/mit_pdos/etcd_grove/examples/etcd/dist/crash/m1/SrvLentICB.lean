/- Lean-first (no Rocq counterpart).

**The server's commit-certificate law over the born store** (I-L, I-B, I-F; Data/K1 lead 12, 2026-12-12; ledger
"`srvLentIC.law` over the born store"). `srvLentIC.law` (member-start's `ApplyAllSnapCrashDefs.lean`) restated at the
backend's hook certificate (backend-il lead 9: `kbIcLaw … Hk`, the server's `srvHk`) and over the v6 data store's
names (the payload `kbStageB`, the access law `kbStageIC`, `DataNU`), not the `robust/` overlay's `SrvData`/`DataCl`.

* `kbFloorB`/`icFloorB`: a payload and certificate extended by one lock generation's floor `γq` (the stored index's
  lower bound, `srvLockQ γq`'s; backend-il ledger f5c2ad7d540 finding 3: one floor per lock generation, so the opener
  of each backend instantiates the payload at its own `γq`; the born store's `kbStageB` is generation-free).
  `kbFloorB_stepI`/`kbFloorB_syncI`: the backend's step and sync laws carry over.
* `srvLentICB.law`: the law at every apply names, phys names, backend names, write name, floor and `ciKeys`
  parameters, at the hook certificate `srvHk γr k0 (uint.nat π.m0.1) P`.
* `srvLentICB.stage`: what is left once the floor gives the order (`metaIdx Dn ≤ metaIdx S`): the producer of
  `kbStageIC` from the hook's certificate. `srvLentICB_of_stage`: `stage → law` (the floor half by `kbIcLaw_floor`).

Not proved: `srvLentICB.stage`. `srvHk` (`ilCert`) certifies the rest buckets only (`restImg`), so the strict row's
`srvImageOn` (the key bucket's mvcc image, `claimNum`, `srvCIPair`), `confRowW` and `dsRt` need more of the hook, and
B-pre (`preCreateB S` below stage 2) needs the boot disjunct to pin the data, not only its rest view.

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.KBStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvHk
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

/-- (I-L, I-B, I-F) **The server's commit-certificate law over the born store** (see the module docstring): at every
apply names `γ`, phys names `π`, backend names `γB`, write name `gx`, lock generation floor `γq` (the server's lock at
`srvLockQ γq`; `γq := π.q` once `ApplyPhys.q` lands, which this law covers) and backend parameters `P` with the
consistent-index keys, the certificate law at the born store's payload `kbStageB c γf γb r` and access law
`kbStageIC c γb`, both at the floor `γq`, given the hook's certificate `srvHk γr k0 (uint.nat π.m0.1) P`. -/
abbrev srvLentICB.law (c : DataNU) (γf γb : GName) (r : Option Nat) (γr : ReadNames) (k0 : Nat) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx γq : GName) (P : BParams), ciKeys P →
    ⊢ kbIcLaw (GF := GF) γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq)))
        (kbFloorB (kbStageB c γf γb r) γq) (icFloorB (kbStageIC c γb) γq) (srvHk γr k0 (uint.nat π.m0.1) P)

/-- (I-L, I-B, I-F) **The part of `srvLentICB.law` the floor does not give**: at the commit point, the born store's
payload, the batch lock's inputs at `S`, the hook's certificate of `S` and the order `metaIdx Dn ≤ metaIdx S` give
`kbStageIC c γb Dn S`, the inputs kept. Open (module docstring). -/
abbrev srvLentICB.stage (c : DataNU) (γf γb : GName) (r : Option Nat) (γr : ReadNames) (k0 : Nat) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx γq : GName) (P : BParams), ciKeys P →
    ⊢ iprop(□ ∀ (Dl Dn S : Data) (X : VData), kbStageB (GF := GF) c γf γb r Dl Dn -∗
      obsInX γB P (mvcc.api.mvccW gx)
        (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq))) S X -∗
      □ srvHk γr k0 (uint.nat π.m0.1) P S -∗ ⌜uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ -∗
      |={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=> kbStageB c γf γb r Dl Dn ∗
        obsInX γB P (mvcc.api.mvccW gx)
          (batchLockInv (γ.withPh π) (metaTMR c.cl π γB P iprop(True) (srvLockQ γq))) S X ∗
        □ kbStageIC c γb Dn S)

/-- **The floor half**: `srvLentICB.stage` gives the law (`kbIcLaw_floor` at the floored payload gives the order and
the new lower bound). -/
theorem srvLentICB_of_stage (c : DataNU) (γf γb : GName) (r : Option Nat) (γr : ReadNames) (k0 : Nat)
    (h : srvLentICB.stage (GF := GF) c γf γb r γr k0) : srvLentICB.law (GF := GF) c γf γb r γr k0 := by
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
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho #Hk
  imod Hf $$ %Dl %Dn %S %X HK Ho Hk with ⟨HK, Ho, ⟨%hle, #HlS⟩⟩
  iunfold kbFloorB at HK
  icases HK with ⟨HK, #Hl⟩
  imod Hs $$ %Dl %Dn %S %X HK Ho Hk %hle with ⟨HK, Ho, #Hic⟩
  imodintro
  iunfold kbFloorB
  iunfold icFloorB
  iframe HK Hl Ho
  iintro !>
  iframe Hic HlS

end law

end Skel
end etcd_dist
end EtcdGrove
end Perennial
