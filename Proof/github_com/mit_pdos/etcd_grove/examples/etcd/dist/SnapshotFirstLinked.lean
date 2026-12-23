/- Observe the backend kept by a single-voter restart. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSelRt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVseSelGH
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode Fs backend storage mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist.Skel

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The first open on a positive one-voter restart. The old caller
receives its guard back beside the observation for this backend. -/
theorem firstOpen_snapshot
    (lim : w64) (D : Data) (m0 : MetaCI) (hi : 1 ≤ uint.nat m0.1)
    (id : w64) (γr : ReadNames) (k0 : Nat)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (G : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (TM : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (c : DataNU) (γc γb ρ : GName) (r : Option Nat) (q : Qp) (gic gout γt : GName)
    (Ex : ApplyNames → ApplyPhys → GName → BNames → IProp GF) :
    bootstrapBackend.firstOpen (bootP lim) D m0 G TM TMh Ir Q
      (fun γA => srvPrI γr k0 γA.ph.ls)
      (fun γA π => restartPendingMd c γc γb ρ r γA π q gic gout γt)
      (fun γA π gx γ => iprop(Ex γA π gx γ ∗ srvRaftLogInv γr.raft))
      (fun γA π gx γ => iprop(Ex γA π gx γ ∗
        snapshotAtOpen {bootKB γ null gx lim with cm := true}
          (batchLockInv (γA.withPh (futPhys π γ)) (TM (futPhys π γ) γ (bootP lim) (Ir γ) (Q γ)))
          (srvPrI γr k0 π.ls))) := by
  intro γA π gx Hk _ read pack
  let Seed := fun γ => iprop(Ex γA π gx γ ∗ srvRaftLogInv γr.raft ∗ monoNatLbOwn π.ls 1 ∗ ⌜snapshotMembers D⌝)
  refine ⟨Seed, ?_, ?_⟩
  · intro γ
    iintro ⟨#Hn, ⟨Hex, #Hlog⟩, Hpr⟩
    ihave #Hlb := monoNatLbOwn_le 1 hi $$ Hn
    imod snapshotMembers_reader (bootKB γ null gx lim) D id γr k0 π.ls hc hv ⊤ (by simp)
      $$ [Hpr] with ⟨Hpr, %hs⟩
    · iframe Hlog Hlb
      iExactEq Hpr; rfl
    imodintro
    isplitl [Hpr]
    · iExactEq Hpr; rfl
    unfold Seed
    iframe Hex Hlog Hlb
    ipureintro; exact hs
  intro i0 γ path hn
  let Pk := batchLockInv (γA.withPh (futPhys π γ)) (TM (futPhys π γ) γ (bootP lim) (Ir γ) (Q γ))
  let Pkh := batchLockInv (γA.withPh (futPhys π γ))
    (TMh (γA.withPh (futPhys π γ)) (futPhys π γ) γ (bootP lim) (Ir γ) (Q γ))
  have pass := withMembers_handoff (GF := GF) mvccApi_mvccImage_commit_law_holds
    {bootKB γ null gx lim with cm := true} id γr k0 π.ls hc hv path hn Pk Pkh
    (pack (Ex γA π gx) γ) (Hk γ) D i0 (restartPendingKB c γc γb ρ r γA π q)
    (kbStageIC c γb) (pendingOut ρ γc) gic gout γt (gqOf γt) (fun _ _ => inferInstance)
  iintro ⟨HK, Hic⟩
  unfold pack snapOpenKR_TMGH Seed at *
  icases HK with ⟨HK, Hm, Hex, Hmore⟩
  ihave Hpass := pass $$ [HK Hm Hex Hmore Hic]
  · isplitl [HK Hm Hex Hmore]
    · iframe HK Hm Hex Hmore
    iExactEq Hic; rfl
  isimp only [commitHandoff] at Hpass
  icases Hpass with ⟨%Last, %ht, HL, #Hlaw, Hfinish⟩
  simp only [restartPendingMd, BModeF.at, commitHandoff]
  iexists Last
  isplitr
  · ipureintro; exact ht
  isplitl [HL]
  · iexact HL
  isplitr
  · iExactEq Hlaw; rfl
  iintro Hname
  ihave Hout := Hfinish $$ [Hname]
  · iExactEq Hname; rfl
  icases Hout with ⟨⟨HK, Hm, Hex⟩, Hobs⟩
  iframe HK Hm Hex
  iExactEq Hobs; rfl

end Perennial.EtcdGrove
