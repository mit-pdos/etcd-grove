/-
(applyOn scratch, D5, 2026-12-11; not for landing) **The boot certificate from the pending apply phase.** At a first
start the in-memory consistent index is 0 until the first apply (`cindex.NewConsistentIndex(nil)`, `bootstrap.go:323`;
set only by apply, `server.go:1990,2056,2495`), and the hooks store nothing at index 0 (`schema/cindex.go:101-105`), so
every commit of the boot backend stores index 0. In the proof: the batch lock's resource keeps `aoOk γA mm.1` (a non-zero
stored index only once the apply phase is on, `batchLockInv`), and the pending phase `applyPend γA`, held in the lock's
row `Ir`, refutes the on phase.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section kb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (applyOn scratch) **The boot certificate law**: with the pending apply phase `applyPend γA` in the batch lock's
row, every committed `S` the inputs name stores index 0 (the hook keys of `obsInX` and of `metaTMR` agree, so `S`'s
index is the stored `mm.1`, which `aoOk γA mm.1` with `applyPend γA` makes 0). No invariant is opened; the inputs come
back unchanged. Generic in the payload `KB`, the row `Ir`, the physical names `π`. -/
theorem kbIcLaw_applyPend (cl : Cluster) (γA : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (W Ir : IProp GF) (KB : Data → Data → IProp GF) :
    ⊢ kbIcLaw γB P W (batchLockInv γA (metaTMR cl π γB P iprop(Ir ∗ applyPend γA))) KB
        (fun _ S => iprop(⌜metaIdxOf S = W64 0⌝)) := by
  have hx : ∀ (S : Data) (X : VData),
      obsInX (GF := GF) γB P W (batchLockInv γA (metaTMR cl π γB P iprop(Ir ∗ applyPend γA))) S X ⊢
      ⌜metaIdxOf S = W64 0⌝ ∗
        obsInX γB P W (batchLockInv γA (metaTMR cl π γB P iprop(Ir ∗ applyPend γA))) S X := by
    intro S X
    apply persistent_entails_right
    iintro Ho
    iunfold obsInX at Ho
    icases Ho with ⟨-, HPk, -, -, Hh, -, -⟩
    iunfold batchLockInv at HPk
    icases HPk with ⟨%mm, -, HTM, -, -, -, #Hao⟩
    iunfold metaTMR at HTM
    icases HTM with ⟨⟨%S', Hk, %HmS, -⟩, ⟨-, Hpend⟩, -⟩
    iunfold hkOwn at Hh Hk
    icombine Hh Hk gives %Hd
    obtain ⟨-, Hd⟩ := Hd
    have hS : metaIs S mm := metaIs_of_hkData hP Hd.symm HmS
    rw [metaIdxOf_encMeta hS.1]
    iapply aoOk_pend γA mm.1 $$ [$Hao $Hpend]
  unfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  ihave ⟨%Hic, Ho⟩ := hx S X $$ Ho
  imodintro
  iframe HK Ho
  iintro !>
  ipureintro; exact Hic

end kb

end crashK
end EtcdGrove
end Perennial
