/- Lean-first (no Rocq counterpart).

**The restart walk's seams** (theorem A M2, restart walk G3, zeldovich-proving-3, 2026-12-12; I-W, I-B, I-S, I-R,
I-CU): `KSwalk`, the `RestartSeams` (`NewServerRestartCoreDefs.lean`) the restart walk (`bootstrap.wp_restartWalk`,
`BootRestartWalk.lean`) realizes at a member: the walk's pre beyond `bootContractRC`'s (`Pb`: the code's WAL and data
handles, the snapshot location, the memory storage cells and the server's log
invariant), its post beyond it (`Qb`: the hand-off form of the open WAL, the data store's restart rows, the storage
cells, the snapshot directory's invariant), the data store's start mode (`DM`'s families: `RD`, `Tk`, `Mem`, `Rm`)
and raft's restart input and output (`Pr`, `Qo`, `Qs`), which raftcrash's `codeR_restart.law` gives and are
parameters here. Independent of the rest model's start `k0` (ledger `c365634be0`). Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.BootRestartWalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartBuilt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section snapdir
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The member's snapshot directory at its images** (I-S): the snapshot directory of the data directory `dd` at the
member's snapshot location `γ.snapLoc id`, the member's images (`srvImageM γ`) and the start mode's removal facts
`Rm`; before the restart's first open, its crash-image prefix (`snapDirPre`: a crash restart, `snapDir_crash.law`;
link-holes 2026-12-12, ledger "bsnapR: …": until then also the open handle `snapDirInvH`, a graceful restart's, whose
route needs the `?` law `bootstrapSnapDirCleanOpen.spec`), after it its invariant (`snapDirInvH`). -/
def ksSnapDir (dd : GoString) (γ : SrvRaft) (id : w64) (Rm : w64 → IProp GF) (pre : Bool) : IProp GF :=
  iprop(∃ γs : GName, ⌜γ.snapLoc id = some γs⌝ ∗
    if pre then snapDirPre (config.snapDirOf dd) γs (srvImageM γ) Rm iprop(emp)
    else snapDirInvH (config.snapDirOf dd) γs (srvImageM γ) Rm)

end snapdir

section seams
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The restart walk's seams** (I-W, I-B, I-S, I-R, I-CU): at the generation `L` and the stores' names `γw γd γf`,
`Pb` is `bootstrap.wp_restartWalk`'s pre beyond `bootContractRC`'s, `Qb` its success post beyond it, `Eb` its error
post beyond it (nothing), the start mode the data store's `DM L` at `γd γf` (the store's families at the generation:
(Data/K1 lead 15) the born store's rows are at its generation's context, `m1/RestartDMB.lean`), and raft's restart input and output
raftcrash's (`Pr`, `Qo`, `Qs`, the WAL keep's at `γw`), the snapshot hook `Sd L γf` the data store's at its floor `γf`
(member-start lead 22; I-S, I-W). -/
def KSwalk (R : ImgR GF) (W : RestartWI GF) (DM : GooseLocalGS GF → RestartDM GF)
    (Pr : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) : RestartSeams GF :=
  fun L γw γd γf =>
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI : MemStorReg GF := ⟨γ.reg⟩
    { Pb := iprop(R.CodeW L γw γf ∗ R.CodeD L γd γf ∗ W.sdAt γw γd γf ∗
          memStorCells (∅ : GMap Loc MemStorNamesRec) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩)
      Qb := fun γB i0 h σ Hs i A D =>
        iprop(⌜i = metaIdx D ∧ uint.nat i = A.length ∧ σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit⌝ ∗
          srvRLogLb ⟨γ, [], W64 0⟩ A ∗ (∃ w : Loc, W.WOh γw w h σ Hs i) ∗
          (DM L).Qd γd γf γB i0 D ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
          ksSnapDir cfg.DataDir' γ id ((DM L).Rm γd γf) false)
      Eb := iprop(True)
      Pr := Pr L γw
      Qo := Qo L γw
      RD := (DM L).RD γd γf
      Tk := (DM L).Tk γd γf
      TkS := (DM L).TkS γd γf
      Mem := (DM L).Mem γd γf
      Rm := (DM L).Rm γd γf
      Qs := Qs L γw γd γf
      Sd := Sd L γf
      Cb := (DM L).Cb γd γf
      Hn := Hn L γf }

/-- I-R, I-B. The walk can use the fresh storage registry from the
identity allocation and the concrete member configuration. The seam
depends only on the deployment directory and the shared raft names. -/
theorem KSwalk_member (R : ImgR GF) (W : RestartWI GF) (DM : GooseLocalGS GF → RestartDM GF)
    (Pr : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (cfg cfg' : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (r : GName)
    (heq : cfg.DataDir' = cfg'.DataDir') :
    KSwalk R W DM Pr Qo Qs Sd Hn cfg { γ with reg := r } id = KSwalk R W DM Pr Qo Qs Sd Hn cfg' γ id := by
  unfold KSwalk
  rw [heq]
  rfl

end seams

end Skel
end etcd_dist
end EtcdGrove
end Perennial
