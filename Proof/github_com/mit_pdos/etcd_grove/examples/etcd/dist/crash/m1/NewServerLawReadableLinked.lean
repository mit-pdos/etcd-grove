/- Lean-first. **`NewServer` for either start code, its error readable** (`p2-su-mlaw`, 2026-12-24; ledger "the member-level laws of
`NewServer` cover etcd's own `StartEtcd`"): `MemberDiskI.newServer.lawE` at `errReadable`, every callee linked, at a member's first
start and on any disk image, whichever start code left it. The one hypothesis on Go code is
`transport.NewTimeoutTransport.specReadable`. Linking tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerFreshErrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerRestartErrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshCallNoMapLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

open go_etcd_io.etcd.server.v3.etcdserver.cindex WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- **Law (4) of the member for either start code, its error readable**, at every disk state. -/
theorem newServer_lawE_readable [π : NetProtoGS] (a : Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (Addr : IProp etcdDistGF) (withRaft : Bool) (L : GooseLocalGS etcdDistGF)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) (ds : MemberDur) :
    Robust.MemberDiskI.newServer.lawE (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr withRaft L
      (errReadable (hG := ⟨G, atCtx L⟩)) ds := by
  intro γm cv lg hL h3
  cases ds with
  | fresh =>
    exact fresh_lawE_of c d bl i a _ lm Addr withRaft L
      (fun rb cv lg => fresh_callE c d bl i a _ transport.tlsNone (fun _ h => h) hsd Hd hcret hb Henv hlx hprefix hSO Hfips hCL Addr withRaft rb cv lg L hL h3
        (newServerFresh_guarded_readable c d bl i a hcw L h3 hb hNTT))
      (fresh_callNoMapE c d bl i a _ lm Addr withRaft true Hd Henv hSO L hL (errAny_errReadable (hG := ⟨G, atCtx L⟩))
        (fun lw γil γkv => fresh_callWriterNoMapRd c d bl i (pinInputs a) lw γil γkv L hL h3 hb hNTT))
      γm cv lg hL h3
  | image x =>
    exact restart_lawE c d bl i a _ transport.tlsNone (fun _ h => h) Hd hcret hb Henv hlx hprefix hSO hCL Addr withRaft x L
      (newServerRestart_guarded_readable L hNTT)
      (restart_linkedPreH_readable c d bl i L a Hd hSO hlx hprefix hb Henv.disk.2 hNTT)
      γm cv lg hL h3

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
