/- Lean-first (no Rocq counterpart).

**etcd's own main as an arm of the member's program, over the member-disk interface** (mainarm, 2026-12-28; plan piece J,
`notes/real-startup-plan.md` section 5).

Since the Go change of `p2-realmain` (`3ea5e612447`), `server.MainDeploymentLogger` draws a number at every boot and runs the member
either by `MainLogger` (our own start) or by `EtcdMain` (etcd's `etcdmain.Main` on `Args(c)`). Theorem A (`ThmA.lean`) proves the
first arm over any interface `I`; it takes the second as a hypothesis of this shape, `EtcdMainArm`:

* `start`: at the call of `EtcdMain`, the member's start `memberGenR` turns into what the run takes (`run`) and what a crash
  takes back (`keep`), at any mask: theorem A runs it inside the generation slot, which it then closes at its fourth arm with `keep`;
* `crash`: `keep` crosses a crash to the next generation's `memberGenR`;
* `call`: `EtcdMain(cv)` is safe from `run` and the rows of theorem A at the call (`EtcdMainArm.call.law`).

At the crash theorems' member (`Skel.Stage1.memberI`) the arm is `Stage1.etcdMainArm_of` (`crash/m1/EtcdMainArmLinked.lean`): `start` and
`crash` are `memberGenL_startE` and `memberGenL_crash` (`DirLend.lean`), `call` is `server.EtcdMain.wp_proof` over etcd's main
(`Stage1.etcdMain_run`). Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade
public import Proof.runtime.PkgInit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootFloor
public import Proof.github_com.prometheus.client_golang.prometheus.promhttp.Rights
public import Proof.google_golang_org.grpc.TracingOff

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section arm

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **The call of `EtcdMain` in generation `L`, from `R`** and what theorem A has at the call (`ThmA.lean`, the rows of
`MainDeploymentLogger.wp_proofRunR`'s second call, its `Rg` without the slot): the package's initialization, the thread, the
member's configuration (at the deployment that runs, `actual`, and at `d` with `d`'s auth mode, as theorem A's first arm has it), the
package state (at a table that says that no package of `grpcFixers` is initialized: etcd's `main` stores to `grpc.EnableTracing`), the
member's place in the deployment, the floors' lower bound `high` at the generation, the expiry cap, the lease spender's run, the floors'
start rows at the member's KV floor `g` (`startBoth`) and the right to register promhttp's two metrics (`embed.metricsRights`, which the
program's first initializer run leaves); `cv` has no health address (`MainDeploymentLogger` runs `MainLogger` at a member with one). -/
abbrev EtcdMainArm.call.law [π : NetProtoGS] (c : ClusterNames) (d actual : Deployment) (boot : List LogEntry) (i : Nat)
    (g : Option GName) (Addr : IProp etcdDistGF) (L : GooseLocalGS etcdDistGF) (R : IProp etcdDistGF) : Prop :=
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ∀ (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (high : List EntryModel)
    (tbl : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool),
  actual.WellFormed → cv.Health' = go!"" →
  L.goose_go_local_context = lctx → @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
  {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗ threadTok ∗
      configRepr cv actual i ∗ configRepr { cv with Auth' := d.cfg.auth } d i ∗ ownInitLb (pkgInitOff grpcFixers tbl) σ0 ∗
      memberDistFacts (GF := etcdDistGF) c d boot i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗
      spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) ∗
      startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗ embed.metricsRights (hG := hG) ∗ R }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #cv))
  {{ RET #(); True }}

/-- **etcd's own main as an arm of member `i`'s program** (see the file header), over the interface `I`, at the cluster's member
names `C` and the member's KV floor `g`. `W` is what `start` chooses (the names of the run's own slot, at the crash theorems' member). -/
structure EtcdMainArm [π : NetProtoGS] (I : MemberDiskI etcdDistGF) (c : ClusterNames) (d actual : Deployment) (boot : List LogEntry)
    (i : Nat) (g : Option GName) (Addr : IProp etcdDistGF) where
  W : Type
  keep : GooseLocalGS etcdDistGF → W → IProp etcdDistGF
  run : GooseLocalGS etcdDistGF → W → IProp etcdDistGF
  start : ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    memberGenR I (memberClD c d boot) L ⊢ |={E}=> ∃ w : W, keep L w ∗ run L w
  crash : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (w : W),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ keep L w -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗ memberGenR I (memberClD c d boot) L')
  call : ∀ (L : GooseLocalGS etcdDistGF) (w : W), EtcdMainArm.call.law c d actual boot i g Addr L (run L w)

/-- **Theorem A's generation slot with both arms of the program** (`memberGenSlotR` and a fourth arm): allocated at the start of
generation `L` with its `memberGenR`; `MainLogger`'s `NewServer` step closes it at the booted arm (the second), `EtcdMain`'s call at the
fourth, with a later credit, the run's token `γb` and the arm's `keep` (`A.start`); the crash handler opens it with its token `γh` and
`crashed`. -/
def memberGenSlotM [π : NetProtoGS] {I : MemberDiskI etcdDistGF} {c : ClusterNames} {d actual : Deployment} {boot : List LogEntry}
    {i : Nat} {g : Option GName} {Addr : IProp etcdDistGF} (A : EtcdMainArm I c d actual boot i g Addr) (γh γb : GName)
    (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  inv memberRobustN iprop(memberGenR I (memberClD c d boot) L ∨
    (£ crashCredits ∗ token (GF := etcdDistGF) γb ∗ ∃ γm : GName, I.keep γm L) ∨
    (crashed (hC := L.goose_crashGS) ∗ token (GF := etcdDistGF) γh) ∨
    (£ 1 ∗ token (GF := etcdDistGF) γb ∗ ∃ w : A.W, A.keep L w))

instance memberGenSlotM_persistent [π : NetProtoGS] {I : MemberDiskI etcdDistGF} {c : ClusterNames} {d actual : Deployment}
    {boot : List LogEntry} {i : Nat} {g : Option GName} {Addr : IProp etcdDistGF} (A : EtcdMainArm I c d actual boot i g Addr)
    (γh γb : GName) (L : GooseLocalGS etcdDistGF) : Persistent (memberGenSlotM A γh γb L) := by
  unfold memberGenSlotM; infer_instance

end arm

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
