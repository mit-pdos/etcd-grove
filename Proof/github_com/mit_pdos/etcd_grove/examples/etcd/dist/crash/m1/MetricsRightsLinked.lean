/- Lean-first (no Rocq counterpart).

**`embed.metricsRights` at a program's start** (2026-12-25): the program that joins etcd's real `main` to the crash boot can give `serveClients` the right
to register promhttp's two metrics on the default registry.

* `Stage1.mainRegQsOk_promhttp`: promhttp's two names collide with no metric that `etcdmain`'s packages register, the deployment server's among them.
* `Stage1.wrapperInit_metricsRights`: from the empty package state alone, the initializer of `dist.server`, which runs `etcdmain`'s, leaves both
  packages' facts, the package state and `embed.metricsRights`.
* `Stage1.initsGive_of_inits`: the same at the program's table, less grpc's fixers (`Stage1.initsGive`), for theorem A's start and etcd's `main`
  (moved here from `EtcdMainStartLinked.lean`, mainarm 2026-12-28, so that theorem A, below `EtcdMainLinked`, can use it).

The rights are at the registry name that the program chose (`Stage1.regKeys_allocPromhttp`), and prometheus's fact at that name comes from the first run
of `dist.server`'s initializer (`dist.server.wp_initialize'_first`).

**The order.** Goose runs the imports from the last. Eleven run before `etcdstart`'s, `storage/wal`'s first, and `etcdmain`'s runs after it (`InitPromLinked.lean`).

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MetricsRightsReg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.InitPromLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainPkgTable
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.MainStartLinked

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
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]


/-- **promhttp's two metrics beside those of all of `etcdmain`'s packages**, decided by the kernel. -/
theorem Stage1.mainRegQsOk_promhttp :
    prometheus.regQsOk (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs ++ [(go!"promhttp", embed.promhttpNames, [])]) :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

/-- The packages of the deployment server that register metrics are among `etcdmain`'s. -/
theorem Stage1.serverRegQs_sub : server.regQs.Sublist _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs := List.Sublist.refl _

/-- **The initializer of `dist.server`, which runs `etcdmain`'s, from the empty package state** (see the file header). `tbl` is the program's package table, at the
registry name that the proof chooses; `hhost` is `etcdmain`'s own premise (`wp_initialize'`). -/
theorem Stage1.wrapperInit_metricsRights (L : GooseLocalGS etcdDistGF)
    (hfips : crypto.fips140.GodebugFips140Off) (hbinlog : Fs.fsEnv (L := atCtx L) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : letI : GooseLocalGS etcdDistGF := atCtx L
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (tbl : prometheus.PromRegGS etcdDistGF → GoString → IProp etcdDistGF)
    (hsrv : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ∀ x : prometheus.PromRegGS etcdDistGF, GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (tbl x))
    (hmain : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ∀ x : prometheus.PromRegGS etcdDistGF, GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain (tbl x)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ ownGoState (∅ : GMap GoString Bool) }}
      (server.initialize' #())
    {{ RET #(); (∃ x : prometheus.PromRegGS etcdDistGF, ownInitializing (tbl x)) ∗
        isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗
        embed.metricsRights (GF := etcdDistGF) (hG := hG) }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ Hgs HΦ
  iapply fupd_wp
  imod (Stage1.regKeys_allocPromhttp _ Stage1.mainRegQsOk_promhttp L) with ⟨%γreg, Hregs, Hprom⟩
  letI : prometheus.PromRegGS etcdDistGF := γreg
  imodintro
  ihave HL := (regsFree_regResL (GF := etcdDistGF) _) $$ Hregs
  ihave Hown := (ownInitResL_of_empty (pkgInitOff [pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server,
    pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart, pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc] (tbl γreg)) _) $$ [$Hgs $HL]
  wp_apply (initResL_sub_off _ (tbl γreg) (regResL (GF := etcdDistGF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs) (regResL (GF := etcdDistGF) server.regQs)
    (List.Sublist.map _ Stage1.serverRegQs_sub) _ _
    (server.wp_initialize'_first hfips hbinlog hhost (tbl γreg) (hsrv γreg))) $$ Hown as ⟨Hown, #Hsrv, #Hp⟩
  ihave #Hmain : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain $$ []
  · iPkgInit
  iapply HΦ
  iframe Hsrv Hmain
  isplitl [Hown]
  · iexists γreg
    iapply (ownInitResL_inits (tbl γreg) _) $$ Hown
  · iapply (Stage1.metricsRights_of_reg L _) $$ [$Hp $Hprom]

/-- **What the initializers leave**, those of the deployment server's package and of `etcdmain` (which the server's runs), run from the empty package
state: the package state at the program's table `ig`, less grpc's fixers (`main` stores to `grpc.EnableTracing`), the facts of both packages, and the right
to register promhttp's two metrics (`Stage1.initsGive_of_inits`). -/
abbrev Stage1.initsGive (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(ownInitializing (pkgInitOff grpcFixers ig) ∗
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗
    embed.metricsRights (hG := hG))

/-- `dist.server` imports none of `grpcFixers`: its facts are the same at the table that says that those are not initialized. -/
theorem Stage1.server_pkgInit_off (L : GooseLocalGS etcdDistGF) [promreg_gs : prometheus.PromRegGS etcdDistGF] (ig : GoString → IProp etcdDistGF)
    (hsrv : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ig) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (pkgInitOff grpcFixers ig) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have H : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ig := hsrv
  show GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (pkgInitOff grpcFixers ig)
  unfold grpcFixers; solve_pkg_init_off H

/-- **`Stage1.initsGive` at a deployed member's program**, from `Stage1.wrapperInit_metricsRights`: `dist.server`'s initializer (which runs `etcdmain`'s)
from the empty package state (what the crash boot has). The table is `server.withMain.getIsPkgInit`, every package of the closure with its fact. None of
`grpcFixers` is in the closure, so the state can say so. -/
theorem Stage1.initsGive_of_inits (L : GooseLocalGS etcdDistGF)
    (hfips : crypto.fips140.GodebugFips140Off) (hbinlog : Fs.fsEnv (L := atCtx L) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : letI : GooseLocalGS etcdDistGF := atCtx L
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ ownGoState (∅ : GMap GoString Bool) }}
      (server.initialize' #())
    {{ (ig : GoString → IProp etcdDistGF), RET #(); Stage1.initsGive L ig }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ Hgs HΦ
  iapply Stage1.wrapperInit_metricsRights L hfips hbinlog hhost
    (fun x => pkgInitOff grpcFixers (server.withMain.getIsPkgInit (GF := etcdDistGF) (hG := hG) (promreg_gs := x)))
    (fun x => Stage1.server_pkgInit_off (promreg_gs := x) L _ (server.withMain.getIsPkgInit_wf (GF := etcdDistGF) (hG := hG) (promreg_gs := x)).1)
    (fun x => etcdmain.pkgInit_off (hG := hG) (promreg_gs := x) _ (server.withMain.getIsPkgInit_wf (GF := etcdDistGF) (hG := hG) (promreg_gs := x)).2) $$ Hgs
  inext
  iintro ⟨⟨%x, Hown⟩, #Hsrv, #Hmain, Hmet⟩
  iapply HΦ $$ %_
  iunfold Stage1.initsGive
  iframe Hsrv Hmain Hmet
  iexact Hown

end member

end Perennial.EtcdGrove.etcd_dist.Skel
