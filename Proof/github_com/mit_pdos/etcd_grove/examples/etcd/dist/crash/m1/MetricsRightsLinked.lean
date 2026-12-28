/- Lean-first (no Rocq counterpart).

**`embed.metricsRights` at a program's start** (2026-12-25): the program that joins etcd's real `main` to the crash boot can give `serveClients` the right
to register promhttp's two metrics on the default registry.

* `Stage1.mainRegQsOk_promhttp`: promhttp's two names collide with no metric that `etcdmain`'s packages register, the deployment server's among them.
* `Stage1.wrapperInit_metricsRights`: from the empty package state alone, the initializers of `dist.server` and of `etcdmain`, in this order, leave the
  packages' facts, the package state and `embed.metricsRights`.

The rights are at the registry name that the program chose (`Stage1.regKeys_allocPromhttp`), and prometheus's fact at that name comes from the first run
of `dist.server`'s initializer (`dist.server.wp_initialize'_first`). `etcdmain`'s initializer finds prometheus initialized and adds nothing to it.

**The order.** In the program to come `dist.server` imports `etcdmain`, so `etcdmain`'s initializer runs inside `dist.server`'s and not after it. Goose runs
the imports from the last, and there `etcdstart`'s is not the first any more: eleven run before it, `storage/wal`'s first. `InitPromLinked.lean` has to be redone
for that order (`notes/real-startup-plan.md`, "The program with etcd's `main` in it").

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberClientsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.InitPromLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.InitLinked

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
theorem Stage1.serverRegQs_sub : server.regQs.Sublist _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs :=
  .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ .slnil)))))))))))))))

/-- **The initializers of `dist.server` and `etcdmain`, from the empty package state** (see the file header). `tbl` is the program's package table, at the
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
      (server.initialize' #() ;; _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize' #())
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
    (server.wp_initialize'_first hfips hbinlog (tbl γreg) (hsrv γreg))) $$ Hown as ⟨Hown, #Hsrv, #Hp⟩
  wp_apply (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.wp_initialize'_res hfips hbinlog hhost (tbl γreg) (hmain γreg))
    $$ Hown as ⟨Hown, #Hmain⟩
  iapply HΦ
  iframe Hsrv Hmain
  isplitl [Hown]
  · iexists γreg
    iapply (ownInitResL_inits (tbl γreg) _) $$ Hown
  · iapply (Stage1.metricsRights_of_reg L _) $$ [$Hp $Hprom]

end member

end Perennial.EtcdGrove.etcd_dist.Skel
