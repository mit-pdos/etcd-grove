/-
**promhttp's two metrics, from the run's registration rights** (moved out of `MemberClientsLinked.lean`, 2026-12-25, so that theorem A can use them; names and
statements unchanged; Lean-first, no Rocq counterpart).

* `Stage1.metricsRights_of_reg`, `Stage1.regQsOk_promhttp`, `Stage1.regKeys_allocPromhttp`: a program can have the rights to promhttp's two metrics beside those of
  the packages of the deployment's server: no ID is asked for twice, and none is one of prometheus's own.

Defs tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DirLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Init
public import Proof.go_etcd_io.etcd.server.v3.embed.ServeClientsLaws
public import Proof.runtime.PkgInitRes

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
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **promhttp's rights, from the run's registration rights** (`Stage1.regKeys_allocPromhttp`), once prometheus is initialized **at the run's registry name**.
The fact of a package that imports prometheus, `etcdmain`'s say, has prometheus's only at some name (`isPkgInitSome`). The first run of the program's
initializer returns it at the run's (`dist.server.wp_initialize'_first`; `Stage1.wrapperInit_metricsRights`, `MetricsRightsLinked.lean`). -/
theorem Stage1.metricsRights_of_reg [prometheus.PromRegGS etcdDistGF] (L : GooseLocalGS etcdDistGF) (q : GoString) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      prometheus.regRes (hG := hG) (q, embed.promhttpNames, []) ⊢ embed.metricsRights (GF := etcdDistGF) (hG := hG) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨#Hp, H⟩
  ihave #Hp' := github_com.prometheus.client_golang.prometheus.promInit_of_isPkgInit $$ Hp
  iunfold prometheus.regRes at H
  simp only [List.append_nil]
  iunfold embed.metricsRights
  iexists _
  iframe Hp' H

/-- **They can be allocated with the rights of the server's packages.** -/
theorem Stage1.regQsOk_promhttp : prometheus.regQsOk (server.regQs ++ [(go!"promhttp", embed.promhttpNames, [])]) :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

/-- **The run's registration rights with promhttp's**, at the program's start: the rights of the packages `qs` (for the package initializers) and, apart, promhttp's
two, which `Stage1.metricsRights_of_reg` turns into `embed.metricsRights` with prometheus's fact at the name `_γreg`. In place of `prometheus.regKeys_alloc` at `qs`;
at `server.regQs`, `h` is `Stage1.regQsOk_promhttp`. -/
theorem Stage1.regKeys_allocPromhttp (qs : List (GoString × List GoString × List w64)) (h : prometheus.regQsOk (qs ++ [(go!"promhttp", embed.promhttpNames, [])]))
    (L : GooseLocalGS etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (⊢ |==> ∃ _γreg : prometheus.PromRegGS etcdDistGF,
      prometheus.regsFree (GF := etcdDistGF) qs ∗ prometheus.regRes (hG := hG) (go!"promhttp", embed.promhttpNames, [])) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) _ h) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) _ $$ Hregs
  imodintro
  iexists ⟨γreg⟩
  iunfold prometheus.regsFree at Hns
  iunfold prometheus.regsFree
  icases BigSepL.bigSepL_append.1 $$ Hns with ⟨H1, H2⟩
  iframe H1
  iapply BigSepL.bigSepL_singleton.1 $$ H2

end member

end Perennial.EtcdGrove.etcd_dist.Skel
