/-
**`EtcdMain(c)`, linked**: what is left is `mainRuns`, that etcd's `main` runs the member (`MainRuns.lean`: from `etcdmain.Main.spec`). Linking tier.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Args
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.etcdEnvSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.proxyEnvSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.inCluster
public import Proof.os.EnvironLinked
public import Proof.os.GetenvLinked
public import Proof.strconv.FormatBool
public import Proof.strconv.FormatInt
public import Proof.strconv.FormatUint
public import Proof.time.DurationLinked
public import Perennial.Proof.strings.HasPrefix
public import Perennial.Proof.internal.stringslite.HasPrefix

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

theorem Args.wp_linked : Args.spec (GF := GF) (hG := hG) :=
  Args.wp_proof strconv.FormatBool.wp_proof strconv.FormatInt.wp_proof strconv.FormatUint.wp_proof time.Duration.String.linked

theorem etcdEnvSet.wp_linked : etcdEnvSet.spec (GF := GF) (hG := hG) :=
  etcdEnvSet.wp_proof os.Environ.wp_linked (_root_.Perennial.strings.HasPrefix.wp_proof _root_.Perennial.internal.stringslite.HasPrefix.wp_proof)

theorem EtcdMain.wp_linked (Q : IProp GF) (c : server.Config) (ps : List server.Peer) (hMain : mainRuns (hG := hG) Q c ps) :
    EtcdMain.spec (GF := GF) (hG := hG) Q c ps :=
  EtcdMain.wp_proof Q c ps (proxyEnvSet.wp_proof os.Getenv.wp_linked) etcdEnvSet.wp_linked inCluster.wp_proof Args.wp_linked hMain

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
