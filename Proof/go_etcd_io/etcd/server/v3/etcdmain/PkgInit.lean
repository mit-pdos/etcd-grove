/-
The package fact of etcd's `server/v3/etcdmain` (`etcdmainInit`; p2-su-rest, 2026-12-24, notes/real-startup-plan.md):
the variables its functions read hold their initial values for good: the ignored flags' names and the two values of
`--discovery-fallback` (`varsInit`), and the names of a data directory's types (`dirTypesInit`).

Its initializer is proved in `InitLinked.lean` (`etcdmain.wp_initialize'`): `rootCmd` and the two `init` functions over cobra's and
pflag's bodies (`CommandsLinked.lean`), the help text over `FlagsLine.lean`. Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdmain
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.runtime.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.math.Base
public import Perennial.Proof.strconv.Base
public import Proof.flag.PkgInit
public import Proof.os.PkgInit
public import Proof.go_uber_org.zap.PkgInit
public import Proof.go_etcd_io.etcd.api.v3.version.PkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.flags.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.errors.Base
public import Proof.net.url.PkgInit
public import Proof.github_com.spf13.cobra.Base
public import Proof.go_etcd_io.etcd.server.v3.proxy.tcpproxy.Base
public import Proof.github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.PkgInit
public import Proof.go_etcd_io.etcd.client.v3.leasing.Base
public import Proof.go_etcd_io.etcd.client.v3.«namespace».Base
public import Proof.go_etcd_io.etcd.client.v3.ordering.Base
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Proof.github_com.golang.protobuf.jsonpb.Base
public import Proof.go_etcd_io.etcd.server.v3.auth.Base
public import Proof.go_etcd_io.etcd.server.v3.features.PkgInit
public import Proof.github_com.coreos.go_systemd.v22.daemon.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.DataDir

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.server.v3.etcdmain
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- The variables `etcdmain`'s functions read (nothing writes them after the initializer). -/
def etcdmainInit : IProp GF :=
  iprop(EtcdGrove.etcdmain.varsInit ∗ EtcdGrove.etcdmain.dirTypesInit)

instance etcdmainInit_persistent : Persistent (etcdmainInit (GF := GF)) := by
  unfold etcdmainInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain :=
  define_is_pkg_init etcdmainInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain :=
  build_get_is_pkg_init_wf

/-- The package's fact. -/
theorem etcdmainInit_of_isPkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ⊢ etcdmainInit := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain

end go_etcd_io.etcd.server.v3.etcdmain

namespace EtcdGrove
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `DefaultLogLevel`'s row, from `logutil`'s package fact. -/
theorem etcdmain.level_row : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ⊢
    globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ go!"info" := by
  iintro #Hp
  ihave #Hlu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil $$ []
  · iPkgInit
  ihave #Hli := _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit_of_isPkgInit $$ Hlu
  iunfold _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit at Hli
  icases Hli with ⟨-, -, #H⟩
  iexact H

end EtcdGrove
end Perennial
