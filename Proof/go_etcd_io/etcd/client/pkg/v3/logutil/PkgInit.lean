/-
The package fact of `go.etcd.io/etcd/client/pkg/v3/logutil` (`logutilInit`; real start-up, 2026-12-24, `True` until then,
in `cache/v3/Base.lean`): its three variables, which its functions and `embed`'s configuration read, are never written again
(no translated code stores to them), `DefaultLogFormat` holding `"json"` and `DefaultLogLevel` `"info"`. What `DefaultZapLoggerConfig` holds is not
said: its readers overwrite the fields that matter and hand it to `zap.Config.Build`.
Its initializer's proof is `InitLinked.lean` (`etc/gen-init.py`). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.logutil
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.slices.Base
public import Perennial.Proof.time.Base
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

namespace go_etcd_io.etcd.client.pkg.v3.logutil

/-- `DefaultZapLoggerConfig` holds some configuration, `DefaultLogFormat` holds `"json"` and `DefaultLogLevel` `"info"`, for good. -/
def logutilInit : IProp GF :=
  iprop((∃ c : _root_.Perennial.go_uber_org.zap.Config, globalAddr DefaultZapLoggerConfig ↦□ c) ∗
    globalAddr DefaultLogFormat ↦□ go!"json" ∗ globalAddr DefaultLogLevel ↦□ go!"info")

instance logutilInit_persistent : Persistent (logutilInit (GF := GF)) := by
  unfold logutilInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil :=
  define_is_pkg_init logutilInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil :=
  build_get_is_pkg_init_wf

/-- The package's fact. -/
theorem logutilInit_of_isPkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ⊢ logutilInit := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil

end go_etcd_io.etcd.client.pkg.v3.logutil

end init

end Perennial
