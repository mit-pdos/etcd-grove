/-
The package-initialization instance of etcd's `api/v3/version`: its fact (moved from the lease's
`Base.lean`, prove-initleft 2026-11-21, so that `storage/schema`'s instance, in the server's
`Base.lean`, below the lease's, can name it: schema imports version since its `schemaChanges` is
translated). Its fact is an assumption about package initialization, proved from `initialize'` by
`InitLinked.lean` (`etc/gen-init.py`).
-/
module

public import Code.go_etcd_io.etcd.api.v3.version
public import GeneratedProof.go_etcd_io.etcd.api.v3.version
public import Proof.github_com.Masterminds.semver.v3.PkgInit
-- (#85, 2026-12-04) `Versions.JSONModel*` (jsongen's same-package methods) call jsoncodec: its instance
public import Net.Proof.models_lab.jsoncodec.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace go_etcd_io.etcd.api.v3.version

/-- The version `major.minor.0` as `semver.New` makes it (no prerelease, no metadata), its `original` string `o`. -/
abbrev verOf (ma mi : w64) (o : GoString) : github_com.Masterminds.semver.v3.Version :=
  github_com.Masterminds.semver.v3.Version.mk ma mi (W64 0) go!"" go!"" o

/-- `api/v3/version` (names-only): the package variables `Version` (the request path's unit 4c:
the server's `start` logs it; moved here from the server's `BaseApply.lean`, 2026-10-13) and
`V3_6` (the lessor's `shouldPersistCheckpoints` compares the cluster's version with it) hold
fixed read-only values; `Version` is `"3.8.0-alpha.0"` (2026-10-23, rafthttp stage 5e-2: the
stream handler's `X-Server-Version`); `MinClusterVersion` is `"3.0.0"` (stage 5e-3: the stream
reader's `X-Min-Cluster-Version`); `V3_7` and `V3_8` hold read-only values too (prove-initleft,
2026-11-21: `storage/schema`'s initializer reads them, the keys of its `schemaChanges`); `V3_5` too
(b1-schema, 2026-12-04: `schema.UnsafeDetectSchemaVersion` returns it); each `V3_n` of these is `3.n.0` (`verOf`;
#102 item 11 stage 2, 2026-12-22, for `schema.UnsafeMigrate`: until then some version); `APIVersion` holds a fixed
read-only string (pinEr, 2026-12-16: `client/v3`'s `withVersion` sends it; set by `version.go`'s `init`); `GitSHA` too
(p2-su-start, 2026-12-25: `embed`'s `print` logs it). -/
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version :=
  define_is_pkg_init iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
    (∃ o6 : GoString,
      globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
    globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
    (∃ o7 o8 : GoString,
      globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗
      globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
    (∃ o5 : GoString,
      globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
    (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
    (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs))
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.api.v3.version

end init

end Perennial
