/-
Package initialization instance of `gopkg.in/natefinch/lumberjack.v2` (the request log's rotating
file writer, types and names only; pr-nocrash etcd#21764, 2026-11-27): `NewServer` names its `Logger`
type only in the request log's branch, which `bootCfgOk` excludes. An assumption about package
initialization, `True` (no variable its proofs read; its variables are skipped, `[[skip]]`).
-/
module

public import GeneratedProof.gopkg_in.natefinch.lumberjack_v2
public import Proof.os.PkgInit
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace gopkg_in.natefinch.lumberjack_v2

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.gopkg_in.natefinch.lumberjack_v2 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.gopkg_in.natefinch.lumberjack_v2 :=
  build_get_is_pkg_init_wf

end gopkg_in.natefinch.lumberjack_v2

end init

end Perennial
