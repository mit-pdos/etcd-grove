/-
The package fact of `pkg/v3/ioutil` (the part's translation: the WAL's page writer, with its body):
`defaultBufferBytes` (`pagewriter.go`, a `var`) holds `128 * 1024`, read-only for good (only its
tests assign it). WAL W6, 2026-11-13.
-/
module

public import GeneratedProof.go_etcd_io.etcd.pkg.v3.ioutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.PkgInit
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.io
public import Perennial.Proof.errors

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace EtcdGrove

/-- `ioutil`'s fact: `defaultBufferBytes` holds `128 * 1024`, read-only, and (2026-12-28)
`ErrShortRead` holds for good the error `errors.New("ioutil: short read")` (`errors.newVar`;
`readcloser.go`: a `fmt.Errorf` without verbs), which the exact-size reader returns. -/
abbrev ioutil.ioutilInit : IProp GF :=
  iprop(globalAddr go_etcd_io.etcd.pkg.v3.ioutil.defaultBufferBytes ↦□ (W64 131072) ∗
    _root_.Perennial.errors.newVar go_etcd_io.etcd.pkg.v3.ioutil.ErrShortRead go!"ioutil: short read")

end EtcdGrove

namespace go_etcd_io.etcd.pkg.v3.ioutil

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil :=
  define_is_pkg_init EtcdGrove.ioutil.ioutilInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.pkg.v3.ioutil

end init

end Perennial
