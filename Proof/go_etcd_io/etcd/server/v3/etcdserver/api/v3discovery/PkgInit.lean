/-
The package fact of `server/v3/etcdserver/api/v3discovery` (`discInit`; discovery, 2026-12-28; `True` until then, in
`etcdserver/apply/Base.lean`): its error variables hold their `errors.New` errors, and the retry bounds their values.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery
public import Perennial.Proof.context
public import Perennial.Proof.errors
public import Perennial.Proof.math
public import Perennial.Proof.sort
public import Perennial.Proof.strconv
public import Perennial.Proof.strings
public import Perennial.Proof.time
public import Proof.errors.NewVar
public import Proof.path.PkgInit
public import Proof.github_com.jonboulle.clockwork.Base
public import Proof.go_uber_org.zap.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

/-- The package's error variables and their messages (`discovery.go`). -/
def discErrMsgs [GooseExts] [GoGlobalContext] : List (GoString × GoString) :=
  [(ErrInvalidURL, go!"discovery: invalid peer URL"),
   (ErrBadSizeKey, go!"discovery: size key is bad"),
   (ErrSizeNotFound, go!"discovery: size key not found"),
   (ErrFullCluster, go!"discovery: cluster is full"),
   (ErrTooManyRetries, go!"discovery: too many retries")]

/-- **The package's variables, for good**: each error its `errors.New` error, `nRetries` `math.MaxUint32`,
`maxExponentialRetries` `8`. -/
def discInit : IProp GF :=
  iprop(EtcdGrove.errorsNewVars discErrMsgs ∗ globalAddr nRetries ↦□ W64 4294967295 ∗
    globalAddr maxExponentialRetries ↦□ W64 8)

instance discInit_persistent : Persistent (discInit (GF := GF)) := by
  unfold discInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery :=
  define_is_pkg_init discInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery :=
  build_get_is_pkg_init_wf

/-- The package's fact. -/
theorem discInit_of_isPkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ⊢ discInit := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

end go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

end init

end Perennial
