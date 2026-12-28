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

/-- `errors.newVar` of each `(X, msg)` of a list. -/
def newVars : List (GoString × GoString) → IProp GF
  | [] => iprop(True)
  | (X, m) :: l => iprop(_root_.Perennial.errors.newVar X m ∗ newVars l)

instance newVars_persistent (l : List (GoString × GoString)) : Persistent (newVars (GF := GF) l) := by
  induction l with
  | nil => unfold newVars; infer_instance
  | cons p l ih => obtain ⟨X, m⟩ := p; unfold newVars; infer_instance

theorem newVars_mem {l : List (GoString × GoString)} {X m : GoString} (h : (X, m) ∈ l) :
    newVars (GF := GF) l ⊢ _root_.Perennial.errors.newVar X m := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨Y, n⟩ := p
    unfold newVars
    rcases List.mem_cons.1 h with h | h
    · cases h; exact sep_elim_left
    · exact sep_elim_right.trans (ih h)

/-- **The package's variables, for good**: each error its `errors.New` error (a pointer of its own: `errors.newVar_ne`), `nRetries` `math.MaxUint32`,
`maxExponentialRetries` `8`. -/
def discInit : IProp GF :=
  iprop(newVars discErrMsgs ∗ globalAddr nRetries ↦□ W64 4294967295 ∗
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
