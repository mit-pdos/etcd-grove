/-
The package fact of `github.com/soheilhy/cmux` (`cmuxInit`): its variables hold their initial values for good:
`ErrListenerClosed` and `ErrServerClosed` (what `muxListener.Accept` returns) and `noTimeout` (`0`).
-/
module

public import GeneratedProof.github_com.soheilhy.cmux
public import Perennial.Proof.bytes
public import Perennial.Proof.io
public import Perennial.Proof.errors
public import Perennial.Proof.fmt
public import Perennial.Proof.sync
public import Perennial.Proof.time
public import Perennial.Proof.strings
public import Proof.errors.NewVar
public import Proof.bufio.PkgInit
public import Proof.crypto.tls.PkgInit
public import Proof.net.http.Base
public import Net.Proof.net.Base

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

namespace github_com.soheilhy.cmux

/-- The package's variables. -/
def cmuxInit : IProp GF :=
  iprop(globalAddr ErrListenerClosed ↦□ (go!"mux: listener closed" : errListenerClosed) ∗
    EtcdGrove.errorsNewVar ErrServerClosed go!"mux: server closed" ∗
    globalAddr noTimeout ↦□ (W64 0 : time.Duration))

instance cmuxInit_persistent : Persistent (cmuxInit (GF := GF)) := by
  unfold cmuxInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.soheilhy.cmux :=
  define_is_pkg_init cmuxInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.soheilhy.cmux :=
  build_get_is_pkg_init_wf

/-- The package's fact. -/
theorem cmuxInit_of_isPkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ⊢ cmuxInit := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux

end github_com.soheilhy.cmux

end init

end Perennial
