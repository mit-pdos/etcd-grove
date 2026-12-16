/-
**The shared interpretations of net/http's error predicates** (`netErrRaw`, `transportErrRaw`; etcd-grove#94 pinH
H1v, 2026-12-16; `Interp.lean`): the errors of the consistency-only reading, the dial error `RoundTrip` returns.
Untrusted. STUB (lead): the err helper fixes `modelErr` (an `errors.New`-style `*errorString` leaf), its construction
lemma, and the witnesses of `rafthttp.netErrNotRemoved_okP` and `leasehttp.transportErr_notLeaseNotFoundP` (`WitErr.lean`).
-/
module

public import Proof.net.http.Boundary

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- The consistency-only reading's error (STUB): a non-nil error whose `Error()` returns. -/
def modelErr [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (e : GoInterface) : IProp GF := iprop(⌜e ≠ GoInterface.nil⌝ ∗ errStrOk e)

/-- `netErrRaw`'s interpretation: the transport's dial error (`modelErr`). -/
def netErrRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (e : GoInterface) : IProp GF := modelErr e

/-- `transportErrRaw`'s interpretation: `Client.Do`'s error is the transport's (go1.27.3 `client.go:603`). -/
def transportErrRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (ctx : GoInterfaceOk) (e : GoInterface) : IProp GF := modelErr e

end defs

end http
end EtcdGrove
end Perennial
