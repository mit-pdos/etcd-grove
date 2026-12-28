/-
`transport.LimitListener(l, n)` (`limit_listen.go`): from the right to serve `l`, the right to serve the returned
listener, whose connections have the same contract; at most `n` of them are open at once (not stated: the contract does not
count). `n` is a channel's capacity: `make` panics if it is negative.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.LimitDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.LimitListener.spec : Prop :=
  ∀ (l : GoInterface) (n : w64) (la : GoString) (P Q : GoString → Proto GF),
  0 ≤ sint.Z n ∧ sint.Z n < 2 ^ 32 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lisServe l (netAccepted la P Q) }}
    (App (App (Val (@! transport.LimitListener)) (Val #l)) (Val #n))
  {{ (l' : GoInterface), RET #l'; lisServe l' (netAccepted la P Q) }}

end spec

end EtcdGrove
end Perennial
