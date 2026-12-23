/- The simple provider's prefix contract for ordinary authentication. -/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Base
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Ordinary authentication needs no linear issuance right for this prefix.
The committed log index distinguishes those client tokens. -/
abbrev auth.tokenSimple.genTokenPrefix.spec : Prop :=
  ∀ (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth }}
    (App (Val (p @!! go.GoType.PointerType tokenSimple.ty @!! go!"genTokenPrefix")) (Val #()))
  {{ (s : GoString) (err : GoInterface), RET (PairV #s #err);
      (⌜err = GoInterface.nil ∧ auth.tokPrefixOk s ∧ s.length ≤ auth.tokPrefixMax⌝ ∨ auth.authErrOf .authFailed err) }}

end spec

end EtcdGrove
end Perennial
