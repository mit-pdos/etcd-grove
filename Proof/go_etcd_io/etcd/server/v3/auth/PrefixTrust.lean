/- The approved prefix-generator boundary (#89, #94). -/
module
public import Proof.go_etcd_io.etcd.server.v3.auth.PrefixModel

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Assumes crypto/rand never repeats a prefix this source has issued before
(52⁻¹⁶ ≈ 2⁻⁹¹ per pair). The history includes expired tokens. The model may
report ErrAuthFailed instead of returning a prefix, including at exhaustion.
Both Go callers already handle errors. The pinned implementation samples with
replacement. The axiom is about an `opaque` body (`TrustedCode/go_etcd_io/etcd/server/v3/auth.lean`), so it does
not contradict Perennial's model of `crypto/rand`, which allows a repeat. See nonissues/etcd-auth-withroot-token-collision-panic.md and
#89. The closed model theorem is `auth.prefix.implOk_witness`. -/
axiom auth.tokenSimple.genTokenPrefix.implOk :
    auth.prefix.spec (GF := GF) (hG := hG) go_etcd_io.etcd.server.v3.auth.tokenSimple.genTokenPrefix.impl

end Perennial.EtcdGrove
