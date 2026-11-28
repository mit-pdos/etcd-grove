/-
The package fact of `crypto/x509` (names only: the `*x509.CertPool` of `transport.CertPoolProvider`,
etcd PR #21607; pr-nocrash/etcd-21607, 2026-11-28): `True`. Its variables are skipped and its two
`init`s are trusted no-ops (`Code/crypto/x509.toml`, `TrustedCode/crypto/x509.lean`); no proof reads it.
-/
module

public import GeneratedProof.crypto.x509
public import Perennial.Proof.ProofPrelude

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace crypto.x509

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.x509 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.x509 :=
  build_get_is_pkg_init_wf

end def_

end crypto.x509
end Perennial
