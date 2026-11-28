/-
The package fact of `crypto/x509` (types and names only: the type `*x509.CertPool` of
`transport.CertPoolProvider`'s method, pr-nocrash etcd#22807): `True`. It has no proof that reads its
variables.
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
