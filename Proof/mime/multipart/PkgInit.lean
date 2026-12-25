/-
The package fact of `mime/multipart` (types and names only: the type of `http.Request`'s field
`MultipartForm`; etcd-grove#94 pinH, 2026-12-16): `True`. It has no proof that reads its variables (all of them
are `[[skip]]`ped, `Code/mime/multipart.toml`).
-/
module

public import GeneratedProof.mime.multipart
public import Perennial.Proof.ProofPrelude
public import Proof.mime.quotedprintable.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace mime.multipart

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.mime.multipart :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.mime.multipart :=
  build_get_is_pkg_init_wf

end def_

end mime.multipart
end Perennial
