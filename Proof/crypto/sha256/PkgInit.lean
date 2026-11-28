/-
The package-initialization instance of `crypto/sha256` (a standard-library package Perennial does not
translate: the etcd project's names- and types-only translation, `Code/crypto/sha256.toml`), for
rafthttp's snapshot digest (pr-nocrash/etcd-22953, etcd-io/etcd#22953). Its fact is `True`.
-/
module

public import GeneratedProof.crypto.sha256
public import Perennial.Proof.hash.Base
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.io

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace crypto.sha256

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.sha256 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.sha256 :=
  build_get_is_pkg_init_wf

end crypto.sha256

end init

end Perennial
