/-
`envagree.Check` (`examples/osfs/envagree`, the minimal program that needs `os.Environ` and `os.Getenv` to
read one environment): it does not panic, i.e. when no entry of `os.Environ` starts with "ETCD_",
`os.Getenv("ETCD_NAME")` is "". For every launch environment: the statement names none. Proved in
`Proof/github_com/mit_pdos/etcd_grove/examples/osfs/envagree/Check.lean`. Lean-first.
-/
module

public import GooseLang.Ext.Fs.World
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.osfs.envagree
public import Proof.os.PkgInit
public import Perennial.Proof.strings.Base
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.osfs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev envagree.Check.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (Val (@! envagree.Check)) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
