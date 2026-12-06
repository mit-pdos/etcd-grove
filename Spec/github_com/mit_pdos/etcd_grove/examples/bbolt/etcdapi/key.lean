/- Lean-first (no Rocq counterpart).

`key()`: a random key, one or two letters of `keyLetters = "abcd"` (`genKey`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.GenDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev key.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.key)) (Val #()))
  {{ (k : GoString), RET #k; ⌜genKey k⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
