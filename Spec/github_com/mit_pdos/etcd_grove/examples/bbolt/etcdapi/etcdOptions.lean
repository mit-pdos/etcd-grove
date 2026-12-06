/- Lean-first (no Rocq counterpart).

`etcdOptions()`: the options etcd's backend opens its database with (W3a). A fresh `*bolt.Options`,
wholly the caller's (defragmentation then sets `NoSync`), whose fields are `etcdOptsM`'s (`MAP_POPULATE`,
the rest zero) and which open a database in crash mode (`optsAtSyncs`: no `Timeout`, `NoFreelistSync`, a
10 GiB `InitialMmapSize` within `maxMapSize`, `NoSync` and `NoGrowSync` off), what `Open.spec` takes at the
holder `.inv` (and, at `.caller true`, `optsAtNoErrS … true`, which follows).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvInv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev etcdOptions.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.etcdOptions)) (Val #()))
  {{ (opts : Loc), RET #opts; bbolt.optsAtSyncs opts (DFrac.own 1) etcdOptsM ∗ ⌜etcdOptsM.ok⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
