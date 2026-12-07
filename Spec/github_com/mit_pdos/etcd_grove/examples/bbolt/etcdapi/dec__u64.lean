/- Lean-first (no Rocq counterpart).

`d.u64()`: reads 8 little-endian bytes; with fewer than 8 left, returns 0 and clears `ok`, reading
nothing.
Exact: `leToU64` of the first 8 bytes (`encU64`'s inverse).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf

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
abbrev dec.u64.spec : Prop :=
  ∀ (d : Loc) (dq : DFrac) (bs : List w8) (ok : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ decOwn d dq bs ok }}
    (App (Val (d @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec.ty @!! go!"u64")) (Val #()))
  {{ (x : w64), RET #x; ∃ rest' ok', decOwn d dq rest' ok' ∗
      ⌜if 8 ≤ bs.length then x = leToU64 (bs.take 8) ∧ rest' = bs.drop 8 ∧ ok' = ok
        else x = W64 0 ∧ rest' = bs ∧ ok' = false⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
