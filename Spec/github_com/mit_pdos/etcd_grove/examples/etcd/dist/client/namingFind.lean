/-
`namingFind(hist, i, addrs)`: the first index of `hist` from `i` on whose endpoints are `addrs`, in any order
(`nmMatch`); `-1` if none.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingVals

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev namingFind.spec : Prop :=
  ∀ (sl : GoSlice) (h : List (List GoString)) (i : w64) (asl : GoSlice) (l : List GoString), 0 ≤ sint.Z i →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ strsAt sl h ∗ asl ↦*□ l }}
    (App (App (App (Val (@! client.namingFind)) (Val #sl)) (Val #i)) (Val #asl))
  {{ (r : w64), RET #r; ⌜(r = W64 (-1) ∧ ∀ (k : Nat) x, sint.nat i ≤ k → h[k]? = some x → ¬ nmMatch x l) ∨
      (sint.Z i ≤ sint.Z r ∧ (∃ x, h[sint.nat r]? = some x ∧ nmMatch x l) ∧
        ∀ (k : Nat) x, sint.nat i ≤ k → k < sint.nat r → h[k]? = some x → ¬ nmMatch x l)⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
