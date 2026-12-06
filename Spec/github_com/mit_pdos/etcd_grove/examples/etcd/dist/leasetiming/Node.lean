/-
`leasetiming.Node(c, caches, addr, eps, maxTTL)` (`examples/etcd/dist/leasetiming`): client machine `c` of the
lease-timing workload, listening at `addr`, a cache machine if `c < caches`, else a writer, with a client of the
members' client endpoints `eps` (rotated by `c`). It is safe: it never panics (it never returns in Go once its client
is made; the post claims nothing).

**Interim** (`notes/lease-timing-scw-proof.md`): from the package's `isPkgInit`, the level token and the endpoints
(read-only); the machine's share of the start is to come with the proof (the start gives none yet,
`wlNodeShare` of kind 11 is `True`), its proof is `sorry` until then.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : leasetiming.Assumptions]

/-- See the file header. -/
abbrev Node.spec : Prop :=
  ∀ (c caches : w64) (addr : GoString) (eps : GoSlice) (epsL : List GoString) (maxTTL : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ eps ↦*□ epsL }}
    (App (App (App (App (App (Val (@! leasetiming.Node)) (Val #c)) (Val #caches)) (Val #addr)) (Val #eps))
      (Val #maxTTL))
  {{ RET #(); True }}

end spec

end leasetiming
end EtcdGrove
end Perennial
