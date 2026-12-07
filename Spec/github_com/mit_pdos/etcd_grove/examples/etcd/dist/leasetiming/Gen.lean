/- Lean-first (no Rocq counterpart).

`Gen(pfx, nkeys, caches, maxTTL, maxWait)` (`examples/etcd/dist/leasetiming`): the generator of machine `c`'s next
operation, a closure meeting `perclient`'s `genSpecId` at `genOk` (`RunDefs.lean`): each input it returns for a
machine `c ≥ 0` is a boxed `Input` of the machine's kinds, on a key `pfx + "k" + Itoa(i)` with `i < max 1 nkeys`, with
its TTL in `[1, clampTTL maxTTL]` and its wait in `[0, max 0 maxWait]`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev Gen.spec : Prop :=
  ∀ (pfx : GoString) (nkeys caches maxTTL maxWait : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Gen))
      (Val #pfx)) (Val #nkeys)) (Val #caches)) (Val #maxTTL)) (Val #maxWait))
  {{ (g : GoFunc), RET #g; perclient.genSpecId g (genOk (GF := GF) pfx nkeys caches maxTTL maxWait) }}

end spec

end leasetiming
end EtcdGrove
end Perennial
