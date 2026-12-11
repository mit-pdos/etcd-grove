/-
Lean-first (no Rocq counterpart).

# The lease-timing orchestrator's vocabulary: the generated inputs

`genIn pfx nkeys caches maxTTL maxWait c x`: the input `x` is one `Gen(pfx, nkeys, caches, maxTTL, maxWait)` makes for
machine `c` (`examples/etcd/dist/leasetiming`): its kind among the machine's kinds (a cache's `KGet` .. `KIdle`, 0..4; a
writer's Get, Put or Idle: `Gen` remaps a writer's `KRenew` to `KIdle`), its key `pfx + "k" + Itoa(i)` with
`0 ≤ i < max 1 nkeys`, its value at most 256 bytes (`"v" + Itoa(c) + "-" + Itoa(r)`), its TTL in `[1, clampTTL maxTTL]` and its wait in `[0, max 0 maxWait]`. `genOk` is the boxed
form, `perclient`'s `inOk` for `Gen`'s closure (`genSpecId`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ModelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Defs
public import Proof.strconv.FormatIntDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section pure
variable [GooseExts]

/-- A kind machine `c` may be asked: a cache any of `KGet` .. `KIdle`, a writer Get, Put or Idle. -/
def kindOk (cache : Bool) (k : w64) : Prop :=
  if cache then 0 ≤ sint.Z k ∧ sint.Z k < 5 else (k = W64 0 ∨ k = W64 1 ∨ k = W64 4)

/-- **An input `Gen` makes for machine `c`** (see the file header). -/
def genIn (pfx : GoString) (nkeys caches maxTTL maxWait c : w64) (x : Input) : Prop :=
  kindOk (decide (sint.Z c < sint.Z caches)) x.Kind' ∧
  (∃ i : w64, 0 ≤ sint.Z i ∧ sint.Z i < max 1 (sint.Z nkeys) ∧
    x.Key' = pfx ++ go!"k" ++ fmtInt i (W64 10)) ∧
  x.Val'.length ≤ 256 ∧
  1 ≤ sint.Z x.TTL' ∧ sint.Z x.TTL' ≤ max 1 (min (sint.Z maxTTL) 946080000) ∧
  0 ≤ sint.Z x.Wait' ∧ sint.Z x.Wait' ≤ max 0 (sint.Z maxWait)

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors}

/-- **`Gen`'s inputs, boxed** (`perclient`'s `inOk`; persistent). -/
def genOk (pfx : GoString) (nkeys caches maxTTL maxWait : w64) (c : w64) (v : GoInterface) : IProp GF :=
  iprop(⌜∃ x : Input, v = boxIn x ∧ genIn pfx nkeys caches maxTTL maxWait c x⌝)

instance genOk_persistent (pfx : GoString) (nkeys caches maxTTL maxWait c : w64) (v : GoInterface) :
    Persistent (genOk (GF := GF) pfx nkeys caches maxTTL maxWait c v) := by
  unfold genOk; infer_instance

end defs

end leasetiming
end EtcdGrove
end Perennial
