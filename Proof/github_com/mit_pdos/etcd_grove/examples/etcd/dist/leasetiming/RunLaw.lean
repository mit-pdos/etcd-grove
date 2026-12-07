/-
Lean-first (no Rocq counterpart).

# The orchestrator's one missing step, as a law (`notes/lease-timing-scw-proof.md`, phase 3)

`RunSized`'s calls are `apply(c, in) = remote.Do(nodes[c], in, codec, d)` (`examples/etcd/dist/leasetiming`), each to
a lease-timing node serving `ltSvc U` (`Node.specSvc upd`: `U = upd Γ` at the cluster's view `Γ`). `perclient.History`
wants them linearizable: its `applySpecId`. Everything in that fact but one step is proved (`RunSized.lean`: loading
`nodes[c]`, the codec and the deadline, the call's arguments): the step left is the call itself, **`ltDo.law`**: a
call `Do(a, x, cd, d)` to a node at `a`, of an input `x` `Gen` made for client `c` (`inOk c x`), with the codec of
`ltSvc U` and the deadline `Attempt(maxTTL)` gives (`ltDeadline`), lent the caller's levels `0` and `1` (`applyTok`)
and one of the client's call resources `P a`, is logically atomic on the library state `libState` against
leasetiming's model `ltM`: it commits one step `(x, o)` of the model, and returns `o'`, an output the model treats
as `o` (`Unknown` for a lost answer) that `ioOk` accepts. Proving it is the pending-writes invariant: what the
nodes' `U` (`CacheOp`'s and `WriterOp`'s updates) commits must be a step of `ltM` on `libState`, a write that never
answered being linearized at most once and only while its effects may be seen.

`ltKeys pfx nkeys`: the keys `Gen` makes, `pfx + "k" + Itoa(i)` for `0 ≤ i < max 1 nkeys` (the model's `ks`);
`ltWait maxTTL`: `RunPrefix`'s idle bound, `clampTTL(maxTTL)` seconds.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ModelSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Wire
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Defs
public import GooseLang.Ext.Net.Impl

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib
open github_com.anishathalye.porcupine

section pure
variable [GooseExts]

/-- The keys `Gen(pfx, nkeys, ...)` makes (see the file header). -/
def ltKeys (pfx : GoString) (nkeys : w64) : List GoString :=
  (List.range (max 1 (sint.Z nkeys)).toNat).map (fun n : Nat => pfx ++ go!"k" ++ fmtInt (W64 (n : Int)) (W64 10))

/-- `Attempt(maxTTL)`'s deadline (`Attempt.spec`). -/
def ltDeadline (maxTTL d : w64) : Prop :=
  sint.Z d = max 1 (min (sint.Z maxTTL) 9000000000) * 1000000000 + 15000000000

/-- `RunPrefix`'s idle bound, `clampTTL(maxTTL)` seconds in nanoseconds. -/
def ltWait (maxTTL : w64) : w64 := W64 (max 1 (min (sint.Z maxTTL) 9000000000) * 1000000000)

end pure

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **The one missing step** (see the file header): a call of `Do` to a node of `ltSvc U` is atomic against
`ltM` over `libState`. -/
abbrev ltDo.law (U : Input → (Output → IProp GF) → IProp GF) (ks : List GoString)
    (inOk : w64 → GoInterface → IProp GF) (libState : LtSt → IProp GF) (Eapp : CoPset)
    (P : GoString → IProp GF) (maxTTL : w64) : Prop :=
  ∀ (c : w64) (a : GoString) (cd : remote.Codec) (d : w64) (x : GoInterface), ltDeadline maxTTL d →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote -∗
    mapCtx (Gg := hG.goose_globalGS) (I := Input) -∗ svcAddr (Gg := hG.goose_globalGS) (ltSvc U).toRSvc a -∗
    doCodecOk (hG := hG) (ltSvc U) cd -∗
    {{ inOk c x ∗ perclient.applyTok ∗ P a }}
      <<{ ∀∀ s, libState s }>>
        (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.remote.Do)) (Val #a)) (Val #x))
          (Val #cd)) (Val #d)) @@ Eapp
      <<{ ∃∃ s' o, libState s' ∗ ⌜(ltS (GF := GF) ks).M.step s (x, o) = some s'⌝ }>>
    {{ (o' : GoInterface), RET #o'; ⌜∀ s, (ltS (GF := GF) ks).M.step s (x, o') = (ltS (GF := GF) ks).M.step s (x, o)⌝ ∗
        (ltS (GF := GF) ks).ioOk x o' ∗ perclient.applyTok }}

end law

end leasetiming
end EtcdGrove
end Perennial
