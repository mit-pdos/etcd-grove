/- Lean-first (no Rocq counterpart).

# The orchestrator's read without the wrapper (etcd-grove#100, 2026-12-19)

`RunKV`'s `outsideNamespace(eps)` dials the members' client endpoints `eps` with a client of its own and
counts, with no wrapper, the keys of `[\x00, ns/)` and of `[ns0, ∞)` (`countRange`). Its precondition,
`nsReadShare eps`: the cluster's view `Γ` (auth off), every endpoint serving a member of it (`membersAt`),
and the persistent read update of the view's KV whose result is `NsKeys` (every key under the namespace:
`kvremote.pendCtx_nsReadAu`, from the kv workload's store). `optsAt_pair`: a two-closure option slice
(`countRange`'s `WithRange(end), WithCountOnly()`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsKeys
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Two options** (an `[]OpOption{f1, f2}` literal). -/
theorem optsAt_pair (sl : GoSlice) (fs : List GoFunc) (f1 f2 : GoFunc) (g1 g2 : OpFull → OpFull)
    (hfs : fs = [f1, f2]) :
    sl ↦*□ fs ∗ optSpec (GF := GF) f1 g1 ∗ optSpec f2 g2 ⊢ optsAt sl [g1, g2] := by
  subst hfs
  iintro ⟨#Hsl, #H1, #H2⟩
  iunfold optsAt
  iexists [f1, f2]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %f %g %Hf %Hg
  rcases i with _ | _ | i
  · cases Hf; cases Hg; iexact H1
  · cases Hf; cases Hg; iexact H2
  · simp at Hf

/-- **The orchestrator's read share** (see the file header). -/
def nsReadShare [π : NetProtoGS] (eps : List GoString) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜Γ.auth = false⌝ ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
    kvReadAu Γ.kv (fun σ => iprop(⌜NsKeys σ⌝)))

/-- **What `RunKV`'s read without the wrapper takes** at the endpoints `eps`: the level token, the pure facts
`outsideNamespace` takes (`newClient`'s and the request context's), and `nsReadShare eps`. -/
def kvRawRead [π : NetProtoGS] (eps : List GoString) : IProp GF :=
  iprop(levelTok 0 ∗ ⌜Nonempty (WEnv GF) ∧ threadBound GF ≤ 2 ^ 30 ∧ plainEndpoints eps ∧
    errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty⌝ ∗ nsReadShare eps)

instance nsReadShare_persistent [π : NetProtoGS] (eps : List GoString) :
    Persistent (nsReadShare (GF := GF) eps) := by
  unfold nsReadShare; infer_instance

end defs

end etcd_dist
end EtcdGrove
end Perennial
