/- Lean-first (no Rocq counterpart).

# The kv orchestrator's precondition under the namespace (etcd-grove#100, 2026-12-19)

`kvOrchRunPre eps ns ops`: what `RunKV(eps, nodes, ops, ready)` takes on the orchestrator machine: its share
`kvOrchPreNs eps ns ops` (`Orch`'s at the namespaced store, and the cluster's view with every endpoint a member),
the level token, and the machine's pure facts. `kvOrchRunPre_split`: it is `Orch`'s precondition at some KV names
and the raw read's (`kvRawRead`), whose read update (`NsKeys`) comes from the pending library's invariant at the
namespaced store (`pendCtx_nsReadAu`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **`Orch`'s precondition at the namespaced store, for some KV names.** -/
def kvOrchNsPre (ns : List GoString) (ops : w64) : IProp GF :=
  iprop(∃ (γk : KVNames) (γr : GName),
    kvOrchPreS (Gg := hG.goose_globalGS) (kvSysNs (Gg := hG.goose_globalGS) γk γr gstOfNs) ns ops)

/-- **What `RunKV` takes** (see the file header). -/
def kvOrchRunPre (eps ns : List GoString) (ops : w64) : IProp GF :=
  iprop(kvOrchPreNs (Gg := hG.goose_globalGS) eps ns ops ∗ levelTok 0 ∗
    ⌜Nonempty (WEnv GF) ∧ threadBound GF ≤ 2 ^ 30 ∧ plainEndpoints eps ∧
      errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty⌝)

theorem kvOrchRunPre_split (eps ns : List GoString) (ops : w64) :
    kvOrchRunPre (GF := GF) eps ns ops ⊢ kvOrchNsPre (GF := GF) ns ops ∗ kvRawRead (GF := GF) eps := by
  iintro H
  iunfold kvOrchRunPre at H
  icases H with ⟨Hsh, Hlt, %Hp⟩
  iunfold kvOrchPreNs at Hsh
  icases Hsh with ⟨%Γ, %γr, %Hauth, #Hms, Hpre⟩
  iunfold kvOrchPreS at Hpre
  icases Hpre with ⟨%γ, %Hb, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave #Hau := pendCtx_nsReadAu kvAll Γ.kv γr gstOfNs (txnFamG (GF := GF)) γ $$ Hpend
  isplitl [Hlib Hbud]
  · iunfold kvOrchNsPre
    iexists Γ.kv, γr
    iunfold kvOrchPreS
    iexists γ
    iframe
    iframe #
    ipureintro; exact Hb
  iunfold kvRawRead
  iframe Hlt
  isplitr
  · ipureintro; exact Hp
  iunfold nsReadShare
  iexists Γ
  iframe #
  ipureintro; exact Hauth

end defs

end etcd_dist
end EtcdGrove
end Perennial
