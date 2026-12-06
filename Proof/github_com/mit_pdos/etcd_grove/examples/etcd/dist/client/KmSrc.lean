/- Lean-first (no Rocq counterpart).

# What the cache's facts need of the clients' adapter (cachelin step 3)

The cache example's facts (`CacheFacts`, `CacheGetFacts`) and the cache's client (`isEtcdClient_of_dist`)
were stated over the clients' adapter's invariant `client.kmInv γ` with the plan's fact `γ.W = wkW P`. They
use two things of it, and nothing else:

* **the read update** (`kmReadSrc γ`): from a lower bound `l0` of the changes, a linearizable read's update
  `kvReadAu γ.kv (kmSeenQ γ l0)` (`client.km_read_au`);
* **the plan of a log the client saw** (`kmSrc γ P`, with the read update): every log `L` the client saw is
  a prefix of `[] :: cs` for changes `cs` of a watchkv log of the plan `P` (`etcd_watch.wkW P`;
  `client.kmLog_W`).

So they are stated over these two persistent sources instead, which the adapter's invariant gives
(`kmReadSrc_of_kmInv`, `kmSrc_of_kmInv`) and so does the cache workload's pending-writes invariant
(`CachePendSrc.lean`), which owns the KV state in place of `kmInv`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkload

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section src
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The adapter's read update** (persistent; see the file header). -/
def kmReadSrc (γ : client.KMNames) : IProp GF :=
  iprop(□ ∀ l0 : List (List mvcc.Change), monoListLbOwn γ.ch l0 -∗
    kvReadAu γ.kv (client.kmSeenQ γ l0))

instance kmReadSrc_persistent (γ : client.KMNames) : Persistent (kmReadSrc (GF := GF) γ) := by
  unfold kmReadSrc; infer_instance

/-- **The adapter's read update and the plan `P` of the logs the client saw** (persistent; see the file
header). -/
def kmSrc (γ : client.KMNames) (P : List (GoString × GoString)) : IProp GF :=
  iprop(kmReadSrc γ ∗ □ ∀ L : mvcc.Log, client.kmLog γ L ={⊤}=∗
    ⌜∃ cs, etcd_watch.wkW P cs ∧ L <+: [] :: cs⌝)

instance kmSrc_persistent (γ : client.KMNames) (P : List (GoString × GoString)) :
    Persistent (kmSrc (GF := GF) γ P) := by
  unfold kmSrc; infer_instance

theorem kmSrc_read (γ : client.KMNames) (P : List (GoString × GoString)) :
    kmSrc (GF := GF) γ P ⊢ kmReadSrc γ := by
  iintro #H
  iunfold kmSrc at H
  icases H with ⟨#H, -⟩
  iexact H

/-- The read update at a lower bound. -/
theorem kmReadSrc_au (γ : client.KMNames) (l0 : List (List mvcc.Change)) :
    kmReadSrc (GF := GF) γ ∗ monoListLbOwn γ.ch l0 ⊢ kvReadAu γ.kv (client.kmSeenQ γ l0) := by
  iintro ⟨#H, #Hl⟩
  iunfold kmReadSrc at H
  iapply H
  iexact Hl

/-- The plan of a log the client saw (`client.kmLog_W`'s shape). -/
theorem kmSrc_log (γ : client.KMNames) (P : List (GoString × GoString)) (L : mvcc.Log) :
    ⊢ kmSrc (GF := GF) γ P -∗ client.kmLog γ L ={⊤}=∗
      ⌜∃ cs, etcd_watch.wkW P cs ∧ L <+: [] :: cs⌝ := by
  iintro #H #HL
  iunfold kmSrc at H
  icases H with ⟨-, #H⟩
  iapply H
  iexact HL

/-- **The adapter's invariant gives the read update.** -/
theorem kmReadSrc_of_kmInv (γ : client.KMNames) : client.kmInv (GF := GF) γ ⊢ kmReadSrc γ := by
  iintro #Hinv
  iunfold kmReadSrc
  imodintro
  iintro %l0 #Hl0
  iapply client.km_read_au γ l0
  iframe #

/-- **The adapter's invariant at the plan's fact `γ.W = wkW P` gives both.** -/
theorem kmSrc_of_kmInv (γ : client.KMNames) (P : List (GoString × GoString))
    (hW : γ.W = etcd_watch.wkW P) : client.kmInv (GF := GF) γ ⊢ kmSrc γ P := by
  iintro #Hinv
  iunfold kmSrc
  isplitr
  · iapply kmReadSrc_of_kmInv γ; iexact Hinv
  imodintro
  iintro %L #HL
  imod client.kmLog_W γ L $$ Hinv HL with %HW
  imodintro
  ipureintro
  rw [← hW]
  exact HW

end src

end etcd_dist_client
end EtcdGrove
end Perennial
