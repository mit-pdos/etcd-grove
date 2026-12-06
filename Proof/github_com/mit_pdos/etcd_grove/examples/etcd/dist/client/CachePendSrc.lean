/- Lean-first (no Rocq counterpart).

# The cache's adapter sources from the pending-writes invariant (cachelin step 3)

The cache workload keeps the KV state in its pending-writes invariant (`pendCtxH`, `PendH.lean`) instead of
the clients' adapter's invariant (`client.kmInv`). The cache's facts are stated over two persistent sources
(`KmSrc.lean`); here the pending-writes invariant gives them:

* `kmReadSrc_of_pendH`: the read update (`pendH_readAu`);
* `kmSrc_of_pendH`: with it, the plan of the logs the client saw, for a list `P` of pairs holding every
  attempted Put (`attemptedPut γ k v → (k, v) ∈ P`): the changes are the plan's (`planOk`, `pendH_log_plan`:
  the first revision empty, every later one the put of an attempted Put), so a watchkv log of `P`
  (`etcd_watch.wkW P`). The workload's run takes for `P` the Puts of its history (`tried`), which holds every
  attempted Put once every slot is used.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PendH
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KmSrc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **Changes of the plan's shape whose changes are puts of `P` are a watchkv log of `P`.** -/
theorem wkW_of_plan (P : List (GoString × GoString)) (l : List (List mvcc.Change))
    (hs : PlanShape l)
    (hp : ∀ cs ∈ l, ∀ c ∈ cs, ∃ k v, c = mvcc.Change.put k v (W64 0) ∧ (k, v) ∈ P)
    (hne : l ≠ []) : etcd_watch.wkW P l := by
  refine ⟨⟨fun j cs hj hc => ?_, fun j cs hj hc => ?_⟩, hne⟩
  · rcases j with _ | _ | j
    · simp at hc; exact hc
    · simp only [List.getElem?_cons_succ] at hc
      obtain ⟨h0, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      exact (hs 0 h0).1 rfl
    · omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [List.getElem?_cons_succ] at hc
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    have h1 := (hs i hi).2 (by omega)
    obtain ⟨c, hc1⟩ : ∃ c, l[i] = [c] := List.length_eq_one_iff.mp h1
    obtain ⟨k, v, rfl, hkv⟩ := hp l[i] (List.getElem_mem hi) c (by rw [hc1]; simp)
    exact ⟨k, v, hkv, hc1⟩

end pure

section src
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **The plan's facts, pure**, for a list `P` holding every attempted Put. -/
theorem planOk_pure (γ : PendHNames) (P : List (GoString × GoString)) (l : List (List mvcc.Change)) :
    planOk (GF := GF) γ l ∗ (□ ∀ k v, attemptedPut γ k v -∗ ⌜(k, v) ∈ P⌝) ⊢
      ⌜PlanShape l ∧ ∀ cs ∈ l, ∀ c ∈ cs, ∃ k v, c = mvcc.Change.put k v (W64 0) ∧ (k, v) ∈ P⌝ := by
  iintro ⟨Hp, #HP⟩
  iunfold planOk at Hp
  icases Hp with ⟨%Hs, #Hp⟩
  ihave %H : ⌜∀ cs ∈ l, ∀ c ∈ cs, ∃ k v, c = mvcc.Change.put k v (W64 0) ∧ (k, v) ∈ P⌝ $$ []
  · iapply BI.pure_forall.2
    iintro %cs
    by_cases hcs : cs ∈ l
    · ihave #Hc := BigSepL.bigSepL_mem hcs $$ Hp
      ihave %Hcs : ⌜∀ c ∈ cs, ∃ k v, c = mvcc.Change.put k v (W64 0) ∧ (k, v) ∈ P⌝ $$ []
      · iapply BI.pure_forall.2
        iintro %c
        by_cases hc : c ∈ cs
        · ihave #Hcc := BigSepL.bigSepL_mem hc $$ Hc
          icases Hcc with ⟨%k, %v, %Hkv, #Ha⟩
          ihave %Hm := HP $$ %k %v Ha
          ipureintro
          intro _
          exact ⟨k, v, Hkv, Hm⟩
        · ipureintro; intro h; exact absurd h hc
      ipureintro; intro _; exact Hcs
    · ipureintro; intro h; exact absurd h hcs
  ipureintro
  exact ⟨Hs, H⟩

/-- **The pending-writes invariant gives the cache client's read update** (`pendH_readAu`). -/
theorem kmReadSrc_of_pendH (γkm : client.KMNames) (γ : PendHNames) :
    pendCtxH (GF := GF) γkm γ ⊢ kmReadSrc γkm := by
  iintro #Hinv
  iunfold kmReadSrc
  imodintro
  iintro %l0 #Hl0
  iapply pendH_readAu γkm γ l0
  iframe #

/-- **The pending-writes invariant gives the cache's sources** (see the file header), at a list `P` holding
every attempted Put. -/
theorem kmSrc_of_pendH (γkm : client.KMNames) (γ : PendHNames) (P : List (GoString × GoString)) :
    pendCtxH (GF := GF) γkm γ ∗ (□ ∀ k v, attemptedPut γ k v -∗ ⌜(k, v) ∈ P⌝) ⊢ kmSrc γkm P := by
  iintro ⟨#Hinv, #HP⟩
  iunfold kmSrc
  isplitr
  · iapply kmReadSrc_of_pendH γkm γ; iexact Hinv
  imodintro
  iintro %L #HL
  iunfold client.kmLog at HL
  icases HL with ⟨%l, #Hlb, %Hl⟩
  imod pendH_log_plan γkm γ l ⊤ (fun _ _ => CoPset.mem_full) $$ Hinv Hlb with #Hp
  ihave %Hpp := planOk_pure γ P l $$ [Hp HP]
  · iframe #
  imodintro
  ipureintro
  by_cases hne : l = []
  · subst hne
    refine ⟨[[]], etcd_watch.wkW_start P, Hl.1.trans ?_⟩
    exact ⟨[[]], rfl⟩
  · exact ⟨l, wkW_of_plan P l Hpp.1 Hpp.2 hne, Hl.1⟩

end src

end etcd_dist_client
end EtcdGrove
end Perennial
